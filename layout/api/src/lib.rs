#![forbid(unsafe_code)]

//! A trusted registry selects a name-only planner. Only this crate moves data.

const MAX_FIELDS: usize = 16;

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    Arity,
    Limit,
    Syntax,
    Version,
    Operation,
    Name,
    Value,
    DuplicateField,
    Registration,
    DuplicateKey,
    Unknown,
    Disabled,
    Inapplicable,
    InvalidOrder,
}

#[derive(Clone, Copy)]
pub enum Operation {
    Row,
    Pack,
}

pub struct Request<'a> {
    operation: Operation,
    key: &'a str,
    fields: Vec<(&'a str, &'a str)>,
}

fn identifier(text: &str) -> bool {
    let bytes = text.as_bytes();
    (1..=16).contains(&bytes.len())
        && bytes[0].is_ascii_lowercase()
        && bytes.iter().all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_'))
}

impl<'a> Request<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self, Refusal> {
        if bytes.len() > 1024 {
            return Err(Refusal::Limit);
        }
        if !bytes.is_ascii() {
            return Err(Refusal::Syntax);
        }
        let text = std::str::from_utf8(bytes).map_err(|_| Refusal::Syntax)?;
        let parts: Vec<_> = text.split(' ').collect();
        let [version, action, key, record] = parts.as_slice() else {
            return Err(Refusal::Syntax);
        };
        if parts.contains(&"") {
            return Err(Refusal::Syntax);
        }
        if *version != "v1" {
            return Err(Refusal::Version);
        }
        let operation = match *action {
            "row" => Operation::Row,
            "pack" => Operation::Pack,
            _ => return Err(Refusal::Operation),
        };
        if !identifier(key) {
            return Err(Refusal::Name);
        }
        let mut fields = Vec::new();
        for pair in record.split(',') {
            if fields.len() == MAX_FIELDS {
                return Err(Refusal::Limit);
            }
            let (name, value) = pair.split_once('=').ok_or(Refusal::Syntax)?;
            if !identifier(name) {
                return Err(Refusal::Name);
            }
            if !(1..=32).contains(&value.len())
                || !value.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
            {
                return Err(Refusal::Value);
            }
            if fields.iter().any(|&(seen, _)| seen == name) {
                return Err(Refusal::DuplicateField);
            }
            fields.push((name, value));
        }
        Ok(Self { operation, key, fields })
    }
}

/// Return source positions in destination order, or None if not applicable.
pub type Planner = fn(&[&str]) -> Option<Vec<usize>>;

#[derive(Clone, Copy)]
pub struct Binding {
    pub key: &'static str,
    pub implementation: &'static str,
    pub planner: Option<Planner>,
}

pub struct Registry<'a>(&'a [Binding]);

impl<'a> Registry<'a> {
    pub fn new(entries: &'a [Binding]) -> Result<Self, Refusal> {
        for (i, entry) in entries.iter().enumerate() {
            if !identifier(entry.key) || !identifier(entry.implementation) {
                return Err(Refusal::Registration);
            }
            if entries[..i].iter().any(|other| other.key == entry.key) {
                return Err(Refusal::DuplicateKey);
            }
        }
        Ok(Self(entries))
    }

    pub fn apply<'data>(&self, request: Request<'data>) -> Result<Ordered<'data>, Refusal> {
        let binding = self.0.iter()
            .find(|b| b.key == request.key)
            .ok_or(Refusal::Unknown)?;
        let plan = binding.planner.ok_or(Refusal::Disabled)?;
        let names: Vec<_> = request.fields.iter().map(|&(name, _)| name).collect();
        let order = plan(&names).ok_or(Refusal::Inapplicable)?;
        if order.len() != names.len() {
            return Err(Refusal::InvalidOrder);
        }
        let mut used = [false; MAX_FIELDS];
        let mut fields = Vec::with_capacity(order.len());
        for source in order {
            if source >= names.len() || used[source] {
                return Err(Refusal::InvalidOrder);
            }
            used[source] = true;
            fields.push(request.fields[source]);
        }
        Ok(Ordered {
            operation: request.operation,
            identity: (binding.key, binding.implementation),
            fields,
        })
    }
}

pub struct Ordered<'a> {
    operation: Operation,
    identity: (&'static str, &'static str),
    fields: Vec<(&'a str, &'a str)>,
}

impl<'a> Ordered<'a> {
    pub fn operation(&self) -> Operation {
        self.operation
    }

    pub fn identity(&self) -> (&'static str, &'static str) {
        self.identity
    }

    pub fn fields(&self) -> &[(&'a str, &'a str)] {
        &self.fields
    }
}
