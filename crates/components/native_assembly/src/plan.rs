//! One symbolic body for the selected comparator. Each site denotes a group
//! of serial calls per round. Multiplicity is a charge, not parallel workspace.
use serde_json::{json, Value};

#[derive(Clone, Copy)]
pub enum Comparator {
    Scratch,
    Helper,
    FlagCarry,
}

#[derive(Clone, Copy)]
enum Width {
    DataCarry,
    DataSigned,
    Work,
    WorkSigned,
    Scratch,
    ScratchSigned,
    Two,
    None,
}

impl Width {
    fn expression(self) -> &'static str {
        use Width::*;
        match self {
            DataCarry => "n+1",
            DataSigned => "n+2",
            Work => "w",
            WorkSigned => "w+1",
            Scratch => "n+w+3",
            ScratchSigned => "n+w+4",
            Two => "2",
            None => "0",
        }
    }
    fn bind(self, n: u64, w: u64) -> u64 {
        use Width::*;
        match self {
            DataCarry => n + 1,
            DataSigned => n + 2,
            Work => w,
            WorkSigned => w + 1,
            Scratch => n + w + 3,
            ScratchSigned => n + w + 4,
            Two => 2,
            None => 0,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Site {
    pub slot: &'static str,
    pub role: &'static str,
    pub copies: u64,
    pub controlled: bool,
    x: Width,
    z: Width,
}

impl Site {
    pub fn widths(&self, n: u64, w: u64) -> (u64, u64) {
        (self.x.bind(n, w), self.z.bind(n, w))
    }
    pub fn symbolic(&self) -> Value {
        json!({"slot":self.slot,"role":self.role,"per_round":self.copies,"controlled":self.controlled,
            "x":self.x.expression(),"z":self.z.expression()})
    }
}

pub fn body(comparator: Comparator) -> Vec<Site> {
    use Width::*;
    let mut sites = Vec::with_capacity(13);
    let mut emit = |slot, role, copies, x, z, controlled| {
        sites.push(Site {
            slot,
            role,
            copies,
            x,
            z,
            controlled,
        })
    };
    emit("load", "step1", 1, DataCarry, WorkSigned, true);
    emit("qft1", "work", 1, Work, None, false);
    emit("qft2", "data", 2, DataCarry, None, false);
    emit("subtract", "step2", 1, WorkSigned, DataSigned, false);
    match comparator {
        Comparator::Scratch => {
            emit("scratchCT", "scratch", 4, Scratch, None, false);
            emit("compare", "step4", 2, WorkSigned, ScratchSigned, false);
        }
        Comparator::Helper | Comparator::FlagCarry => {
            let gradients = if matches!(comparator, Comparator::FlagCarry) {
                1
            } else {
                2
            };
            emit("cmpWide", "scratch", 2 * gradients, DataSigned, None, false);
            emit("cmpCarry", "scratch", 2, DataCarry, None, false);
            emit("site3", "scratch", 1, Two, DataSigned, false);
            emit("cmpAccum", "scratch", 4, DataCarry, None, false);
            emit("site4Low", "step4", 4, WorkSigned, DataSigned, false);
            emit("cmpLowM", "scratch", 2, Work, None, false);
            emit("cmpLow", "scratch", 2, Work, None, false);
        }
    }
    emit("qft5", "work", 1, Work, None, false);
    emit("unload", "step5", 1, DataSigned, WorkSigned, true);
    sites
}

pub fn describe(comparator: Comparator) -> Value {
    let sites = body(comparator)
        .iter()
        .map(Site::symbolic)
        .collect::<Vec<_>>();
    json!({"body":sites,"repeat":"m","tail_calls":1,
        "scope":"grouped charge and placement expressions; not an emitted gate stream"})
}
