//! Live-qubit peak placement plan and exact balanced IR reserve guards.
use super::product::{Cost, Summary};
use super::{Census, Result};

#[derive(Debug, PartialEq)]
pub struct Plan {
    pub side: u64,
    pub copies: u64,
    pub wide_pad: u64,
    pub narrow_pad: u64,
}

// `wide` >= `narrow`. All lower blocks and the top use the same square.
// The largest padding on the wide register governs both fit and live peak.
pub fn plan(wide: u64, narrow: u64) -> Option<Plan> {
    if narrow < 2 || wide == narrow {
        return None;
    }
    if 2 * wide <= 3 * narrow {
        return Some(Plan {
            side: wide,
            copies: 1,
            wide_pad: 0,
            narrow_pad: wide - narrow,
        });
    }
    let copies = wide.div_ceil(narrow);
    let low = narrow - 1;
    // (copies-1)*narrow < wide, so the last block is nonempty.
    let top = wide - (copies - 1) * low;
    let side = narrow.max(top);
    Some(Plan {
        side,
        copies,
        wide_pad: side - low.min(top),
        narrow_pad: side - narrow,
    })
}

pub struct Placement {
    pub square: Option<u64>,
    pub copies: u64,
    pub cost: Cost,
    pub nominal: u64,
    pub selected: u64,
}

pub fn select_with(
    mut pp: impl FnMut(u64, u64) -> Result<Summary>,
    x: u64,
    z: u64,
    plain: Summary,
    (xc, zc): (u64, u64),
) -> Result<Placement> {
    let mut out = Placement {
        square: None,
        copies: 1,
        cost: plain.cost,
        nominal: 2 + plain.peak,
        selected: 2 + plain.peak,
    };
    let Some(p) = plan(x.max(z), x.min(z)) else {
        return Ok(out);
    };
    let square = pp(p.side, p.side)?;
    // The IR passes the wide operand first even when it was originally z.
    let (wide, narrow) = if x > z { (xc, zc) } else { (zc, xc) };
    out.nominal = 2 + p.wide_pad + p.narrow_pad + square.peak;
    if square.rx <= wide
        && p.wide_pad <= wide - square.rx
        && square.rz <= narrow
        && p.narrow_pad <= narrow - square.rz
    {
        out.square = Some(p.side);
        out.copies = p.copies;
        out.cost = square.cost;
        out.selected = out.nominal;
    }
    Ok(out)
}

pub(super) fn select(
    census: &mut Census,
    x: u64,
    z: u64,
    plain: Summary,
    caps: (u64, u64),
) -> Result<Placement> {
    select_with(|a, b| census.pp(a, b), x, z, plain, caps)
}
