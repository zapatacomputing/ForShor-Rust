#![forbid(unsafe_code)]

use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut output = io::BufWriter::new(io::stdout().lock());
    for capacity in 0..=u8::MAX {
        for used in 0..=u8::MAX {
            output.write_all(&[fixture_window::headroom(capacity, used)])?;
        }
    }
    output.flush()
}
