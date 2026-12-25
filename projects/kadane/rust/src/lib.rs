pub mod types;

/// Kadane's algorithm: one pass over the list.
pub fn max_subarray(xs: &[i64]) -> i128 {
    let mut here = xs[0] as i128; // largest sum of a slice that ends at the current number
    let mut best = here; // largest sum so far
    let mut i = 1;
    while i < xs.len() {
        let x = xs[i] as i128;
        here = if here > 0 { here + x } else { x };
        if here > best {
            best = here;
        }
        i += 1;
    }
    best
}
