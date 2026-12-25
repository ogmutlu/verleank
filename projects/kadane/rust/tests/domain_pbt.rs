mod common;

use common::Rng;

/// Compares the fast version with adding up every slice.
#[test]
fn agrees_with_brute_force() {
    let mut rng = Rng::new(common::SEED);
    for _ in 0..common::CASES {
        let len = 1 + (rng.next_u64() % 12) as usize;
        let xs: Vec<i64> = (0..len).map(|_| (rng.next_u64() % 21) as i64 - 10).collect();
        let slices = (0..len).flat_map(|i| (i + 1..=len).map(move |j| (i, j)));
        let expected = slices.map(|(i, j)| xs[i..j].iter().map(|x| *x as i128).sum::<i128>()).max();
        assert_eq!(Some(kadane::max_subarray(&xs)), expected, "xs = {xs:?}");
    }
}
