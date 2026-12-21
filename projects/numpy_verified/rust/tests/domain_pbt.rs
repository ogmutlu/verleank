//! Property & boundary regression tests for `numpy_verified` (run via `verleank pbt` / `audit`).

use numpy_verified::{arange_i64, take_wrap};

#[test]
fn take_wrap_extreme_i64_indices_no_hang() {
    let a = [10i64, 20, 30];
    // i64::MIN = -9223372036854775808 = -3 * 3074457345618258603 + 1 => mod 3 == 1 => a[1] == 20
    // i64::MAX =  9223372036854775807 =  3 * 3074457345618258602 + 1 => mod 3 == 1 => a[1] == 20
    let idx = [i64::MIN, i64::MIN + 1, -4, -3, -1, 0, 1, 3, i64::MAX];
    assert_eq!(take_wrap(&a, &idx), vec![20, 30, 30, 10, 30, 10, 20, 10, 20]);
}

#[test]
fn take_wrap_singleton_array() {
    assert_eq!(take_wrap(&[42], &[i64::MIN, -1, 0, i64::MAX]), vec![42, 42, 42, 42]);
    assert_eq!(take_wrap(&[42], &[]), Vec::<i64>::new());
}

#[test]
fn arange_i64_fixes_both_numpy_bugs() {
    // Bug 1: NumPy drops 2^53 due to internal float64 length computation
    let p53: i64 = 1i64 << 53;
    assert_eq!(arange_i64(0, p53 + 1, p53, 16), vec![0, p53]);

    // Bug 2: NumPy returns [i64::MIN] instead of [] on signed subtraction overflow
    assert_eq!(arange_i64(i64::MIN, 0, i64::MIN, 16), Vec::<i64>::new());

    // Extreme full-span ranges (dist == 2^64 - 1) without overflow on final step
    assert_eq!(arange_i64(i64::MIN, i64::MAX, i64::MAX, 16), vec![i64::MIN, -1, i64::MAX - 1]);
    assert_eq!(arange_i64(i64::MAX, i64::MIN, i64::MIN, 16), vec![i64::MAX, -1]);
    assert_eq!(arange_i64(0, 10, 3, 16), vec![0, 3, 6, 9]);
    assert_eq!(arange_i64(10, 0, -3, 16), vec![10, 7, 4, 1]);
}
