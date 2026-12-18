/// Index of the largest element of `xs`, which must not be empty.
pub fn argmax(xs: &[i32]) -> usize {
    let mut best = 0;
    for i in 1..xs.len() {
        if xs[i] > xs[best] {
            best = i;
        }
    }
    best
}

#[test]
fn examples() {
    assert_eq!(argmax(&[3, 9, 2]), 1);
    assert_eq!(argmax(&[7]), 0);
}
