// Native driver for the native-run check: argmax.rs on every case of
// cases.txt, built by run.sh with `rustc -C debug-assertions=on` (overflow
// checks and bounds checks on). Prints `[xs] => result`, or `=> FAULT` if the
// call panics.
#[path = "../argmax.rs"]
#[allow(dead_code)]
mod argmax;

use std::panic;

fn main() {
    let path = std::env::args().nth(1).expect("usage: driver cases.txt");
    let text = std::fs::read_to_string(path).unwrap();
    panic::set_hook(Box::new(|_| {}));
    for line in text.lines().filter(|l| !l.starts_with('#')) {
        let xs: Vec<i32> = line
            .split_whitespace()
            .map(|t| t.parse().unwrap())
            .collect();
        let shown: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
        let res = match panic::catch_unwind(|| argmax::argmax(&xs)) {
            Ok(i) => i.to_string(),
            Err(_) => "FAULT".to_string(),
        };
        println!("[{}] => {}", shown.join(" "), res);
    }
}
