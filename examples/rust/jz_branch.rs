use std::sync::atomic::{AtomicI64, Ordering};
use std::thread;

static X: AtomicI64 = AtomicI64::new(0);

fn thread0() {
    let r = X.load(Ordering::SeqCst);
    if r == 0 {
        X.store(1, Ordering::SeqCst);
    } else {
        X.store(2, Ordering::SeqCst);
    }
}

fn main() {
    let a = thread::spawn(thread0);
    a.join().unwrap();
}
