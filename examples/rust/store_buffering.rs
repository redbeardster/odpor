use std::sync::atomic::{AtomicI64, Ordering};
use std::thread;

static X: AtomicI64 = AtomicI64::new(0);
static Y: AtomicI64 = AtomicI64::new(0);

fn thread0() {
    X.store(1, Ordering::SeqCst);
    let r = Y.load(Ordering::SeqCst);
    let _ = r;
}

fn thread1() {
    Y.store(1, Ordering::SeqCst);
    let r = X.load(Ordering::SeqCst);
    let _ = r;
}

fn main() {
    let a = thread::spawn(thread0);
    let b = thread::spawn(thread1);
    a.join().unwrap();
    b.join().unwrap();
}
