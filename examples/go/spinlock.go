package main

import "sync/atomic"

var lock int64
var x int64

func thread0() {
	for !atomic.CompareAndSwapInt64(&lock, 0, 1) {
	}
	r := x
	x = r + 1
	atomic.StoreInt64(&lock, 0)
}

func thread1() {
	for !atomic.CompareAndSwapInt64(&lock, 0, 1) {
	}
	r := x
	x = r + 1
	atomic.StoreInt64(&lock, 0)
}

func main() {
	done := make(chan struct{}, 2)
	go func() { thread0(); done <- struct{}{} }()
	go func() { thread1(); done <- struct{}{} }()
	<-done
	<-done
}
