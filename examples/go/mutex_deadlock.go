package main

import "sync"

var a sync.Mutex
var b sync.Mutex

func thread0() {
	a.Lock()
	b.Lock()
	b.Unlock()
	a.Unlock()
}

func thread1() {
	b.Lock()
	a.Lock()
	a.Unlock()
	b.Unlock()
}

func main() {
	done := make(chan struct{}, 2)
	go func() { thread0(); done <- struct{}{} }()
	go func() { thread1(); done <- struct{}{} }()
	<-done
	<-done
}
