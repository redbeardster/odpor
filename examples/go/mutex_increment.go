package main

import "sync"

var x int64
var m sync.Mutex

func thread0() {
	m.Lock()
	r := x
	x = r + 1
	m.Unlock()
}

func thread1() {
	m.Lock()
	r := x
	x = r + 1
	m.Unlock()
}

func main() {
	done := make(chan struct{}, 2)
	go func() { thread0(); done <- struct{}{} }()
	go func() { thread1(); done <- struct{}{} }()
	<-done
	<-done
}
