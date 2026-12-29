package main

var x int64
var y int64

func thread0() {
	x = 1
	r := y
	_ = r
}

func thread1() {
	y = 1
	r := x
	_ = r
}

func main() {
	done := make(chan struct{}, 2)
	go func() { thread0(); done <- struct{}{} }()
	go func() { thread1(); done <- struct{}{} }()
	<-done
	<-done
}
