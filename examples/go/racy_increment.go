package main

var x int64

func thread0() {
	r := x
	x = r + 1
}

func thread1() {
	r := x
	x = r + 1
}

func main() {
	done := make(chan struct{}, 2)
	go func() { thread0(); done <- struct{}{} }()
	go func() { thread1(); done <- struct{}{} }()
	<-done
	<-done
}
