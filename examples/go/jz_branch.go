package main

var x int64

func thread0() {
	r := x
	if r == 0 {
		x = 1
	} else {
		x = 2
	}
}

func main() {
	done := make(chan struct{})
	go func() { thread0(); done <- struct{}{} }()
	<-done
}
