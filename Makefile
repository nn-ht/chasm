CC ?= cc
CFLAGS ?= -O3 -std=c99 -Wall -Wextra -Wpedantic
ifndef OPENMP
OPENMP := $(shell echo 'int main(void){return 0;}' | $(CC) -x c -fopenmp - -o /dev/null 2>/dev/null && echo -fopenmp)
endif
HEADERS = schedule.h tail.h front.h eq.h loops.h rom.h direct.h golf.h reservoir.h cases.h dis.h malbolge.h large.h token.h foldmu.h bank.h inflate.h control.h synth.h unshackled.h alu.h cipher.h

chasm: chasm.c $(HEADERS)
	$(CC) $(CFLAGS) $(OPENMP) chasm.c -o $@

tests/machine: tests/machine.c cipher.h
	$(CC) $(CFLAGS) $< -o $@

tests/large-machine: tests/machine.c cipher.h
	$(CC) $(CFLAGS) -DLARGE $< -o $@

.PHONY: check bench clean stress scale flow
check: chasm tests/machine
	python3 tests/check.py
	python3 -B tests/golf.py

stress: chasm tests/machine
	python3 -B tests/stress.py

flow: chasm tests/large-machine
	python3 -B tests/flow.py

scale: chasm tests/large-machine
	python3 -B tests/scale.py

bench: tests/machine
	python3 tests/check.py --bench

clean:
	rm -f chasm tests/machine tests/large-machine
