.PHONY: all clean check install
SOURCES := $(filter %.v,$(shell cat _CoqProject))
COQLIBINSTALL ?= $(shell rocq compile -where)/user-contrib
all: Examples.vo
%.vo: %.v
	rocq compile -Q . PurePy $<
Values.vo: Syntax.vo
Patterns.vo: Values.vo
Semantics.vo: Patterns.vo
Programs.vo: Semantics.vo
Correctness.vo: Semantics.vo
Examples.vo: Programs.vo Correctness.vo
check: all
	rocq check -silent -Q . PurePy PurePy.Examples
install: all
	install -d "$(DESTDIR)$(COQLIBINSTALL)/PurePy"
	install -m 644 $(SOURCES) $(SOURCES:.v=.vo) "$(DESTDIR)$(COQLIBINSTALL)/PurePy/"
clean:
	rm -f *.vo *.vos *.vok *.glob .*.aux
