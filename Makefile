CARGO     := cargo
RUSTFLAGS ?= -C target-cpu=native
BUILD     := build
RELEASE   := target/release

SEARCH_BINS := nice_7digit nice_6digit two_digit repdigits
ALL_BINS    := $(SEARCH_BINS) density-audit
RS_SRCS     := Cargo.toml Cargo.lock $(wildcard src/*.rs src/bin/*.rs)

.PHONY: all verify test paper papers density-check density-audit clean

all: $(addprefix $(BUILD)/,$(SEARCH_BINS))

$(BUILD):
	mkdir -p $(BUILD)

$(RELEASE)/%: $(RS_SRCS)
	RUSTFLAGS="$(RUSTFLAGS)" $(CARGO) build --release --bin $*

$(BUILD)/%: $(RELEASE)/% | $(BUILD)
	cp $< $@

verify:
	python3 src/verify.py

test: $(BUILD)/nice_7digit $(BUILD)/nice_6digit
	RUSTFLAGS="$(RUSTFLAGS)" $(CARGO) test --release
	./$(BUILD)/nice_7digit --radical
	./$(BUILD)/nice_6digit --selftest
	python3 src/verify.py

paper: papers

papers: papers/errata.pdf papers/density.pdf

papers/%.pdf: papers/build/%.tex papers/build/paperstyle.sty
	mkdir -p $(BUILD)/papers
	cd $(dir $<) && for pass in 1 2; do \
		pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$(abspath $(BUILD)/papers)" $*.tex || exit 1; \
	done
	cp $(BUILD)/papers/$*.pdf $@

density-check:
	python3 src/density/check.py --cross-check

density-audit: $(BUILD)/density-audit
	./$(BUILD)/density-audit > $(BUILD)/density-audit.txt
	python3 src/density/check.py --cross-check --audit $(BUILD)/density-audit.txt

clean:
	rm -rf $(BUILD) target
