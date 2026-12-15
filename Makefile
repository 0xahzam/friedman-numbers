CXX      := clang++
CXXFLAGS := -O3 -std=c++20 -pthread -Wall -Wextra -Wpedantic -Wshadow
BUILD    := build

BINS := $(BUILD)/nice_7digit $(BUILD)/nice_6digit $(BUILD)/two_digit $(BUILD)/repdigits
HDRS := $(wildcard src/common/*.hpp)

.PHONY: all verify test paper papers density-check density-audit clean

all: $(BINS)

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/%: src/%.cpp $(HDRS) | $(BUILD)
	$(CXX) $(CXXFLAGS) $< -o $@

verify:
	python3 src/verify.py

test: $(BUILD)/nice_7digit $(BUILD)/nice_6digit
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

$(BUILD)/density-audit: src/density/audit.cpp | $(BUILD)
	$(CXX) $(CXXFLAGS) -fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all \
		-isystem "$$(pkg-config --variable=includedir gmpxx)" $< \
		$$(pkg-config --cflags-only-other --libs gmpxx) -o $@

density-audit: $(BUILD)/density-audit
	./$(BUILD)/density-audit > $(BUILD)/density-audit.txt
	python3 src/density/check.py --cross-check --audit $(BUILD)/density-audit.txt

clean:
	rm -rf $(BUILD)
