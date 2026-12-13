CXX      := clang++
CXXFLAGS := -O3 -std=c++20 -pthread -Wall -Wextra
BUILD    := build

BINS := $(BUILD)/nice_7digit $(BUILD)/nice_6digit $(BUILD)/two_digit $(BUILD)/repdigits
HDRS := src/common/frac.hpp src/common/radical.hpp

.PHONY: all verify test paper clean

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

paper:
	cd preprint/build && pdflatex -interaction=nonstopmode paper.tex >/dev/null && pdflatex -interaction=nonstopmode paper.tex >/dev/null && mv paper.pdf .. && rm -f paper.aux paper.log paper.out

clean:
	rm -rf $(BUILD)
