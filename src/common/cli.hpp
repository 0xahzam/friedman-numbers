#pragma once

#include <charconv>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <system_error>
#include <thread>

namespace fn {

inline int default_threads() {
    unsigned n = std::thread::hardware_concurrency();
    return n > 0 ? static_cast<int>(n) : 8;
}

inline int positive_int(std::string_view option, std::string_view text) {
    int value;
    const char* end = text.data() + text.size();
    auto [ptr, error] = std::from_chars(text.data(), end, value);
    if (error != std::errc{} || ptr != end || value < 1) {
        std::cerr << option << " expects a positive integer\n";
        std::exit(1);
    }
    return value;
}

} // namespace fn
