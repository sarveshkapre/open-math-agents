// Classify every 12-subset directly by Gauss-Jordan elimination on the row basis.
// This check uses neither coordinate automorphisms nor the orbit-search code.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>

int main() {
    constexpr unsigned length = 23, dimension = 12;
    constexpr unsigned polynomial = 0xc75;
    std::map<unsigned, unsigned> counts;
    unsigned subsets = 0, dependent = 0;
    for (unsigned mask = 0; mask < (1u << length); ++mask) {
        if (std::popcount(mask) != dimension) continue;
        ++subsets;
        std::array<unsigned, dimension> rows;
        for (unsigned i = 0; i < dimension; ++i) rows[i] = polynomial << i;
        unsigned rank = 0;
        for (unsigned j = 0; j < length; ++j) {
            if (!(mask & (1u << j))) continue;
            unsigned pivot = rank;
            while (pivot < dimension && !(rows[pivot] & (1u << j))) ++pivot;
            if (pivot == dimension) break;
            std::swap(rows[rank], rows[pivot]);
            for (unsigned i = 0; i < dimension; ++i)
                if (i != rank && (rows[i] & (1u << j))) rows[i] ^= rows[rank];
            ++rank;
        }
        if (rank != dimension) {
            ++dependent;
            continue;
        }
        unsigned maxWeight = 0;
        for (unsigned row : rows)
            if (unsigned weight = std::popcount(row); weight > maxWeight) maxWeight = weight;
        ++counts[maxWeight];
    }
    std::cout << "12-subsets " << subsets << ", dependent " << dependent << '\n';
    for (auto [weight, size] : counts) std::cout << weight << " " << size << '\n';
    return !(subsets == 1352078 && dependent == 656558 &&
             counts == std::map<unsigned, unsigned>{{8,510048},{11,170016},{12,15456}});
}
