# SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
#
# SPDX-License-Identifier: MIT

"""Numbers quoted with the conjecture on typical heights and the question
on extreme heights.

usage: python height_statistics.py     (about 1 minute)

Prints, for comparison with the paper:
- the constant 11 / (9 log2(3) - 11) of the conjecture;
- mean of h(n) / log2(n) and standard deviation of h(n) for random n of
  64, 256 and 1024 bits (3000 samples each, fixed seed);
- the largest value of h(n) / log2(n) for 10^3 <= n < 10^6.

Nothing is asserted: these are observations, not checks.

Until 2026-11-29 this program divided by the number of bits instead of
log2(n), which gave means lower by one to twenty thousandths.
"""

import math
import random
import statistics

from rosary import height


def main() -> None:
    print(f"constant of the conjecture: {11 / (9 * math.log2(3) - 11):.4f}")
    generator = random.Random(1)
    for bits in (64, 256, 1024):
        numbers = [generator.getrandbits(bits) | (1 << (bits - 1)) for _ in range(3000)]
        heights = [height(n) for n in numbers]
        ratios = [h / math.log2(n) for h, n in zip(heights, numbers)]
        print(
            f"random {bits}-bit n: mean h/log2 n = {statistics.mean(ratios):.4f}, "
            f"sd of h = {statistics.pstdev(heights):.2f}, "
            f"sd / sqrt(bits) = {statistics.pstdev(heights) / math.sqrt(bits):.3f}"
        )
    largest = max((height(n) / math.log2(n), n) for n in range(10**3, 10**6))
    print(
        f"largest h(n)/log2 n for 10^3 <= n < 10^6: {largest[0]:.3f} at n = {largest[1]}"
    )


if __name__ == "__main__":
    main()
