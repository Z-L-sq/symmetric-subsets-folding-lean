"""Recompute the paper's finite certificates using only Python's standard library.

Run with Python 3.9 or later.  This is an independent, optional check.  Neither
Lean nor the proof of the finite-to-continuous step calls this program.
"""
from fractions import Fraction as F
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "Folding" / "Folding"
PAPER = HERE.parent / "Paper"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def packed_row(filename, n, width):
    # Lean extracts its first entry from the least significant digits.
    code = read(LEAN / filename)
    pattern = r"\((0x[\da-fA-F]+)\s*>>>\s*\((\d+)\*i\)\)\s*%\s*(\d+)"
    match = re.search(pattern, code)
    require(match is not None, "Missing Lean data in " + filename)
    number = int(match[1], 16)
    require(int(match[2]) == width and int(match[3]) == 1 << width, "Width error")
    require(number >> (n * width) == 0, "Unaccounted high bits")
    return [(number >> (width * i)) % (1 << width) for i in range(n)]


def decimal_row(n):
    code = read(LEAN / "Data.lean")
    match = re.search(r"def data" + str(n) + r"\b[^=]*=\s*\((\d+)\s*/", code)
    require(match is not None, "Missing row in Data.lean")
    number = int(match[1])
    return [number // (100000**i) % 100000 for i in range(n)]


def table(u, d, expected_peak, expected_ratio, *, p=F(1, 2), knot=None):
    n = len(u)
    require(n > 0 and d > 0 and all(0 <= a <= d for a in u), "Height check")
    require(F(sum(u), n * d) == p, "Wrong total")
    # Direct ordered-pair count.  No fast polynomial multiplication or FFT.
    pairs = [(i, a) for i, a in enumerate(u) if a]
    counts = [0] * (2 * n + 1)
    for i, a in pairs:
        for j, b in pairs:
            counts[i + j + 1] += a * b
    peak = max(counts)
    require(peak == expected_peak, "Unexpected peak")
    require(sum(counts) == sum(u) ** 2, "Wrong total of convolution coefficients")
    if knot is not None:
        require(counts[knot] == peak, "Wrong peak location")
    ratio = F(peak, n * d * d)
    require(ratio == expected_ratio, "Wrong ratio")
    print(f"n={n:4d}  d={d:7d}  p={str(p):>5}  max={peak:16d}  "
          f"first k={counts.index(peak):4d}  B={ratio}")
    if n <= 18:
        print("    C[1..2n-1] =", " ".join(map(str, counts[1:-1])))
    return counts


def main():
    small = [int(b) for b in "111101000011000011"]
    coeffs = table(small, 1, 4, F(2, 9), knot=18)
    require(coeffs[10] == 0, "Check fold at c=5/18")
    table([2, 0, 1, 2, 0, 2, 2, 2], 2, 12, F(3, 8), p=F(11, 16))
    table([63, 22, 16, 13, 11, 71, 49, 41, 36, 33], 71, 9895, F(1979, 10082))
    table([23, 2, 0, 8, 20, 0, 10, 4, 18, 22, 15, 16], 23, 1244, F(311, 1587))
    row16 = [43, 29, 39, 41, 45, 22, 0, 27, 0, 43, 30, 3, 5, 11, 14, 48]
    require(decimal_row(16) == row16, "Lean mismatch for n=16")
    table(row16, 50, 7800, F(39, 200), knot=14)
    table(decimal_row(48), 1000, 9215929, F(9215929, 48000000))
    table(decimal_row(192), 10000, 3678668884, F(919667221, 4800000000))
    # The printed hexadecimal string instead reads left-to-right, most significant bit first.
    source = read(PAPER / "row.tex").split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    bits = "".join(format(int(c, 16), "04b") for c in "".join(source.split()))
    require(len(bits) == 4180 and bits[-2:] == "00", "Bad padding")
    black = list(map(int, read(HERE / "ink4178.txt").split()))
    require(list(map(int, bits[:-2])) == black == packed_row("Ink.lean", 4178, 1),
            "Paper, text and Lean do not describe the same strip")
    table(black, 1, 820, F(410, 2089), knot=1814)
    fine = list(map(int, read(HERE / "fine2512.txt").split()))
    require(fine == packed_row("Fine.lean", 2512, 23), "Fine.lean data mismatch")
    upper = F(2114144937693065, 11047892835893248)
    table(fine, 2**22, 8456579750772260, upper, knot=2512)
    require(upper < F(191362, 10**6) < F(39, 200), "Decimal rounding check")
    # The last comparison with pi is proved in Lean using Real.pi_gt_d4.
    require(16 * F(410, 2089) < F(31415, 10000), "Strict comparison check")
    print("PASS. All reported counts and fractions agree.")


if __name__ == "__main__":
    main()
