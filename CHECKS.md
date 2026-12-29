# Finite verification record

Local run with Python 3.10, Node.js 24 or GCC 13 as applicable. Commands are in the [README](README.md). These checks cover the programs and data indicated below.

## verify.py

```text
n=  18  d=      1  p=  1/2  max=               4  first k=   4  B=2/9
    C[1..2n-1] = 1 2 3 4 3 4 3 2 2 0 3 4 4 4 2 2 4 4 4 4 3 4 3 0 0 0 2 4 2 0 0 0 1 2 1
n=   8  d=      2  p=11/16  max=              12  first k=   6  B=3/8
    C[1..2n-1] = 4 0 4 8 1 12 12 12 12 12 12 8 12 8 4
n=  10  d=     71  p=  1/2  max=            9895  first k=  15  B=1979/10082
    C[1..2n-1] = 3969 2772 2500 2342 2214 9846 9819 9880 9875 9890 9789 9852 9873 9856 9895 6186 4002 2376 1089
n=  12  d=     23  p=  1/2  max=            1244  first k=   9  B=311/1587
    C[1..2n-1] = 529 92 4 368 952 80 524 544 1244 1244 1242 1244 1236 1200 1232 1224 800 1232 1152 1236 929 480 256
n=  16  d=     50  p=  1/2  max=            7800  first k=  14  B=39/200
    C[1..2n-1] = 1849 2494 4195 5788 7769 7700 6467 7728 5395 7784 7772 7782 7658 7800 7799 7798 7682 7722 7691 7786 3864 1366 3847 1894 5059 3074 549 788 1252 1344 2304
n=  48  d=   1000  p=  1/2  max=         9215929  first k=  67  B=9215929/48000000
n= 192  d=  10000  p=  1/2  max=      3678668884  first k= 163  B=919667221/4800000000
n=4178  d=      1  p=  1/2  max=             820  first k=1814  B=410/2089
n=2512  d=4194304  p=  1/2  max=8456579750772260  first k=2512  B=2114144937693065/11047892835893248
PASS. All reported counts and fractions agree.
```

## verify_five.py

```text
Upper witness, C[1..55] = 1 2 3 2 1 0 0 0 2 4 6 4 2 0 0 0 3 4 5 2 3 4 6 6 6 6 6 6 6 6 6 6 5 4 4 6 6 4 2 2 1 4 5 6 3 4 5 6 6 4 3 2 3 2 1
Verified 52 clauses, 276 retained rows, 668 signed sums.
o=0  forks=435  leaves=2298  depth=12
o=1  forks=363  leaves=1830  depth=10
o=2  forks=674  leaves=3247  depth=11
o=3  forks=404  leaves=2007  depth=11
o=4  forks=442  leaves=2347  depth=12
PASS. Checked 11729 contradictions. Sharp five-interval ratio 6/28 = 3/14.
```
