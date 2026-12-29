# Symmetric subsets and the folding problem

**对折纸带与对称子集** · [综合研究笔记](pdf/Folding.pdf) · [四段证明](pdf/FourCases.pdf) · [五段证明](pdf/Five.pdf) · [离线演示](visuals/folding-strip.html)

在单位纸带上涂黑一半。给定折点 $c$，按展开后两侧的总重合长度计分。涂色者想把最高分压到最低。若黑色至多分成四段，最小值为 **2/9**。放宽到五段，最小值降到 **3/14**。不限段数时，本文没有得到精确值。

For measurable $A\subseteq[0,1]$ with $|A|=1/2$, define

$$
M(A)=\sup_{0\le t\le2}|A\cap(t-A)|,\qquad \Delta(1/2)=\inf_A M(A).
$$

Here $t=2c$. Both sides of the fold count. The score is the measure of the largest subset symmetric about the chosen center. The underlying question is from [Martin and O’Bryant, §4.1](https://arxiv.org/abs/math/0410004).

| Scope | Result | Lean statement |
| --- | --- | --- |
| [At most four intervals](pdf/FourCases.pdf) | Minimum 2/9, attained on 18 cells | [Folding.four_minimum](Verification/Audit.txt) |
| [At most five intervals](pdf/Five.pdf) | Minimum 3/14, attained on 28 cells | [Five.five_minimum](Verification/FiveAudit.txt) |
| [Unrestricted](pdf/Folding.pdf#page=5) | $\Delta(1/2)<0.191362$ | [Folding.upper_decimal](Verification/Audit.txt) |
| [Grid approximation](pdf/Sampling.pdf) | $Q(n)-2/n\le\Delta(1/2)\le Q(n)$ for every positive integer $n$ | [Sharp.certified](Verification/SamplingAudit.txt) |

The interval lower bounds allow arbitrary real endpoints. The finite grid problem $Q(n)$ uses cell densities in multiples of $1/(2n)$ with mean one half. Its error estimate gives a convergence guarantee. Computing the grid optimum can still be expensive.

For a concrete example, download the repository and open [the four-interval demo](visuals/folding-strip.html). It uses $[0,4]\cup[5,6]\cup[10,12]\cup[16,18]$ scaled by $1/18$. Move the fold to see the intersection and its score.

## Reproduce the finite checks

Use Python 3.10+ with assertions enabled. The Python programs use only the standard library. From the repository root, run the following in a POSIX shell.

```sh
cd Verification
python verify.py
python verify_five.py
```

[Recorded output](CHECKS.md) · [Automated checks](.github/workflows/checks.yml)

## Lean proofs

Lean 4.32.2 with Mathlib pinned to `905b95818eb32af7874a58b427f50c1711a5e96c`. Install elan and Git. Start at the repository root. The first run downloads dependencies and cached build artifacts.

```sh
export LEAN_NUM_THREADS=2
cd Folding
lake exe cache get Mathlib.Analysis.Real.Pi.Bounds Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.MeasureTheory.Group.Integral Mathlib.MeasureTheory.Group.Prod Mathlib.MeasureTheory.Integral.Prod Mathlib.MeasureTheory.Measure.Haar.Unique Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.MeasureTheory.Measure.Real Mathlib.Tactic.FinCases Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build Folding
lake env lean Audit.lean
lake env leanchecker --fresh -v Folding
lake build Five
lake env lean AuditFive.lean
lake env leanchecker --fresh -v Five
lake build Sharp
lake env lean AuditSharp.lean
lake env leanchecker --fresh -v Sharp
```

[Original build and replay report](Verification/Report.txt) · [Main audit](Folding/Audit.lean) · [Five intervals](Folding/AuditFive.lean) · [Grid error](Folding/AuditSharp.lean)

The original audits report only `propext`, `Classical.choice` and `Quot.sound` for the inspected statements. The automated workflow runs the finite checks. Run the commands above separately to replay Lean.

## Typesetting

Compile the [XeLaTeX source](Paper) twice from that directory using the matching PDF basename. Font fallbacks are defined in [format.tex](Paper/format.tex).

## Related work by ZLsq

- [Centered maximal halos of finite unions of intervals](https://github.com/Z-L-sq/centered-maximal-interval-halos)
- [Rotation overlap of half-measure sets on the circle](https://github.com/Z-L-sq/circle-rotation-overlap)
- [Sum-free subsets of Euclidean balls](https://github.com/Z-L-sq/sum-free-euclidean-balls)
