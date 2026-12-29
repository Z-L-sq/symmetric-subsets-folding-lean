import Folding.Rate

/-! Two short hand-checkable rows at density 1/2 and a step-function
proof of the known large-density regime, Proposition 3.10 of [MO]. -/
open Set
namespace Folding

def hand10 (i : ℕ) := (33364149711113162263 / 100^i) % 100
def hand12 (i : ℕ) := (161522180410002008000223 / 100^i) % 100
def dense8 (i : ℕ) := (22202102 / 10^i) % 10

theorem hand10_checked : check hand10 10 71 9895 = true := by decide +kernel
theorem hand12_checked : check hand12 12 23 1244 = true := by decide +kernel

theorem hand10_upper : delta (1/2) ≤ 1979/10082 := by
  refine (certificate_upper (by norm_num) (by norm_num) hand10_checked).trans ?_
  norm_num

theorem hand12_upper : delta (1/2) ≤ 311/1587 := by
  refine (certificate_upper (by norm_num) (by norm_num) hand12_checked).trans ?_
  norm_num

theorem dense_table :
    allLt (fun i => decide (dense8 i ≤ 2)) 8 = true ∧ natSum dense8 8 = 11 ∧
      allLt (fun k => decide (count dense8 8 k ≤ 12)) 17 = true := by decide +kernel

theorem dense_anchor : delta (11/16) ≤ 3/8 := by
  obtain ⟨hh,he,hb⟩ := dense_table
  simp only [allLt_iff,decide_eq_true_eq] at hh hb
  apply step_upper (w := levels 8 2 dense8) (by norm_num)
  · intro i
    have h : (dense8 i.val:ℝ) ≤ 2 := by exact_mod_cast hh _ i.isLt
    unfold levels
    norm_num
    constructor
    · positivity
    · linarith
  · rw [levels_sum,he]
    norm_num
  · intro k
    have h : count dense8 8 k ≤ 12 := by
      by_cases e : k < 17
      · exact hb k e
      · rw [count_far dense8 (by omega : 2*8 ≤ k)]
        omega
    have h' : (count dense8 8 k:ℝ) ≤ 12 := by exact_mod_cast h
    rw [levels_diag]
    norm_num
    linarith

theorem linear_tail {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : x ≤ y) (hy : y ≤ 1)
    (he : delta x ≤ 2*x-1) : delta y = 2*y-1 := by
  refine le_antisymm ?_ (center_lower (hx.1.trans h) hy)
  rcases h.eq_or_lt with e|e
  · rwa [← e]
  let q := (y-x)/(1-x)
  have hd : 0 < 1-x := by linarith
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  have hg : (1-q)*x+q = y := by
    have hh : q*(1-x) = y-x := div_mul_cancel₀ _ hd.ne'
    linarith
  rw [← hg]
  exact (interpolate hx.1 hx.2 hq).trans (by
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (1-q))])

theorem dense_exact {p : ℝ} (h : 11/16 ≤ p) (h' : p ≤ 1) : delta p = 2*p-1 :=
  linear_tail (by norm_num) h h' (by linarith only [dense_anchor])

end Folding
