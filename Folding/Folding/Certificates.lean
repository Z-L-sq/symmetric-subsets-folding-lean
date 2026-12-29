import Folding.Grid

/-! Small kernel-checkable integer certificates. No native evaluation or
floating-point data is trusted. Index k is the knot t = k h. -/
open MeasureTheory Set
noncomputable section
namespace Folding

def natSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => natSum f n + f n

theorem natSum_eq (f : ℕ → ℕ) (n : ℕ) :
    natSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

def allLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allLt f n && f n

theorem allLt_iff {f : ℕ → Bool} {n : ℕ} : allLt f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    rw [allLt, Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,k⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|a
      · exact h i a
      · rwa [a]
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

def count (u : ℕ → ℕ) (n k : ℕ) : ℕ :=
  natSum (fun i => if i < k ∧ k-1-i < n then u i * u (k-1-i) else 0) n

def check (u : ℕ → ℕ) (n d b : ℕ) : Bool :=
  allLt (fun i => decide (u i ≤ d)) n &&
  decide (2 * natSum u n = n*d) &&
  allLt (fun k => decide (count u n k ≤ b)) (2*n+1)

theorem count_eq (u : ℕ → ℕ) (n k : ℕ) :
    count u n k = ∑ i : Fin n, ∑ j : Fin n,
      if i.val + j.val + 1 = k then u i.val * u j.val else 0 := by
  unfold count
  rw [natSum_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with p
  · let j : Fin n := ⟨k-1-i.val,p.2⟩
    rw [Finset.sum_eq_single j]
    · rw [if_pos (show i.val+j.val+1=k by dsimp [j]; omega)]
    · intro l _ ne
      apply if_neg
      intro he
      exact ne (Fin.ext (by dsimp [j]; omega))
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by omega)

theorem count_far (u : ℕ → ℕ) {n k : ℕ} (h : 2*n ≤ k) : count u n k = 0 := by
  rw [count_eq]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (by omega)

def levels (n d : ℕ) (u : ℕ → ℕ) (i : Fin n) : ℝ := (u i.val : ℝ) / d

theorem levels_diag (n d : ℕ) (u : ℕ → ℕ) (k : ℕ) :
    diag (levels n d u) k = (count u n k : ℝ) / (d:ℝ)^2 := by
  rw [count_eq]
  unfold diag levels
  push_cast
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp [div_mul_div_comm, pow_two]

theorem levels_sum (n d : ℕ) (u : ℕ → ℕ) :
    ∑ i, levels n d u i = (natSum u n : ℝ) / d := by
  rw [natSum_eq, ← Fin.sum_univ_eq_sum_range]
  simp only [levels,Nat.cast_sum,Finset.sum_div]

theorem checked {n d b : ℕ} {u : ℕ → ℕ}
    (hn : 0 < n) (hd : 0 < d) (hc : check u n d b = true) :
    (∀ i, 0 ≤ levels n d u i ∧ levels n d u i ≤ 1) ∧
    (∑ i, levels n d u i) * (1 / (n : ℝ)) = 1/2 ∧
    (∀ t, grid (1 / (n : ℝ)) (levels n d u) t ≤ (b:ℝ) / (n*d^2:ℝ)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, allLt_iff] at hc
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold levels
    refine ⟨by positivity,(div_le_iff₀ hd').mpr ?_⟩
    rw [one_mul]
    exact_mod_cast hc.1.1 i.val i.isLt
  · rw [levels_sum]
    have e : 2*(natSum u n:ℝ) = (n:ℝ)*d := by exact_mod_cast hc.1.2
    field_simp
    nlinarith
  · apply grid_le (by positivity) (by positivity)
    intro k
    rw [levels_diag]
    have hle : count u n k ≤ b := by
      by_cases h : k < 2*n+1
      · exact hc.2 k h
      · rw [count_far u (by omega)]
        exact Nat.zero_le _
    rw [div_mul_div_comm, one_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hle

end Folding
