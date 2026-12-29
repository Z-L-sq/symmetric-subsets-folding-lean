import Folding.Upper
import Folding.Ink
import Folding.Fine

/-! Explicit finite black-and-white counterexample, and a separate
stronger bound via fractional step functions. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Folding

def block (u : ℕ → ℕ) (h : ℝ) (i : ℕ) := if u i = 1 then cell h i else ∅
def paper (u : ℕ → ℕ) (n : ℕ) := ⋃ i : Fin n, block u (1/n) i.val

theorem binary_row {n b : ℕ} {u : ℕ → ℕ} (hn : 0 < n) (hc : check u n 1 b = true) :
    Legal (paper u n) (1/2) ∧
    (∀ t, score (paper u n) t = grid (1/n) (levels n 1 u) t) ∧
    peak (paper u n) ≤ (b:ℝ)/n := by
  let h : ℝ := 1/n
  have hh : 0 < h := by unfold h; positivity
  have he : (n:ℝ)*h = 1 := by unfold h; field_simp
  let T := fun i : Fin n => block u h i.val
  have hs (i : Fin n) : T i ⊆ cell h i.val := by
    unfold T block
    split
    · exact Subset.rfl
    · exact empty_subset _
  have hd : Pairwise fun i j => Disjoint (T i) (T j) :=
    fun i j ne => (cell_apart hh.le (Fin.val_ne_of_ne ne)).mono (hs i) (hs j)
  have hm (i : Fin n) : MeasurableSet (T i) := by
    unfold T block
    split
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hf (i : Fin n) : volume (T i) < ∞ :=
    (measure_mono (hs i)).trans_lt measure_Ioo_lt_top
  have hu (i : Fin n) : u i.val = 0 ∨ u i.val = 1 := by
    have g := hc
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, allLt_iff] at g
    have hi := g.1.1 i.val i.isLt
    omega
  have ht (i : Fin n) : len (T i) = levels n 1 u i * h := by
    unfold T block levels
    rcases hu i with e|e
    · simp [e,len]
    · simp [e,cell_len hh.le]
  have hp (t) : score (paper u n) t = grid (1/n) (levels n 1 u) t := by
    change cross (⋃ i, T i) (⋃ i, T i) t = grid h (levels n 1 u) t
    rw [← sum_cross_both hd hm hf hd hm hf]
    unfold grid weighted
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold T block levels
    rcases hu i with e|e <;> rcases hu j with g|g <;>
      simp [e,g,cross,len,common,rev]
  obtain ⟨_,ha,hg⟩ := checked hn (by norm_num) hc
  refine ⟨⟨?_,(MeasurableSet.iUnion hm).nullMeasurableSet,?_⟩,hp,?_⟩
  · apply iUnion_subset
    intro i x hx
    have hi := hs i hx
    have hu : (i.val:ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n from i.isLt)
    exact ⟨le_trans (by positivity) hi.1.le, by linarith only [hi.2,mul_le_mul_of_nonneg_right hu hh.le,he]⟩
  · change volume.real (⋃ i, T i) = _
    rw [measureReal_iUnion_fintype hd hm (fun i => (hf i).ne)]
    change ∑ i, len (T i) = _
    simp_rw [ht]
    rw [← Finset.sum_mul]
    exact ha
  · apply peak_le
    intro t
    rw [hp t]
    simpa using hg t

theorem binary_peak {u : ℕ → ℕ} {n k b : ℕ} (hn : 0 < n) (hc : check u n 1 b = true)
    (hk : count u n k = b) :
    peak (paper u n) = (b:ℝ)/n ∧ score (paper u n) ((k:ℝ)/n) = (b:ℝ)/n := by
  obtain ⟨hs,he,hb⟩ := binary_row hn hc
  have hx : score (paper u n) ((k:ℝ)/n) = (b:ℝ)/n := by
    rw [he,show (k:ℝ)/n = k*(1/(n:ℝ))+0 by ring,
      grid_linear _ (by positivity) (by norm_num) (by positivity),levels_diag,hk]
    simp [div_eq_mul_inv,mul_comm]
  exact ⟨le_antisymm hb (hx ▸ score_le_peak hs.fin ((k:ℝ)/n)),hx⟩

def counterexample := paper ink4178 4178

set_option maxRecDepth 32768 in
theorem witness_knot : count ink4178 4178 1814 = 820 := by decide +kernel

theorem explicit_strip :
    Legal counterexample (1/2) ∧
    peak counterexample = 410/2089 ∧
    score counterexample (907/2089) = 410/2089 ∧
    peak counterexample < Real.pi/16 := by
  have h := binary_peak (by norm_num) ink4178_cert witness_knot
  norm_num only [Nat.cast_ofNat] at h
  have h1 : peak counterexample = 410/2089 := h.1
  refine ⟨(binary_row (by norm_num) ink4178_cert).1,h1,h.2,?_⟩
  linarith only [h1,Real.pi_gt_d4]

theorem small_peak_knot : count data16 16 14 = 7800 := by decide +kernel

set_option maxRecDepth 32768 in
theorem fine_peak_knot : count fine2512 2512 2512 = 8456579750772260 := by
  decide +kernel

theorem fine_upper :
    delta (1/2) ≤ 2114144937693065 / 11047892835893248 := by
  refine (certificate_upper (by norm_num) (by norm_num) fine2512_cert).trans ?_
  norm_num

theorem upper_decimal : delta (1/2) < 191362/1000000 := by
  linarith only [fine_upper]

end Folding
