import Folding.Realize
import Folding.Data
import Mathlib.Analysis.Real.Pi.Bounds

/-! Refine every cell before assigning stripe periods. This removes the
single diagonal error. The upper bounds apply to actual measurable sets. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Folding

theorem grid_realize {n : ℕ} {w : Fin n → ℝ} {p h B : ℝ}
    (hh : 0 < h) (full : (n:ℝ)*h = 1)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (hm : (∑ i, w i)*h = p)
    (hb : ∀ t, grid h w t ≤ B) : delta p ≤ B := by
  apply shrink_error (Z := h)
  intro m hm'
  have hmR : 0 < (m:ℝ) := by positivity
  let q := h / (m:ℝ)
  have hq : 0 < q := div_pos hh hmR
  let a (i : Fin n × Fin m) := (i.1.val:ℝ)*h + (i.2.val:ℝ)*q
  let v (i : Fin n × Fin m) := w i.1
  let T (i : Fin n) (j : Fin m) := patch a q (i,j)
  have id (i : Fin n) (j : Fin m) :
      T i j = bar (i.val*h) (h/m) 1 j.val := by
    simp [T,patch,a,q,bar]
  have sub (i : Fin n) (j : Fin m) : T i j ⊆ cell h i.val := by
    rw [id]
    exact bar_in hh.le (le_refl 1) _ j
  have ds (i : Fin n) : Pairwise fun j k => Disjoint (T i j) (T i k) := by
    intro j k hj
    rw [id,id]
    exact bars_apart _ hq.le (le_refl 1) m hj
  have dp : Pairwise fun i j => Disjoint (patch a q i) (patch a q j) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ne
    by_cases hg : i=k
    · subst k
      exact ds i (show j ≠ l from fun p => ne (by rw [p]))
    · exact (cell_apart hh.le (show i.val ≠ k.val from fun p => hg (Fin.ext p))).mono
        (sub i j) (sub k l)
  apply realize_cells (w := v) hq dp
  · rintro ⟨i,j⟩ x hx
    have hz := sub i j hx
    have i' : (i.val:ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n by omega)
    refine ⟨le_trans (by positivity) hz.1.le, hz.2.le.trans ?_⟩
    linarith only [full,mul_le_mul_of_nonneg_right i' hh.le]
  · exact fun i => hw i.1
  · rw [Fintype.sum_prod_type]
    simp only [v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum]
    unfold q
    rw [← hm]
    field_simp
  · intro t
    apply le_trans _ (hb t)
    unfold weighted grid
    simp only [weighted,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    change (∑ k, ∑ l, w i * w j * cross (T i k) (T j l) t) ≤ _
    simp only [← Finset.mul_sum]
    rw [sum_cross_both (ds i) (fun _ => measurableSet_Ioo) (fun _ => measure_Ioo_lt_top)
      (ds j) (fun _ => measurableSet_Ioo) (fun _ => measure_Ioo_lt_top)]
    exact mul_le_mul_of_nonneg_left
      (cross_sub (iUnion_subset (sub i)) (iUnion_subset (sub j)) measure_Ioo_lt_top t)
      (mul_nonneg (hw i).1 (hw j).1)

theorem certificate_upper {n d b : ℕ} {u : ℕ → ℕ}
    (hn : 0 < n) (hd : 0 < d) (hc : check u n d b = true) :
    delta (1/2) ≤ (b:ℝ) / (n*d^2:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := checked hn hd hc
  have hn' : (0:ℝ)<n := by positivity
  exact grid_realize (by positivity) (by field_simp) h1 h2 h3

theorem small_upper : delta (1/2) ≤ 39/200 := by
  refine (certificate_upper (by norm_num) (by norm_num) cert16).trans ?_
  norm_num

theorem improved_upper : delta (1/2) ≤ 919667221 / 4800000000 := by
  refine (certificate_upper (by norm_num) (by norm_num) cert192).trans ?_
  norm_num

theorem below_original : delta (1/2) < Real.pi/16 := by
  refine lt_of_le_of_lt small_upper ?_
  linarith only [Real.pi_gt_d2]

/-- Explicit refutation at density 1/2 of the proposed formula in §4.1. -/
theorem formula_false :
    ¬ ∀ p : ℝ, p ∈ Icc (0:ℝ) 1 → delta p = max (2*p-1) (Real.pi/4*p^2) := by
  intro h
  have q := le_max_right (2*(1/2)-1) (Real.pi/4*(1/2)^2)
  rw [← h (1/2) (by norm_num)] at q
  linarith only [q,below_original]

end Folding
