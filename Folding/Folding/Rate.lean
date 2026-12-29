import Folding.Mix

/-! A quantitative answer to the secant-slope question in §4.1 of
Martin and O'Bryant. Only the area and center lower bounds are used. -/
open Set MeasureTheory
noncomputable section
namespace Folding

variable {S : Set ℝ} {p q y : ℝ}

theorem Legal.tangent (hs : Legal S p) : 3*p-1 ≤ 4*peak S := by
  have hh : (3*p + 4*(1-peak S))^2 ≤ 5^2 := by
    linarith only [hs.tent, sq_nonneg (4*p-3*(1-peak S))]
  nlinarith only [hh]

theorem Legal.coefficients (hs : Legal S p) :
    p-peak S ≤ (5/3)*p*(1-p) ∧ 1-peak S ≤ (5/3)*(1-p^2) := by
  have hp : 0 ≤ p := by rw [← hs.mass]; exact measureReal_nonneg
  have hm := peak_nn hs.fin
  rcases le_total p (3/5) with h|h
  · constructor
    · rcases le_total p (1/4) with e|e
      · nlinarith only [hm,mul_nonneg hp (sub_nonneg.mpr e),hp]
      · linarith only [hs.tangent,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]
    · nlinarith only [hm,hp,h]
  · have g := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs.mass_le)
    constructor <;> linarith only [hs.center,hs.mass_le,g]

theorem rate_mixed (hs : Legal S p) (hq : q ∈ Icc (0:ℝ) 1) :
    delta ((1-q)*p+q) - (5/3)*(((1-q)*p+q)^2-p^2) ≤ peak S := by
  have g := mul_le_mul_of_nonneg_left hs.coefficients.1
    (show 0 ≤ 2*q*(1-q) from mul_nonneg (mul_nonneg (by norm_num) hq.1) (sub_nonneg.mpr hq.2))
  have j := mul_le_mul_of_nonneg_left hs.coefficients.2 (sq_nonneg q)
  linarith only [g,j,mix_legal hs hq]

theorem rate_ordered (hp : 0 ≤ p) (h : p ≤ y) (hy : y ≤ 1) :
    delta y - delta p ≤ (5/3)*(y^2-p^2) := by
  rcases h.eq_or_lt with e|e
  · rw [e]
    simp
  let q := (y-p)/(1-p)
  have hd : 0 < 1-p := by linarith
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  have hg : (1-q)*p+q = y := by
    have hh : q*(1-p) = y-p := div_mul_cancel₀ _ hd.ne'
    linarith
  have hh : delta y - (5/3)*(y^2-p^2) ≤ delta p := by
    apply le_delta hp (h.trans hy)
    intro A ha
    simpa only [hg] using rate_mixed ha hq
  linarith

theorem rate (hp : p ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |delta y - delta p| ≤ (5/3)*(y+p)*|y-p| := by
  rcases le_total p y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_delta hp.1 h hy.2)),
        abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [rate_ordered hp.1 h hy.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone_delta hy.1 h hp.2)),
        abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [rate_ordered hy.1 h hp.2]

theorem secant (hp : p ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hne : y ≠ p) :
    |delta y - delta p| / |y-p| ≤ (10/3)*max p y := by
  rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  apply (rate hp hy).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [le_max_left p y,le_max_right p y]) (abs_nonneg _)

end Folding
