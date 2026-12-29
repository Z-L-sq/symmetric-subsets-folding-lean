import Sharp.Roots
import Mathlib.Analysis.Real.Pi.Bounds

/-! Two elementary chord estimates.  The second uses a vanishing higher
moment to improve the estimate by Cauchy-Schwarz alone. -/
noncomputable section
open scoped Real ComplexConjugate
open Real
namespace Sharp

variable {a : ℝ}

/-- Compare the sine curve with its chord over [0, π/6]. -/
lemma small_arc (ha : 0 ≤ a) (hb : a ≤ π/6) : 3*a ≤ π * sin a := by
  let x := 6*a/π
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    (show (π/6) ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩)
    (sub_nonneg.mpr hx') hx (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero,sin_pi_div_six] at h
  have e : x*(π/6) = a := by unfold x; field_simp
  rw [e] at h
  have t : x * π = 6*a := div_mul_cancel₀ _ pi_ne_zero
  linarith only [t,mul_le_mul_of_nonneg_right h pi_pos.le]

/-- Compare the sine curve with its chord over [π/6, π/2]. -/
lemma large_arc (ha : π/6 ≤ a) (hb : a ≤ π/2) :
    3*a + π/2 ≤ π * (2*sin a) := by
  let x := (3*a-π/2)/π
  have hx : 0 ≤ x := div_nonneg (by linarith) pi_pos.le
  have hx' : x ≤ 1 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (π/6) ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩)
    (show (π/2) ∈ Set.Icc (0:ℝ) π from ⟨pi_div_two_pos.le,half_le_self pi_pos.le⟩)
    (sub_nonneg.mpr hx') hx (by ring)
  simp only [smul_eq_mul,sin_pi_div_six,sin_pi_div_two] at h
  have t : x * π = 3*a-π/2 := div_mul_cancel₀ _ pi_ne_zero
  rw [show (1-x)*(π/6)+x*(π/2) = a by linarith only [t]] at h
  linarith only [t,mul_le_mul_of_nonneg_right h pi_pos.le]

lemma arc_length (ha : 0 ≤ a) (hb : a ≤ π/2) :
    24*a ≤ π * (4*(2*sin a) + (2*sin a)^2) := by
  rcases le_total a (π/6) with h|h
  · linarith only [small_arc ha h,mul_nonneg pi_pos.le (sq_nonneg (2*sin a))]
  · linarith only [large_arc h hb,mul_nonneg pi_pos.le (sq_nonneg (2*sin a-2))]

lemma osc_est {r : ℝ} (hr : 5 ≤ r) (ha : 0 ≤ a) (hb : a ≤ π/2) :
    (2*cos (r*a))^2 ≤ (3/2)*(r*(2*sin a)-3)^2 + 1/2 := by
  have hr' : 0 ≤ r := by linarith
  rcases le_total a (π/6) with h|h
  · let u := r*(2*sin a)
    have g₁ : u ≤ 2*(r*a) := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_left (Real.sin_le ha) hr']
    have g₂ : 2*(r*a) ≤ (π/3)*u := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_left (small_arc ha h) hr']
    have hl : |2*(r*a)-π| ≤ (11/10)*|u-3| + 1/5 := by
      rw [abs_le]
      constructor
      · linarith only [g₁,neg_le_abs (u-3),abs_nonneg (u-3),pi_lt_d2]
      · linarith only [g₂,mul_le_mul_of_nonneg_left (le_abs_self (u-3)) pi_pos.le,
          mul_le_mul_of_nonneg_right pi_lt_d2.le (abs_nonneg (u-3)),abs_nonneg (u-3)]
    have hc := abs_sin_le_abs (x := r*a-π/2)
    rw [sin_sub_pi_div_two,abs_neg] at hc
    have hd : |2*cos (r*a)| ≤ (11/10)*|u-3| + 1/5 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [show 2*(r*a)-π = 2*(r*a-π/2) by ring,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)] at hl
      linarith only [hc,hl]
    change _ ≤ (3/2)*(u-3)^2 + _
    have H := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at H
    have b := sq_nonneg (29*|u-3|-22)
    linarith only [H,b,sq_abs (u-3)]
  · have h1 : 1 ≤ 2*sin a := by
      apply le_of_mul_le_mul_left _ pi_pos
      linarith only [h,large_arc h hb]
    have he : 5 ≤ r*(2*sin a) := hr.trans (le_mul_of_one_le_right hr' h1)
    have hf := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ r*(2*sin a)-1 by linarith)
    nlinarith only [hf,Real.cos_sq_le_one (r*a)]



open Complex
variable {N j : ℕ}

lemma circle_angle (hN : 0 < N) (hj : j ≤ N) :
    ∃ a : ℝ, (0 ≤ a ∧ a ≤ π/2) ∧ ↑N * a = π * (min j (N-j) : ℕ) ∧
      ‖root N^j - 1‖ = 2*Real.sin a ∧
      ∀ r : ℕ, ‖(root N^j)^r + 1‖^2 = (2*Real.cos (r*a))^2 := by
  let k := min j (N-j)
  let a := π * k / (N:ℝ)
  have hp : (0:ℝ) < N := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ π/2 := by
    have le : 2*(k:ℝ) ≤ N := by
      exact_mod_cast (show 2*k ≤ N by unfold k; omega)
    exact (div_le_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_left le pi_pos.le])
  refine ⟨a,⟨ha,hb⟩,mul_div_cancel₀ _ hp.ne',?_⟩
  have he : root N ^ k = root N ^ j ∨ root N ^ k = conj (root N ^ j) := by
    rcases le_total j (N-j) with h|h
    · left; rw [show k = j from min_eq_left h]
    right
    have g : root N^k * root N^j = 1 := by
      rw [← pow_add,show k + j = N by unfold k; omega,root_full hN]
    calc
      _ = root N^k * (root N^j * conj (root N^j)) := by
        rw [unit_conj (by simp [norm_pow]),mul_one]
      _ = _ := by rw [← mul_assoc,g,one_mul]
  have hroot : root N^k = Complex.exp (I * ↑(2*a)) := by
    rw [root_pow,show 2*π*(k:ℝ)/N = 2*a by unfold a;ring]
  constructor
  · have hnorm : ‖root N^j - 1‖ = ‖root N^k - 1‖ := by
      rcases he with h|h
      · rw [h]
      · rw [h,← Complex.norm_conj (root N^j - 1),map_sub,map_one]
    rw [hnorm,hroot,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])))]
  intro r
  have hnorm : ‖(root N^j)^r + 1‖ = ‖(root N^k)^r + 1‖ := by
    rcases he with h|h
    · rw [h]
    · rw [h,← Complex.norm_conj ((root N^j)^r + 1),map_add,map_pow,map_one]
  have heq : Complex.exp (I * ↑(2*(r*a)+π)) = -(root N^k)^r := by
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm I (π:ℂ),exp_pi_mul_I,mul_neg_one,
        hroot,← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hdist : ‖(root N^k)^r + 1‖ = ‖Complex.exp (I * ↑(2*(r*a)+π)) - 1‖ := by
    rw [heq,← neg_add',norm_neg]
  rw [hnorm,hdist,Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2*(r*a)+π)/2 = r*a+π/2 by ring,Real.sin_add_pi_div_two,Real.norm_eq_abs,sq_abs]

end Sharp
