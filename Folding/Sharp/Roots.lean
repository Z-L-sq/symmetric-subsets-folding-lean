import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Equally spaced points on the circle.  We use only a chord bound and a
finite geometric sum, including for the quadrature identities below. -/
noncomputable section
open Finset Complex
open scoped ComplexConjugate Real
namespace Sharp

variable {N i j r : ℕ}

def root (N : ℕ) : ℂ := exp (I * ↑(2 * π / (N : ℝ)))

@[simp] lemma root_norm (N : ℕ) : ‖root N‖ = 1 := norm_exp_I_mul_ofReal _

lemma unit_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,hz]
  norm_num

lemma root_pow (N j : ℕ) : root N ^ j = exp (I * ↑(2 * π * j / (N : ℝ))) := by
  rw [root,← exp_nat_mul]
  push_cast
  congr 1
  ring

lemma root_full (hN : 0 < N) : root N ^ N = 1 := by
  rw [root_pow,mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)]
  push_cast
  rw [mul_comm,exp_two_pi_mul_I]

lemma root_stride (N : ℕ) (hr : 0 < r) : root (N*r) ^ r = root N := by
  rw [root_pow,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (r:ℝ) ≠ 0)]
  rfl

/-- On the unit circle the shorter arc is controlled by its chord. -/
lemma chord (hN : 0 < N) (hj : j ≤ N) :
    4 * (min j (N-j) : ℕ) ≤ (N:ℝ) * ‖root N ^ j - 1‖ := by
  have hp : (0:ℝ) < N := by positivity
  have h1 := Real.le_sin_mul (x := 2 * (min j (N-j) : ℕ) / (N:ℝ))
    (by positivity) ((div_le_iff₀ hp).mpr (by
      rw [one_mul]
      exact_mod_cast (show 2 * min j (N-j) ≤ N by omega)))
  have he : Real.sin (π/2 * (2 * (min j (N-j) : ℕ) / (N:ℝ))) =
      Real.sin (2 * π * j / (N:ℝ) / 2) := by
    rcases le_total j (N-j) with h|h
    · rw [min_eq_left h]
      congr 1
      ring
    · rw [min_eq_right h,Nat.cast_sub hj,← Real.sin_pi_sub (2*π*j/(N:ℝ)/2)]
      congr 1
      field_simp
  rw [he,div_le_iff₀ hp] at h1
  rw [root_pow,norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  linarith only [h1,mul_le_mul_of_nonneg_left
    (le_abs_self (2*Real.sin (2*π*j/(N:ℝ)/2))) hp.le]

lemma root_short {j : ℕ} (h : 0 < j) (hj : j < N) : root N ^ j ≠ 1 := by
  intro e
  have a := chord (h.trans hj) hj.le
  rw [e,sub_self,norm_zero,mul_zero] at a
  have b : (0:ℝ) < (min j (N-j) : ℕ) := by
    exact_mod_cast (show 0 < min j (N-j) by omega)
  linarith only [a,b]

lemma root_inj (hi : i < N) (hj : j < N) (he : root N ^ i = root N ^ j) : i = j := by
  have step {a b : ℕ} (hab : a < b) (hb : b < N) (eq : root N ^ a = root N ^ b) : False := by
    have hz : root N ≠ 0 := by
      intro e
      have g := root_norm N
      simp [e] at g
    apply root_short (N := N) (j := b-a) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero a hz)
    rw [← pow_add,Nat.add_sub_of_le hab.le,mul_one,eq]
  rcases lt_trichotomy i j with h|h|h
  · exact (step h hj he).elim
  · exact h
  · exact (step h hi he.symm).elim

lemma ortho (hi : i < N) (hj : j < N) :
    (∑ k ∈ range N, (root N^k)^i * (conj (root N^k))^j) =
      if i = j then (N:ℂ) else 0 := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    have h (k : ℕ) : (root N^k)^i * (conj (root N^k))^i = 1 := by
      rw [← mul_pow,unit_conj (by simp [norm_pow]),one_pow]
    simp only [h]
    simp
  rw [if_neg he]
  let z := root N^i * conj (root N^j)
  have hn : z ≠ 1 := by
    intro h
    apply he (root_inj hi hj _)
    have g := congrArg (fun v : ℂ => v * root N ^ j) h
    have hu := unit_conj (z := root N^j) (by simp [norm_pow])
    dsimp only [z] at g
    rwa [mul_assoc,mul_comm (conj _),hu,mul_one,one_mul] at g
  have hf : z^N = 1 := by
    unfold z
    rw [mul_pow,← map_pow,pow_right_comm _ i,pow_right_comm _ j,root_full (by omega)]
    simp
  have hp (k : ℕ) : (root N^k)^i * (conj (root N^k))^j = z^k := by
    unfold z
    rw [mul_pow,← map_pow,← map_pow,pow_right_comm _ i,pow_right_comm _ j]
  simp only [hp]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
  rw [geom_sum_mul,hf,sub_self]

end Sharp
