import Sharp.Finish

/-! A rational enclosure of the full measurable problem at a
prescribed precision. See Sharp/Finish.lean and the supplement on sampling. -/
noncomputable section
open Folding
namespace Sharp

theorem enclosure (m : ℕ) (hm : 0 < m) :
    mesh (2*m) - 1/(m:ℝ) ≤ delta (1/2) ∧ delta (1/2) ≤ mesh (2*m) := by
  obtain ⟨h₁,h₂⟩ := certified (n := 2*m) (by positivity)
  have e : 2 / ((2*m:ℕ):ℝ) = 1/(m:ℝ) := by push_cast; field_simp
  rw [e] at h₂
  exact ⟨by linarith,h₁⟩

theorem unique_value (x : ℝ) :
    (∀ m : ℕ, 0 < m → mesh (2*m) - 1/(m:ℝ) ≤ x ∧ x ≤ mesh (2*m)) ↔
    x = delta (1/2) := by
  refine ⟨fun h => ?_, fun he => by rw [he];exact enclosure⟩
  by_contra hne
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
  have b := h (k+1) (by omega)
  have c := enclosure (k+1) (by omega)
  push_cast at b c
  exact (not_lt.mpr (abs_le.mpr ⟨by linarith [b.1,c.2], by linarith [c.1,b.2]⟩)) hk

end Sharp
