import Five.Geometry
import Folding.Four

/-! A matching upper bound using exactly five intervals and 28 equal cells. -/
open Set MeasureTheory Folding Filter
open scoped ENNReal
noncomputable section
namespace Five
namespace Example

def record (i : Fin 5) : Seg :=
  match i.val with
  | 0 => ⟨0,3/28,by norm_num⟩
  | 1 => ⟨8/28,11/28,by norm_num⟩
  | 2 => ⟨16/28,17/28,by norm_num⟩
  | 3 => ⟨20/28,24/28,by norm_num⟩
  | _ => ⟨25/28,1,by norm_num⟩

theorem arranged : Spread record := by
  refine ⟨?_,by norm_num [record],by norm_num [record]⟩
  intro i j hij
  change i.val < j.val at hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [record]

def marked (k : ℕ) : ℕ :=
  if k < 3 ∨ (8 ≤ k ∧ k < 11) ∨ k = 16 ∨ (20 ≤ k ∧ k < 24) ∨ 25 ≤ k then 1 else 0

theorem rowOK : check marked 28 1 6 = true := by decide +kernel

theorem legal : Legal (strip record) (1/2) := by
  refine ⟨arranged.sub,(MeasurableSet.iUnion fun i => (record i).meas).nullMeasurableSet,?_⟩
  rw [arranged.length]
  norm_num [record,Seg.w]

theorem pieces : AtMostFive (strip record) :=
  ⟨record,arranged.ord,arranged.left,arranged.right,EventuallyEq.rfl⟩

theorem cover : strip record ⊆ ⋃ i : Fin 28, mask (1/28) marked i.val := by
  intro x hx
  let k := ⌊28*x⌋₊
  have hp : (k : ℝ) ≤ 28*x := Nat.floor_le (mul_nonneg (by norm_num) (arranged.sub hx).1)
  have hq : 28*x < (k:ℝ)+1 := Nat.lt_floor_add_one (28*x)
  obtain ⟨i,hl,hu⟩ := mem_iUnion.mp hx
  have he : x < 1 := hu.trans_le ((arranged.monotone_right (by omega : i ≤ 4)).trans arranged.right)
  have hk : k < 28 := by exact_mod_cast (show (k:ℝ)<28 by linarith)
  have ok : k < 3 ∨ (8 ≤ k ∧ k < 11) ∨ k = 16 ∨ (20 ≤ k ∧ k < 24) ∨ 25 ≤ k := by
    fin_cases i <;> norm_num [record] at hl hu
    · left; exact_mod_cast (show (k:ℝ) < 3 by linarith)
    · have g : 7 < k := by exact_mod_cast (show 7 < (k:ℝ) by linarith)
      have f : k < 11 := by exact_mod_cast (show (k:ℝ) < 11 by linarith)
      omega
    · have g : 15 < k := by exact_mod_cast (show 15 < (k:ℝ) by linarith)
      have f : k < 17 := by exact_mod_cast (show (k:ℝ) < 17 by linarith)
      omega
    · have g : 19 < k := by exact_mod_cast (show 19 < (k:ℝ) by linarith)
      have f : k < 24 := by exact_mod_cast (show (k:ℝ) < 24 by linarith)
      omega
    · have g : 24 < k := by exact_mod_cast (show 24 < (k:ℝ) by linarith)
      omega
  apply mem_iUnion.mpr
  refine ⟨⟨k,hk⟩,?_⟩
  change x ∈ mask _ _ k
  rw [mask,if_pos (show marked k = 1 from if_pos ok)]
  exact ⟨by linarith,by linarith⟩

theorem bound : peak (strip record) ≤ 3/14 := by
  apply peak_le
  intro t
  have hh := (checked (by norm_num) (by norm_num) rowOK).2.2 t
  refine (mask_le_grid cover t).trans (hh.trans ?_)
  norm_num

end Example
end Five
