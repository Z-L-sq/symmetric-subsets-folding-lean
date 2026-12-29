import Folding.FourLower
import Folding.Certificates

/-! The four extremal intervals and the minimum over the whole restricted
class. The calculation of all grid coefficients is reduced in the kernel. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Folding

def mask (h : ℝ) (u : ℕ → ℕ) (i : ℕ) :=
  if u i = 1 then Ico ((i:ℝ)*h) ((i:ℝ)*h+h) else (∅ : Set ℝ)

theorem cross_ae {A A' B B' : Set ℝ} (ha : A =ᵐ[volume] A') (hb : B =ᵐ[volume] B')
    (t : ℝ) : cross A B t = cross A' B' t :=
  measureReal_congr (ae_eq_set_inter ha
    ((volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae_eq hb))

theorem mask_le_grid {S : Set ℝ} {u : ℕ → ℕ} {h : ℝ} {n : ℕ}
    (hs : S ⊆ ⋃ i : Fin n, mask h u i.val) (t : ℝ) :
    score S t ≤ grid h (levels n 1 u) t := by
  let M (i : Fin n) := mask h u i.val
  have hf : volume (⋃ i, M i) < ∞ := by
    refine (measure_iUnion_le M).trans_lt ?_
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    unfold M mask
    split
    · exact measure_Ico_lt_top
    · simp
  refine le_trans (cross_sub hs hs hf t) ((score_union_le M t).trans ?_)
  unfold grid weighted
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 ≤ levels n 1 u i * levels n 1 u j * cross (cell h i.val) (cell h j.val) t :=
    mul_nonneg (by unfold levels; positivity) measureReal_nonneg
  by_cases a : u i.val = 1
  · by_cases b : u j.val = 1
    · have ha : M i =ᵐ[volume] cell h i.val := by
        unfold M mask cell
        rw [if_pos a]
        exact Ioo_ae_eq_Ico.symm
      have hb : M j =ᵐ[volume] cell h j.val := by
        unfold M mask cell
        rw [if_pos b]
        exact Ioo_ae_eq_Ico.symm
      rw [cross_ae ha hb t]
      simp [levels,a,b]
    · have hz : cross (M i) (M j) t = 0 := by
        apply cross_zero
        simp [M,mask,b]
      rw [hz]
      exact hp
  · have hz : cross (M i) (M j) t = 0 := by
      apply cross_zero
      simp [M,mask,a]
    rw [hz]
    exact hp

namespace Example

def A : Seg := ⟨0,4/18,by norm_num⟩
def B : Seg := ⟨5/18,6/18,by norm_num⟩
def C : Seg := ⟨10/18,12/18,by norm_num⟩
def D : Seg := ⟨16/18,1,by norm_num⟩
def strip := four A B C D

def marked (i : ℕ) : ℕ :=
  if i < 4 ∨ i = 5 ∨ (10 ≤ i ∧ i < 12) ∨ 16 ≤ i then 1 else 0

theorem cert : check marked 18 1 4 = true := by decide +kernel

theorem legal : Legal strip (1/2) := by
  refine ⟨?_,(four_meas _ _ _ _).nullMeasurableSet,?_⟩
  · intro x hx
    simp only [strip,four,Seg.ink,A,B,C,D,mem_union,mem_Ioo] at hx
    rcases hx with ((⟨p,q⟩|⟨p,q⟩)|⟨p,q⟩)|⟨p,q⟩ <;> constructor <;> linarith
  · unfold strip
    rw [four_len (by norm_num [A,B]) (by norm_num [B,C]) (by norm_num [C,D])]
    norm_num [A,B,C,D,Seg.w]

theorem four_pieces : AtMostFour strip :=
  ⟨A,B,C,D,by norm_num [A],by norm_num [A,B],by norm_num [B,C],
    by norm_num [C,D],by norm_num [D],EventuallyEq.rfl⟩

theorem cover : strip ⊆ ⋃ i : Fin 18, mask (1/18) marked i.val := by
  intro x hx
  let k := ⌊18*x⌋₊
  have h₁ : (k : ℝ) ≤ 18*x := Nat.floor_le (mul_nonneg (by norm_num) (legal.sub hx).1)
  have h₂ : 18*x < (k:ℝ)+1 := Nat.lt_floor_add_one (18*x)
  simp only [strip,four,Seg.ink,A,B,C,D,mem_union,mem_Ioo] at hx
  have h : (k:ℝ) < 18 := by
    rcases hx with ((⟨p,q⟩|⟨p,q⟩)|⟨p,q⟩)|⟨p,q⟩ <;> linarith
  have hk : k < 18 := by exact_mod_cast h
  have ok : k < 4 ∨ k = 5 ∨ (10 ≤ k ∧ k < 12) ∨ 16 ≤ k := by
    rcases hx with ((⟨p,q⟩|⟨p,q⟩)|⟨p,q⟩)|⟨p,q⟩
    · left; exact_mod_cast (show (k:ℝ)<4 by linarith)
    · have g : 4 < k := by exact_mod_cast (show 4<(k:ℝ) by linarith)
      have e : k < 6 := by exact_mod_cast (show (k:ℝ)<6 by linarith)
      omega
    · have g : 9 < k := by exact_mod_cast (show 9<(k:ℝ) by linarith)
      have e : k < 12 := by exact_mod_cast (show (k:ℝ)<12 by linarith)
      omega
    · have g : 15 < k := by exact_mod_cast (show 15<(k:ℝ) by linarith)
      omega
  apply mem_iUnion.mpr
  refine ⟨⟨k,hk⟩,?_⟩
  change x ∈ mask _ _ k
  rw [mask,if_pos (show marked k = 1 from if_pos ok)]
  exact ⟨by linarith, by linarith⟩

theorem peak_eq : peak strip = 2/9 := by
  apply le_antisymm
  · apply peak_le
    intro t
    have HH := (checked (by norm_num) (by norm_num) cert).2.2 t
    refine (mask_le_grid cover t).trans (HH.trans ?_)
    norm_num
  · obtain ⟨t,_,ht⟩ := four_lower legal four_pieces
    exact ht.trans (score_le_peak legal.fin t)
end Example

/-- Sharp answer on the unit strip with half the length black, and at most
four interval components up to null modifications. -/
theorem four_minimum : IsLeast fourValues (2/9) := by
  refine ⟨⟨Example.strip,Example.legal,Example.four_pieces,Example.peak_eq⟩,?_⟩
  rintro _ ⟨S,hS,hf,rfl⟩
  obtain ⟨t,_,ht⟩ := four_lower hS hf
  exact ht.trans (score_le_peak hS.fin t)

end Folding
