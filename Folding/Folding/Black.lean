import Folding.Binary
import Folding.Attainment

/-! A finite, purely binary model at density one half. It uses exactly
m out of 2m cells. The mesh optimum in Finite.lean allows more levels
and has a uniform error estimate. Here no extra levels are needed. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace Folding
variable {m n : ℕ}

def bits (s : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then if (⟨i,h⟩ : Fin n) ∈ s then 1 else 0 else 0

def blackCost (s : Finset (Fin n)) :=
  (Finset.range (2*n+1)).sup fun k => count (bits s) n k

def choices (m : ℕ) : Finset (Finset (Fin (2*m))) :=
  Finset.univ.powersetCard m

theorem mem_choices {s : Finset (Fin (2*m))} : s ∈ choices m ↔ s.card = m := by
  simp [choices,Finset.mem_powersetCard]

theorem choices_nonempty (m : ℕ) : (choices m).Nonempty := by
  obtain ⟨s,_,he⟩ := Finset.exists_superset_card_eq
    (by simp : (∅ : Finset (Fin (2*m))).card ≤ m)
    (by rw [Fintype.card_fin];omega)
  exact ⟨s,mem_choices.mpr he⟩

def leastPairs (m : ℕ) : ℕ :=
  ((choices m).image blackCost).min' ((choices_nonempty m).image blackCost)

noncomputable def blackMesh (m : ℕ) : ℝ := (leastPairs m : ℝ)/((2*m:ℕ):ℝ)

theorem bits_sum (s : Finset (Fin n)) : natSum (bits s) n = s.card := by
  rw [natSum_eq,← Fin.sum_univ_eq_sum_range]
  simp only [bits, Fin.isLt, dif_pos, Fin.eta]
  rw [Finset.sum_boole]
  simp

theorem black_checked {s : Finset (Fin (2*m))} (hs : s.card = m) :
    check (bits s) (2*m) 1 (blackCost s) = true := by
  simp only [check,Bool.and_eq_true,allLt_iff,decide_eq_true_eq,bits_sum,hs,mul_one]
  refine ⟨⟨?_,trivial⟩,?_⟩
  · intro i hi
    simp only [bits,dif_pos hi]
    split <;> decide
  · intro k hk
    exact Finset.le_sup (f := fun k => count (bits s) (2*m) k) (Finset.mem_range.mpr hk)

theorem black_upper (hm : 0 < m) : delta (1/2) ≤ blackMesh m := by
  obtain ⟨s,hs,he⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((choices m).image blackCost) ((choices_nonempty m).image blackCost))
  unfold blackMesh leastPairs
  rw [← he]
  exact (delta_le (binary_row (by positivity) (black_checked (mem_choices.mp hs))).1).trans
    (binary_row (by positivity) (black_checked (mem_choices.mp hs))).2.2

noncomputable section
def pixel (i : Fin n) := Ico ((i.val:ℝ)*(1/n)) ((i.val:ℝ)*(1/n)+1/n)
def tiled (s : Finset (Fin n)) := ⋃ i ∈ s, pixel i

theorem tiled_meas (s : Finset (Fin n)) : MeasurableSet (tiled s) :=
  s.finite_toSet.measurableSet_biUnion (f := pixel) (fun _ _ => measurableSet_Ico)

theorem tiled_mono {s r : Finset (Fin n)} (h : s ⊆ r) : tiled s ⊆ tiled r :=
  biUnion_subset_biUnion_left (show (s : Set (Fin n)) ⊆ r from h)

theorem tiled_equiv (s : Finset (Fin n)) :
    paper (bits s) n =ᵐ[volume] tiled s := by
  have he : paper (bits s) n = ⋃ i ∈ s, cell (1/n) i.val := by
    ext x
    simp [paper,block,bits]
  rw [he]
  exact ae_eq_set_biUnion s.finite_toSet.countable (t := fun i => cell (1/n) i.val)
    (t' := pixel) (fun _ _ => Ioo_ae_eq_Ico)

theorem tiled_sub (hn : 0 < n) (s : Finset (Fin n)) : tiled s ⊆ Ico 0 1 := by
  intro x hx
  obtain ⟨i,_,hl,hu⟩ := mem_iUnion₂.mp hx
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n from i.isLt)
  have hh : 0 < 1/(n:ℝ) := by positivity
  have gg : (n:ℝ)*(1/n) = 1 := by field_simp
  exact ⟨le_trans (by positivity) hl, by linarith only [hu,mul_le_mul_of_nonneg_right hi hh.le,gg]⟩

theorem tiled_legal (hm : 0 < m) {s : Finset (Fin (2*m))} (hs : s.card = m) :
    Legal (tiled s) (1/2) :=
  ⟨(tiled_sub (by positivity) s).trans Ico_subset_Icc_self,(tiled_meas s).nullMeasurableSet,
    (measureReal_congr (tiled_equiv s).symm).trans (binary_row (by positivity) (black_checked hs)).1.mass⟩

theorem black_lower (hm : 0 < m) {s : Finset (Fin (2*m))} (hs : s.card = m) :
    blackMesh m ≤ peak (tiled s) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup (Finset.range (2*(2*m)+1))
    (by exact ⟨0,by simp⟩) (fun k => count (bits s) (2*m) k)
  have hb : leastPairs m ≤ blackCost s := Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨s,mem_choices.mpr hs,rfl⟩)
  rw [← peak_ae (tiled_equiv s),
    (binary_peak (by positivity) (black_checked hs) hk.symm).1]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

end
end Folding
