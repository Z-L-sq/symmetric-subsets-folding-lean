import Folding.Rounding
import Folding.Upper

/-! A fully finite upper and lower approximation scheme.
The numerator and denominator use only natural numbers. -/
open Set Filter Topology
namespace Folding

variable {n m : ℕ}

abbrev Row (n : ℕ) := Fin n → Fin (2*n+1)

def entries (v : Row n) (j : ℕ) : ℕ :=
  if h : j < n then (v ⟨j,h⟩).val else 0

def rows (n : ℕ) : Finset (Row n) :=
  Finset.univ.filter fun v => ∑ i, (v i).val = n*n

def cost (v : Row n) :=
  (Finset.range (2*n+1)).sup fun k => count (entries v) n k

theorem rows_nonempty (n : ℕ) : (rows n).Nonempty := by
  refine ⟨fun _ => ⟨n,by omega⟩,?_⟩
  simp [rows]

def bestCount (n : ℕ) : ℕ :=
  ((rows n).image cost).min' ((rows_nonempty n).image cost)

def denom (n : ℕ) : ℕ := n*(2*n)^2

noncomputable def mesh (n : ℕ) : ℝ := (bestCount n : ℝ)/denom n

theorem mem_rows {v : Row n} : v ∈ rows n ↔ ∑ i, (v i).val = n*n := by
  simp [rows]

theorem best_checked (n : ℕ) : ∃ u : ℕ → ℕ, check u n (2*n) (bestCount n) = true := by
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((rows n).image cost) ((rows_nonempty n).image cost))
  refine ⟨entries v,?_⟩
  unfold check
  simp only [Bool.and_eq_true,allLt_iff,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simp only [entries,dif_pos hi]
    exact Nat.le_of_lt_succ (v ⟨i,hi⟩).isLt
  · rw [natSum_eq,← Fin.sum_univ_eq_sum_range]
    simp only [entries, Fin.isLt, dif_pos,Fin.eta,mem_rows.mp hv]
    ring
  · intro k hk
    rw [bestCount,← he]
    exact Finset.le_sup (f := fun j => count (entries v) n j) (Finset.mem_range.mpr hk)

theorem mesh_upper (hn : 0 < n) : delta (1/2) ≤ mesh n := by
  obtain ⟨u,hu⟩ := best_checked n
  unfold mesh denom
  rw [Nat.cast_mul,Nat.cast_pow]
  exact certificate_upper hn (by positivity) hu

theorem mesh_le (hn : 0 < n) {v : Fin n → ℕ}
    (hv : ∀ i, v i ≤ 2*n) (he : ∑ i, v i = n*n)
    {B : ℝ} (hb : ∀ k, diag (fun i => (v i:ℝ)/(2*n:ℝ)) k ≤ B) :
    mesh n ≤ B/n := by
  let z : Row n := fun i => ⟨v i,Nat.lt_succ_of_le (hv i)⟩
  have hz : z ∈ rows n := mem_rows.mpr he
  have hbest : bestCount n ≤ cost z :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
  have hlev : levels n (2*n) (entries z) = fun i => (v i:ℝ)/(2*n:ℝ) := by
    funext i
    simp [levels,entries,z,i.isLt]
  have hd : 0 < ((2*n:ℕ):ℝ)^2 := by positivity
  have hc (k) : (count (entries z) n k:ℝ) ≤ B * ((2*n:ℕ):ℝ)^2 := by
    have g := hb k
    rw [← hlev,levels_diag] at g
    exact (div_le_iff₀ hd).mp g
  have hx : (cost z:ℝ) ≤ B * ((2*n:ℕ):ℝ)^2 := by
    have hs : (Finset.range (2*n+1)).Nonempty := ⟨0,by simp⟩
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup (Finset.range (2*n+1)) hs
      (fun j => count (entries z) n j)
    unfold cost
    rw [hk]
    exact hc k
  unfold mesh denom
  rw [Nat.cast_mul,Nat.cast_pow, mul_comm (n:ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr
    (le_trans (by exact_mod_cast hbest) hx)) (by positivity)

theorem mesh_lower (hn : 0 < n) (hm : 0 < m) :
    (mesh n - (m:ℝ)/n)/(1+1/(m:ℝ)) ≤ delta (1/2) := by
  apply le_delta (by norm_num) (by norm_num)
  intro S hs
  obtain ⟨v,hv,he,hk⟩ := approximate_half hs hn hm
  have h := mesh_le hn hv he hk
  rw [div_le_iff₀ (by positivity : 0 < 1+1/(m:ℝ))]
  have hid : ((1+1/(m:ℝ))*n*peak S + m)/n = peak S*(1+1/(m:ℝ)) + (m:ℝ)/n := by
    field_simp
  linarith only [h,hid]

/-- Error at most 1/m after a prescribed finite integer computation. -/
theorem effective_half (hm : 0 < m) :
    delta (1/2) ≤ mesh (2*m^2) ∧ mesh (2*m^2) ≤ delta (1/2) + 1/(m:ℝ) := by
  have hn : 0 < 2*m^2 := by positivity
  refine ⟨mesh_upper hn,?_⟩
  have h := mesh_lower hn hm
  rw [div_le_iff₀ (by positivity : 0 < 1+1/(m:ℝ))] at h
  have he : (m:ℝ)/((2*m^2:ℕ):ℝ) = (1/2)*(1/(m:ℝ)) := by
    push_cast
    field_simp
  rw [he] at h
  have hp := mul_le_mul_of_nonneg_right (show delta (1/2) ≤ 1/2 by
    linarith only [small_upper]) (show (0:ℝ) ≤ 1/(m:ℝ) by positivity)
  linarith

theorem half_limit :
    Tendsto (fun m : ℕ => mesh (2*m^2)) atTop (𝓝 (delta (1/2))) := by
  have h : Tendsto (fun m : ℕ => delta (1/2) + 1/(m:ℝ)) atTop (𝓝 (delta (1/2))) := by
    simpa using tendsto_const_nhds (x := delta (1/2)) |>.add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact (eventually_gt_atTop 0).mono fun _ hm => (effective_half hm).1
  · exact (eventually_gt_atTop 0).mono fun _ hm => (effective_half hm).2

end Folding
