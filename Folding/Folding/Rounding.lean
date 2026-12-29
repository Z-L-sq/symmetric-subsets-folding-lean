import Folding.Smooth
import Folding.Certificates

/-! Integer rounding with an exact mass constraint. Each coordinate
is used at most once in each position on one diagonal. -/
open Set
noncomputable section
namespace Folding

variable {n m d : ℕ}

theorem diag_increase {w b c : Fin n → ℝ}
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, c i ≤ w i) (hl : ∀ i, c i ≤ b i) (k : ℕ) :
    diag w k ≤ diag b k + 2*((∑ i, w i)-(∑ i, c i)) := by
  let e := fun i => w i - c i
  have he (i) : 0 ≤ e i := sub_nonneg.mpr (hc i)
  have hr (z) (hz : z ∈ line n k) : z.1.val+z.2.val+1 = k :=
    (Finset.mem_filter.mp hz).2
  have h1 : (∑ z ∈ line n k, e z.1) ≤ ∑ i, e i := by
    apply sum_push _ _ _ _ Prod.fst (fun _ _ => Finset.mem_univ _)
    · intro z hz y hy h
      have u := hr z hz
      have v := hr y hy
      exact Prod.ext h (Fin.ext (by omega))
    · exact fun _ _ => le_rfl
    · exact fun _ _ => he _
  have h2 : (∑ z ∈ line n k, e z.2) ≤ ∑ i, e i := by
    apply sum_push _ _ _ _ Prod.snd (fun _ _ => Finset.mem_univ _)
    · intro z hz y hy h
      have u := hr z hz
      have v := hr y hy
      exact Prod.ext (Fin.ext (by omega)) h
    · exact fun _ _ => le_rfl
    · exact fun _ _ => he _
  rw [diag_line,diag_line]
  calc
    _ ≤ ∑ z ∈ line n k, (b z.1*b z.2 + e z.1 + e z.2) := by
      refine Finset.sum_le_sum ?_
      intro z _
      have hx := mul_le_mul_of_nonneg_right
        (show w z.1 - b z.1 ≤ e z.1 by unfold e; linarith [hl z.1]) (hw z.2).1
      have hy := mul_le_mul_of_nonneg_left
        (show w z.2 - b z.2 ≤ e z.2 by unfold e; linarith [hl z.2]) (hb z.1).1
      nlinarith only [hx,hy,mul_le_of_le_one_right (he z.1) (hw z.2).2,
        mul_le_of_le_one_left (he z.2) (hb z.1).2]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      change _ ≤ _ + 2*(∑ i, e i)
      linarith

/-- Put a prescribed number of extra units into bins of capacity d. -/
theorem fill_units (u : Fin n → ℕ) (hu : ∀ i, u i ≤ d) (r : ℕ)
    (h : (∑ i, u i)+r ≤ n*d) :
    ∃ v : Fin n → ℕ, (∀ i, u i ≤ v i ∧ v i ≤ d) ∧
      ∑ i, v i = (∑ i, u i)+r := by
  induction r with
  | zero => exact ⟨u,fun i => ⟨le_rfl,hu i⟩,rfl⟩
  | succ r ih =>
    obtain ⟨v,hv,he⟩ := ih (by omega)
    have ht : ∃ j, v j < d := by
      by_contra! hf
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
      omega
    obtain ⟨j,hj⟩ := ht
    refine ⟨fun i => v i + if i = j then 1 else 0, ?_,?_⟩
    · intro i
      have hi := hv i
      dsimp only
      split <;> subst_vars <;> omega
    · rw [Finset.sum_add_distrib,he]
      simp [Nat.add_assoc]

/-- For a nearly half-full vector, restore the average exactly to 1/2.
The mesh of the allowed heights is 1/(2n). -/
theorem round_half {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hn : 0 < n) (hl : (n:ℝ)/2 - ((m:ℝ)-1)/2 ≤ ∑ i, b i)
    (hu : (∑ i, b i) ≤ (n:ℝ)/2) :
    ∃ v : Fin n → ℕ, (∀ i, v i ≤ 2*n) ∧ (∑ i, v i) = n*n ∧
      ∀ k, diag (fun i => (v i:ℝ)/(2*n:ℝ)) k ≤ diag b k + m := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 < (2*n:ℝ) := by positivity
  let u := fun i => ⌊b i * (2*n:ℝ)⌋₊
  let c := fun i => (u i:ℝ)/(2*n:ℝ)
  have hf (i) : (u i:ℝ) ≤ b i*(2*n:ℝ) := Nat.floor_le (mul_nonneg (hb i).1 hd.le)
  have hc (i) : c i ≤ b i := (div_le_iff₀ hd).mpr (hf i)
  have h0 (i) : u i ≤ 2*n := by
    have hh := (hf i).trans (mul_le_of_le_one_left hd.le (hb i).2)
    exact_mod_cast hh
  have hs : (∑ i, u i) ≤ n*n := by
    have hh := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i)
    rw [← Finset.sum_mul] at hh
    have h : ((∑ i, u i):ℝ) ≤ (n:ℝ)*n := by
      linarith [mul_le_mul_of_nonneg_right hu hd.le]
    rw [← Nat.cast_sum] at h
    exact_mod_cast h
  obtain ⟨v,hv,he⟩ := fill_units u h0 (n*n - ∑ i, u i) (by
    rw [Nat.add_sub_of_le hs]
    exact Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_sub_of_le hs] at he
  let w := fun i => (v i:ℝ)/(2*n:ℝ)
  have hw (i) : w i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold w; positivity, (div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (hv i).2
  have he' : (∑ i, w i) = (n:ℝ)/2 := by
    unfold w
    rw [← Finset.sum_div,← Nat.cast_sum,he,Nat.cast_mul]
    field_simp
  have hl' : (∑ i, b i) ≤ (∑ i, c i)+1/2 := by
    have e (i) : b i ≤ c i + 1/(2*n:ℝ) := by
      unfold c
      rw [← add_div,le_div_iff₀ hd]
      exact (Nat.lt_floor_add_one _).le
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => e i
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,show (n:ℝ)*(1/(2*n)) = 1/2 by field_simp] at hh
    exact hh
  refine ⟨v,fun i => (hv i).2,he,fun k => ?_⟩
  apply (diag_increase hw hb (c := c) _ hc k).trans
  · linarith only [he',hl',hl]
  · intro i
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hv i).1) hd.le

theorem approximate_half {S : Set ℝ} (hs : Legal S (1/2))
    (hn : 0 < n) (hm : 0 < m) :
    ∃ v : Fin n → ℕ, (∀ i, v i ≤ 2*n) ∧ (∑ i, v i) = n*n ∧
      ∀ k, diag (fun i => (v i:ℝ)/(2*n:ℝ)) k ≤ (1+1/(m:ℝ))*n*peak S + m := by
  obtain ⟨a,ha,he,hw⟩ := raw_exists hs hn
  obtain ⟨hl,hu⟩ := avg_mass ha hm
  rw [he,← div_eq_mul_one_div] at hl hu
  obtain ⟨v,hv,ht,hk⟩ := round_half (avg_mem ha hm) hn hl hu
  exact ⟨v,hv,ht,fun k => (hk k).trans
    (add_le_add (avg_diag ha hm (fun u => hw u m) k) le_rfl)⟩

end Folding
