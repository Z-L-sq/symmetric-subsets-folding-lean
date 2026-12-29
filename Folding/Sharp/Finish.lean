import Sharp.Mass
import Folding.Finite

/-! Restore mass on the integral grid. A ceiling step handles a deficit
of half a cell or more. In either case the diagonal error is at most two. -/
noncomputable section
open Folding Set Filter Topology
namespace Sharp
variable {n m r : ℕ}

lemma round_two {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hn : 0 < n) (hl : (n:ℝ)/2-1 ≤ ∑ i, b i) (hu : (∑ i, b i) ≤ (n:ℝ)/2) :
    ∃ v : Fin n → ℕ, (∀ i, v i ≤ 2*n) ∧ (∑ i, v i) = n*n ∧
      ∀ k, diag (fun i => (v i:ℝ)/(2*n:ℝ)) k ≤ diag b k + 2 := by
  rcases le_total ((n:ℝ)/2-1/2) (∑ i, b i) with h|h
  · simpa only [Nat.cast_ofNat] using round_half (m := 2) hb hn (by push_cast; linarith) hu
  have hd : 0 < (2*n:ℝ) := by positivity
  let u := fun i => ⌈b i * (2*n:ℝ)⌉₊
  have h0 (i) : u i ≤ 2*n := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_of_le_one_left hd.le (hb i).2
  have hs : (∑ i, u i) ≤ n*n := by
    have ceil (i) : (u i:ℝ) ≤ b i*(2*n:ℝ)+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (hb i).1 hd.le)).le
    have g := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ceil i)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at g
    have h' : ((∑ i, u i):ℝ) ≤ (n:ℝ)*n := by
      linarith only [g,mul_le_mul_of_nonneg_right h hd.le]
    rw [← Nat.cast_sum] at h'
    exact_mod_cast h'
  obtain ⟨v,hv,he⟩ := fill_units u h0 (n*n - ∑ i, u i) (by
    rw [Nat.add_sub_of_le hs]
    exact Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_sub_of_le hs] at he
  let w := fun i => (v i:ℝ)/(2*n:ℝ)
  have hw (i) : w i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold w; positivity, (div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (hv i).2
  have ht : (∑ i, w i) = (n:ℝ)/2 := by
    unfold w
    rw [← Finset.sum_div,← Nat.cast_sum,he,Nat.cast_mul]
    field_simp
  have hc (i) : b i ≤ w i := by
    apply (le_div_iff₀ hd).mpr
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hv i).1)
  refine ⟨v,fun i => (hv i).2,he,fun k => ?_⟩
  apply (diag_increase hw hb hc (fun _ => le_rfl) k).trans
  linarith only [ht,hl]

lemma best_row (hm : 0 < m) :
    ∃ a : Fin m → ℝ, (∀ i, a i ∈ Icc (0:ℝ) 1) ∧
      (∑ i, a i) = (m:ℝ)/2 ∧ ∀ k, diag a k ≤ m*mesh m := by
  obtain ⟨u,hc⟩ := best_checked m
  obtain ⟨ha,he,_⟩ := checked hm (by positivity) hc
  refine ⟨levels m (2*m) u,ha,?_,fun k => ?_⟩
  · field_simp at he
    linarith
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,allLt_iff] at hc
  have h : count u m k ≤ bestCount m := by
    by_cases e : k < 2*m+1
    · exact hc.2 k e
    · rw [count_far _ (by omega : 2*m ≤ k)]
      omega
  rw [levels_diag,mesh,denom,Nat.cast_mul m _,Nat.cast_pow, mul_comm (m:ℝ) (((2*m:ℕ):ℝ)^2),← div_div,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Any finer grid whose cardinality is a multiple of n can be compressed. -/
theorem compare_grids (hn : 4 ≤ n) (hr : 2 ≤ r) (hm : m = n*r) :
    mesh n ≤ mesh m + 2/(n:ℝ) := by
  have hp : 0 < n := by omega
  have h : n ≤ m := by have g := Nat.mul_le_mul_left n hr; omega
  obtain ⟨a,ha,he,hb⟩ := best_row (hp.trans_le h)
  obtain ⟨s,hs,hl⟩ := select_offset ha he hn hr hm
  have hw (i) : sample n a s i ∈ Icc (0:ℝ) 1 :=
    blend_mem ha hp (by omega) (by simp [norm_pow,hs])
  obtain ⟨v,hv,ht,hk⟩ := round_two hw hp hl (sample_upper ha he hp (by omega) hs)
  have hg := mesh_le hp hv ht (B := n * mesh m+2) fun k => (hk k).trans
    (add_le_add (sample_diag ha hp h hb hs k) le_rfl)
  rwa [add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at hg

/-- A uniform, explicit 2/n error bound for the integer approximation. -/
theorem certified (hn : 0 < n) :
    delta (1/2) ≤ mesh n ∧ mesh n ≤ delta (1/2) + 2/(n:ℝ) := by
  refine ⟨mesh_upper hn,?_⟩
  rcases lt_or_ge n 4 with hs|hs
  · have h := mesh_lower hn (show 0 < 1 by decide)
    norm_num at h
    have hu : delta (1/2) ≤ 1/(n:ℝ) := by
      apply le_trans small_upper
      rw [le_div_iff₀ (by positivity)]
      have le : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      linarith
    rw [div_eq_mul_inv _ (n:ℝ)] at hu ⊢
    linarith
  by_contra! h
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  let b := n*(j+1)
  have hb : 0 < b := by unfold b; positivity
  have hh : 1/(b:ℝ) ≤ 1/(j+1:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show j+1 ≤ b from Nat.le_mul_of_pos_left (j+1) hn)
  have he : 2*b^2 = n*(2*n*(j+1)^2) := by unfold b; ring
  have h2 : 2 ≤ 2*n*(j+1)^2 := by
    have t : 0 < n*(j+1)^2 := by positivity
    rw [mul_assoc]
    omega
  linarith only [hj,hh,compare_grids hs h2 he,(effective_half hb).2]

theorem grid_limit : Tendsto mesh atTop (𝓝 (delta (1/2))) := by
  have h : Tendsto (fun n : ℕ => delta (1/2) + 2/(n:ℝ)) atTop (𝓝 (delta (1/2))) := by
    simpa using tendsto_const_nhds (x := delta (1/2)) |>.add
      (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hn => (certified hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn => (certified hn).2)

end Sharp
