import Folding.Stripes

/-! Disparate periods prevent excessive overlap of two stripe patterns. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Folding

theorem cross_stripes {h p w : ℝ} {n m : ℕ} (a b t : ℝ)
    (hh : 0 ≤ h) (hp : p ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    cross (stripes a h p n) (stripes b h w m) t ≤
    (p*w)*cross (Ioo a (a+h)) (Ioo b (b+h)) t + 2*(h/m) + (m:ℝ)*(2*(h/n)) := by
  have hq : 0 ≤ h/(m:ℝ) := by positivity
  let T (i : Fin m) := bar b (h/m) w i.val
  have hd : Pairwise fun i j => Disjoint (T i) (T j) := bars_apart b hq hw.2 m
  have hm : ∀ i, MeasurableSet (T i) := fun _ => measurableSet_Ioo
  have hf : ∀ i, volume (T i) < ∞ := fun _ => measure_Ioo_lt_top
  have aux : cross (stripes a h p n) (stripes b h w m) t ≤
      p * cross (Ioo a (a+h)) (stripes b h w m) t + (m:ℝ)*(2*(h/n)) := by
    change cross _ (⋃ i, T i) _ ≤ p * cross _ (⋃ i, T i) _ + _
    rw [← sum_cross_right hd hm hf (stripes_meas _ _ _ _),
        ← sum_cross_right hd hm hf measurableSet_Ioo]
    refine (Finset.sum_le_sum (s := Finset.univ)
      (f := fun i => cross (stripes a h p n) (T i) t)
      (g := fun i => p * cross (Ioo a (a+h)) (T i) t + 2*(h/n))
      (fun i _ => cross_stripe_open _ _ hh hp.1 hp.2 _ _ _)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
  refine aux.trans (add_le_add_left ?_ _)
  rw [cross_symm measurableSet_Ioo (stripes_meas _ _ _ _),
      cross_symm (show MeasurableSet (Ioo a (a+h)) from measurableSet_Ioo) measurableSet_Ioo]
  have cmp := mul_le_mul_of_nonneg_left (cross_stripe_open b m hh hw.1 hw.2 a (a+h) t) hp.1
  linarith only [cmp,mul_le_mul_of_nonneg_right hp.2 hq]

theorem cross_two_scales {h p w : ℝ} {n m K : ℕ} (a b t : ℝ)
    (hh : 0 ≤ h) (hp : p ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (hK : 0 < K) (h₁ : K ≤ m) (h₂ : K*m ≤ n) :
    cross (stripes a h p n) (stripes b h w m) t ≤
      (p*w)*cross (Ioo a (a+h)) (Ioo b (b+h)) t + 4*h/K := by
  have hk : (0:ℝ)<K := by positivity
  have hm : (K:ℝ) ≤ m := by exact_mod_cast h₁
  have hn : (K:ℝ) * (m:ℝ) ≤ n := by exact_mod_cast h₂
  have e : (0:ℝ)<n := lt_of_lt_of_le (mul_pos hk (hk.trans_le hm)) hn
  have small : (m:ℝ) * (h/n) ≤ h/K := by
    rw [← mul_div_assoc,div_le_div_iff₀ e hk]
    nlinarith only [mul_le_mul_of_nonneg_left hn hh]
  have unit : h/(m:ℝ) ≤ h/K := div_le_div_of_nonneg_left hh hk hm
  refine (cross_stripes a b t hh hp hw).trans ?_
  rw [show 4*h/(K:ℝ) = 4*(h/K) by ring]
  linarith only [small,unit]

theorem scales {ι : Type} [Fintype ι] {K : ℕ} (hk : 0 < K) :
    ∃ N : ι → ℕ, (∀ i, K ≤ N i) ∧ (∀ i j, i ≠ j → K*N i ≤ N j ∨ K*N j ≤ N i) := by
  let f := Fintype.equivFin ι
  refine ⟨fun i => K ^ ((f i).val+1),fun i => ?_,?_⟩
  · exact le_self_pow₀ hk (by omega)
  · have step {i j : ι} (h : (f i).val < (f j).val) :
        K * K ^ ((f i).val+1) ≤ K ^ ((f j).val+1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hk (by omega)
    intro i j hij
    have h : (f i).val ≠ (f j).val := fun p => hij (f.injective (Fin.ext p))
    exact (lt_or_gt_of_ne h).imp step step

theorem scaled_cross {h p w : ℝ} {n m K : ℕ} (a b t : ℝ)
    (hh : 0 ≤ h) (hp : p ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (hK : 0 < K) (hn : K ≤ n) (hm : K ≤ m)
    (hsep : K*n ≤ m ∨ K*m ≤ n) :
    cross (stripes a h p n) (stripes b h w m) t ≤
      (p*w)*cross (Ioo a (a+h)) (Ioo b (b+h)) t + 4*h/K := by
  rcases hsep with hsep|hsep
  · rw [cross_symm (stripes_meas _ _ _ _) (stripes_meas _ _ _ _),
        cross_symm measurableSet_Ioo measurableSet_Ioo,mul_comm p w]
    exact cross_two_scales b a t hh hw hp hK hn hsep
  · exact cross_two_scales a b t hh hp hw hK hm hsep

end Folding
