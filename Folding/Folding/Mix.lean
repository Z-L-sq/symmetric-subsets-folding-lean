import Folding.Rounding
import Folding.Area

/-! Interpolation with an empty or a full strip. -/
open Set
noncomputable section
namespace Folding

variable {S : Set ℝ} {p q y : ℝ} {m n : ℕ}

def mix (b : Fin n → ℝ) (q : ℝ) (i : Fin n) := (1-q)*b i + q

theorem mix_mem {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (i : Fin n) : mix b q i ∈ Icc (0:ℝ) 1 := by
  have hu : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  exact ⟨add_nonneg (mul_nonneg hu (hb i).1) hq.1,
    by unfold mix; linarith only [mul_le_of_le_one_right hu (hb i).2]⟩

theorem mix_sum (b : Fin n → ℝ) (q : ℝ) :
    ∑ i, mix b q i = (1-q)*(∑ i, b i)+n*q := by
  simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem adjust {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hp : p ≤ 1) (he : (∑ i, b i) ≤ n*p) :
    ∃ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0:ℝ) 1) ∧ (∑ i, w i) = n*p ∧ ∀ i, b i ≤ w i := by
  let u := ∑ i, b i
  have hu : u ≤ n*p := he
  have hp' : n*p ≤ (n:ℝ) := mul_le_of_le_one_right (by positivity) hp
  rcases hu.eq_or_lt with e|e
  · exact ⟨b,hb,e, fun _ => le_rfl⟩
  have hd : 0 < (n:ℝ)-u := sub_pos.mpr (e.trans_le hp')
  let q := (n*p-u)/((n:ℝ)-u)
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  refine ⟨mix b q,mix_mem hb hq,?_,?_⟩
  · rw [mix_sum]
    have ht : q*((n:ℝ)-u) = n*p-u := div_mul_cancel₀ _ hd.ne'
    change (1-q)*u+n*q = n*p
    linarith
  · intro i
    unfold mix
    linarith only [mul_le_of_le_one_right hq.1 (hb i).2]

theorem real_approx (hs : Legal S p) (hm : 0 < m) :
    ∃ w : Fin (m^2) → ℝ, (∀ i, w i ∈ Icc (0:ℝ) 1) ∧ (∑ i, w i) = (m:ℝ)^2*p ∧
      ∀ k, diag w k ≤ (m:ℝ)^2*(peak S+2/(m:ℝ)) := by
  obtain ⟨a,ha,he,hwin⟩ := raw_exists hs (show 0 < m^2 by positivity)
  obtain ⟨hl,hu⟩ := avg_mass ha hm
  rw [he] at hl hu
  obtain ⟨w,hw,hg,hb⟩ := adjust (avg_mem ha hm) hs.mass_le hu
  rw [Nat.cast_pow] at hg hl
  refine ⟨w,hw,hg,fun k => ?_⟩
  have h := diag_increase hw (avg_mem ha hm) hb (fun _ => le_rfl) k
  rw [hg] at h
  have h' := avg_diag ha hm (fun u => hwin u m) k
  rw [Nat.cast_pow] at h'
  have e1 : (1+1/(m:ℝ))*(m:ℝ)^2*peak S = (m:ℝ)^2*peak S + m*peak S := by
    field_simp
  have e2 : (m:ℝ)^2*(peak S+2/(m:ℝ)) = (m:ℝ)^2*peak S + 2*m := by
    field_simp
  linarith only [h,h',hl,e1,e2,mul_le_of_le_one_right
    (by positivity : (0:ℝ) ≤ m) (hs.peak_le.trans hs.mass_le)]

theorem step_upper {w : Fin n → ℝ} {B : ℝ} (hn : 0 < n)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (he : (∑ i, w i) = n*p)
    (hb : ∀ k, diag w k ≤ n*B) : delta p ≤ B := by
  have hz : (0:ℝ) ≤ n*B := le_trans
    (show 0 ≤ diag w 0 from by
      rw [diag_line]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (hw _).1 (hw _).1) (hb 0)
  have hn' : 0 < (n:ℝ) := by positivity
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right hz hn'
  refine grid_realize (h := 1/n) (by positivity) (by field_simp) hw ?_
      (grid_le (by positivity) hB ?_)
  · rw [he]
    field_simp
  · intro k
    exact (mul_le_mul_of_nonneg_left (hb k) (by positivity : (0:ℝ) ≤ 1/n)).trans
      (by field_simp;exact le_rfl)

theorem mix_diag {w : Fin n → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (k : ℕ) :
    diag (mix w q) k ≤ (1-q)^2*diag w k + (1-q)*q*2*(∑ i, w i) + n*q^2 := by
  have hr (z) (hz : z ∈ line n k) : z.1.val+z.2.val+1 = k :=
    (Finset.mem_filter.mp hz).2
  have h1 (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
      (∑ z ∈ line n k, v z.1) ≤ ∑ i, v i := by
    apply sum_push _ _ _ _ Prod.fst (fun _ _ => Finset.mem_univ _)
    · intro z hz y hy h
      have u := hr z hz
      have u' := hr y hy
      exact Prod.ext h (Fin.ext (by omega))
    · exact fun _ _ => le_rfl
    · exact fun _ _ => hv _
  have h2 : (∑ z ∈ line n k, w z.2) ≤ ∑ i, w i := by
    apply sum_push _ _ _ _ Prod.snd (fun _ _ => Finset.mem_univ _)
    · intro z hz y hy h
      have u := hr z hz
      have u' := hr y hy
      exact Prod.ext (Fin.ext (by omega)) h
    · exact fun _ _ => le_rfl
    · exact fun _ _ => (hw _).1
  have h3 := h1 (fun _ => q^2) fun _ => sq_nonneg _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h3
  rw [diag_line,diag_line]
  calc
    _ = ∑ z ∈ line n k, ((1-q)^2*(w z.1*w z.2) + (1-q)*q*(w z.1+w z.2) + q^2) := by
      exact Finset.sum_congr rfl fun _ _ => by unfold mix;ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul]
      have u : (∑ z ∈ line n k, w z.1) + (∑ z ∈ line n k, w z.2) ≤ 2*(∑ i, w i) :=
        by linarith only [h1 w (fun _ => (hw _).1),h2]
      linarith only [h3,mul_le_mul_of_nonneg_left u (mul_nonneg (sub_nonneg.mpr hq.2) hq.1)]

/-- A grid with essentially the same score exists at exactly the
prescribed density. We only use an infimum, never an optimizer. -/
theorem near_grid (hs : Legal S p) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0:ℝ) 1) ∧
      (∑ i, w i) = n*p ∧ ∀ k, diag w k ≤ n*(peak S+2/(m:ℝ)) := by
  obtain ⟨w,hw,he,hb⟩ := real_approx hs hm
  exact ⟨m^2,by positivity,w,hw,by simpa only [Nat.cast_pow] using he,
    fun k => by simpa only [Nat.cast_pow] using hb k⟩

theorem mix_legal (hs : Legal S p) (hq : q ∈ Icc (0:ℝ) 1) :
    delta ((1-q)*p+q) ≤ (1-q)^2*peak S + 2*q*(1-q)*p + q^2 := by
  apply shrink_error (Z := (1-q)^2*2)
  intro m hm
  obtain ⟨n,hn,w,hw,he,hb⟩ := near_grid hs hm
  apply step_upper hn (mix_mem hw hq)
  · rw [mix_sum,he]
    ring
  · intro k
    have h := mix_diag hw hq k
    rw [he] at h
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [h,mul_le_mul_of_nonneg_left (hb k) (sq_nonneg (1-q))]

theorem dilute_legal (hs : Legal S p) (hq : q ∈ Icc (0:ℝ) 1) :
    delta (q*p) ≤ q^2 * peak S := by
  apply shrink_error (Z := q^2*2)
  intro m hm
  obtain ⟨n,hn,w,hw,he,hb⟩ := near_grid hs hm
  apply step_upper (w := fun i => q*w i) hn
  · intro i
    exact ⟨mul_nonneg hq.1 (hw i).1,(mul_le_of_le_one_right hq.1 (hw i).2).trans hq.2⟩
  · rw [← Finset.mul_sum,he]
    ring
  · intro k
    have h : diag (fun i => q*w i) k = q^2 * diag w k := by
      rw [diag_line,diag_line,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [h,mul_le_mul_of_nonneg_left (hb k) (sq_nonneg q)]

theorem pass_inf {B C D : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hc : 0 ≤ C)
    (h : ∀ A, Legal A p → B ≤ C * peak A + D) : B ≤ C * delta p + D := by
  rcases hc.eq_or_lt with e|e
  · obtain ⟨_,A,ha,_⟩ := vals_nonempty hp hu
    simpa [← e] using h A ha
  · rw [mul_comm,← sub_le_iff_le_add,← div_le_iff₀ e]
    exact le_delta hp hu fun A ha => (div_le_iff₀ e).mpr (by linarith only [h A ha])

theorem interpolate (hp : 0 ≤ p) (hu : p ≤ 1) (hq : q ∈ Icc (0:ℝ) 1) :
    delta ((1-q)*p+q) ≤ (1-q)^2*delta p + 2*q*(1-q)*p + q^2 := by
  rw [add_assoc]
  apply pass_inf hp hu (sq_nonneg _)
  intro A ha
  rw [← add_assoc]
  exact mix_legal ha hq

theorem dilute (hp : 0 ≤ p) (hu : p ≤ 1) (hq : q ∈ Icc (0:ℝ) 1) :
    delta (q*p) ≤ q^2 * delta p := by
  simpa using pass_inf (D := 0) (B := delta (q*p)) hp hu (sq_nonneg q)
    (fun _ h => by simpa using dilute_legal h hq)

theorem monotone_delta (hp : 0 ≤ p) (h : p ≤ y) (hy : y ≤ 1) : delta p ≤ delta y := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  have yh := hp.trans_lt e
  have hq : p/y ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hp yh.le, (div_le_iff₀ yh).mpr (by linarith)⟩
  have h1 := dilute yh.le hy hq
  rw [div_mul_cancel₀ _ yh.ne'] at h1
  exact h1.trans (mul_le_of_le_one_left (delta_nn yh.le hy)
    (by nlinarith [hq.1,hq.2]))

end Folding
