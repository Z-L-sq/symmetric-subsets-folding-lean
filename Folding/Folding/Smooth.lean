import Folding.Slices

/-! Finite moving averages. The proof works at every fold simultaneously,
without any regularity condition on the original set beyond measurability. -/
open Set
noncomputable section
namespace Folding

theorem sum_push {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (e : α → β)
    (hin : ∀ z ∈ s, e z ∈ t) (hi : Set.InjOn e ↑s)
    (h : ∀ z ∈ s, f z ≤ g (e z)) (hg : ∀ z ∈ t, 0 ≤ g z) :
    ∑ z ∈ s, f z ≤ ∑ z ∈ t, g z := by
  calc
    _ ≤ ∑ z ∈ s, g (e z) := Finset.sum_le_sum h
    _ = ∑ z ∈ s.image e, g z := (Finset.sum_image hi).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z hz _ => hg z hz)
      intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact hin u hu

variable {n m : ℕ} {a : Fin n → ℝ}

def pad (a : Fin n → ℝ) (j : ℕ) := if h : j < n then a ⟨j,h⟩ else 0

theorem pad_mem (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (j : ℕ) :
    pad a j ∈ Icc (0:ℝ) 1 := by
  unfold pad
  split
  · apply ha
  · exact ⟨le_rfl, zero_le_one⟩

def avg (a : Fin n → ℝ) (m : ℕ) (i : Fin n) :=
  (∑ s : Fin m, pad a (i.val + s.val)) / (m:ℝ)

theorem avg_mem (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hm : 0 < m) (i : Fin n) :
    avg a m i ∈ Icc (0:ℝ) 1 := by
  unfold avg
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (pad_mem ha _).1) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)), one_mul]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    (pad_mem ha (i.val+(s : Fin m).val)).2))

theorem shift_loss (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (s : ℕ) :
    (∑ i, a i) - (s:ℝ) ≤ (∑ i : Fin n, pad a (i.val+s)) ∧
    (∑ i : Fin n, pad a (i.val+s)) ≤ ∑ i, a i := by
  have h0 : ∑ i ∈ Finset.range n, pad a i = ∑ i, a i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [pad,i.isLt]
  have h1 : ∑ i ∈ Finset.range s, pad a (n+i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [pad]
  have h2 : ∑ i ∈ Finset.range n, pad a (s+i) = ∑ i : Fin n, pad a (i.val+s) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => pad a (s+i))]
    simp only [Nat.add_comm s]
  have hh := Finset.sum_range_add (pad a) s n
  rw [Nat.add_comm s n, Finset.sum_range_add,h0,h1,h2] at hh
  have hl : 0 ≤ ∑ i ∈ Finset.range s, pad a i :=
    Finset.sum_nonneg fun _ _ => (pad_mem ha _).1
  have hu : ∑ i ∈ Finset.range s, pad a i ≤ (s:ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.range s) fun i _ => (pad_mem ha i).2)
  constructor <;> linarith

theorem avg_mass (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hm : 0 < m) :
    (∑ i, a i) - ((m:ℝ)-1)/2 ≤ (∑ i, avg a m i) ∧
    (∑ i, avg a m i) ≤ ∑ i, a i := by
  have h' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (∑ s : Fin m, (s.val:ℝ))*2 = (m:ℝ)*(m-1:ℝ) := by
    have hc := congrArg (fun i : ℕ => (i:ℝ)) (Finset.sum_range_id_mul_two m)
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ))]
    simpa [Nat.cast_sub (show 1 ≤ m from hm)] using hc
  unfold avg
  rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ h', div_le_iff₀ h']
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => (shift_loss ha (s:Fin m).val).1
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith
  · have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => (shift_loss ha (s:Fin m).val).2
    simpa [mul_comm] using h

def line (n k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun z => z.1.val+z.2.val+1 = k

theorem diag_line (a : Fin n → ℝ) (k : ℕ) :
    diag a k = ∑ z ∈ line n k, a z.1 * a z.2 := by
  rw [line, Finset.sum_filter, Fintype.sum_prod_type]
  rfl

/-- For a fixed first shift s, the second shift and both old indices
can be recovered from the two shifted indices and their original sum. -/
theorem slice_shift (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (k s m : ℕ) :
    (∑ z ∈ line n k, ∑ t : Fin m, pad a (z.1.val+s) * pad a (z.2.val+t.val)) ≤
      ∑ z ∈ window n (k+s) m, a z.1 * a z.2 := by
  let P := (line n k) ×ˢ (Finset.univ : Finset (Fin m))
  let good := fun z : (Fin n × Fin n) × Fin m =>
    z.1.1.val+s < n ∧ z.1.2.val+z.2.val < n
  let Q := P.filter good
  let f := fun z : (Fin n × Fin n) × Fin m =>
    pad a (z.1.1.val+s) * pad a (z.1.2.val+z.2.val)
  let e := fun z : (Fin n × Fin n) × Fin m =>
    if h : good z then (⟨z.1.1.val+s,h.1⟩,⟨z.1.2.val+z.2.val,h.2⟩) else z.1
  have hd (z) (hz : z ∈ Q) :
      z.1.1.val+z.1.2.val+1 = k ∧ good z := by
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2,hg⟩
  calc
    _ = ∑ z ∈ P, f z := (Finset.sum_product _ _ _).symm
    _ = ∑ z ∈ Q, f z := by
      symm
      refine Finset.sum_subset (Finset.filter_subset good P) ?_
      intro z hz hn
      have hg : ¬good z := fun g => hn (Finset.mem_filter.mpr ⟨hz,g⟩)
      unfold f pad
      unfold good at hg
      split <;> split <;> try simp only [zero_mul, mul_zero]
      exact False.elim (hg ⟨by assumption, by assumption⟩)
    _ ≤ _ := by
      apply sum_push _ _ _ _ e
      · intro z hz
        obtain ⟨h,hg⟩ := hd z hz
        simp only [e, dif_pos hg, window, Finset.mem_filter,Finset.mem_univ,true_and]
        omega
      · intro z hz w hw he
        obtain ⟨h,hg⟩ := hd z hz
        obtain ⟨h',hg'⟩ := hd w hw
        simp only [e,dif_pos hg,dif_pos hg',Prod.mk.injEq,Fin.mk.injEq] at he
        ext <;> omega
      · intro z hz
        have hg := (hd z hz).2
        simp only [e,dif_pos hg,f,pad,dif_pos hg.1,dif_pos hg.2,le_refl]
      · exact fun _ _ => mul_nonneg (ha _).1 (ha _).1

theorem avg_diag (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hm : 0 < m)
    {M : ℝ} (hb : ∀ u : ℕ, (∑ z ∈ window n u m, a z.1 * a z.2) ≤ ((m:ℝ)+1)*n*M)
    (k : ℕ) : diag (avg a m) k ≤ (1+1/(m:ℝ))*n*M := by
  let f := fun (z : Fin n × Fin n) (s t : Fin m) =>
    pad a (z.1.val+s.val) * pad a (z.2.val+t.val)
  rw [diag_line]
  calc
    _ = (∑ z ∈ line n k, ∑ s, ∑ t, f z s t) / (m:ℝ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      simp only [avg,f,div_mul_div_comm,pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (m:ℝ) * (((m:ℝ)+1)*n*M) / (m:ℝ)^2 := by
      rw [Finset.sum_comm]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h : ∀ s : Fin m, (∑ z ∈ line n k, ∑ t, f z s t) ≤ ((m:ℝ)+1)*n*M :=
        fun s => (slice_shift ha k s.val m).trans (hb _)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun s _ => h s)
    _ = _ := by field_simp

end Folding
