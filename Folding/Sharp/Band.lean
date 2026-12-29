import Sharp.Roots

/-! Finite linear combinations of z^i conj(z)^j. Quadrature is just
orthogonality of the equally spaced points, with a free starting point. -/
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Sharp

inductive Band (d : ℕ) : (ℂ → ℂ) → Prop
  | atom {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (c : ℂ) :
      Band d (fun z => c * z^i * (conj z)^j)
  | add {f g : ℂ → ℂ} (hf : Band d f) (hg : Band d g) :
      Band d (fun z => f z + g z)

variable {d e N M : ℕ} {f g : ℂ → ℂ}

lemma Band.const (d : ℕ) (c : ℂ) : Band d (fun _ => c) := by
  simpa using Band.atom (Nat.zero_le d) (Nat.zero_le d) c

lemma Band.sum {α : Type*} (s : Finset α) (F : α → ℂ → ℂ)
    (h : ∀ a ∈ s, Band d (F a)) : Band d (fun z => ∑ a ∈ s, F a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Band.const d 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Band.mul_const (h : Band d f) (c : ℂ) : Band d (fun z => c * f z) := by
  induction h with
  | atom hi hj b =>
    simpa only [mul_assoc] using Band.atom hi hj (c*b)
  | add hf hg h₁ h₂ =>
    simp only [mul_add]
    exact h₁.add h₂

lemma Band.rotate (h : Band d f) (a : ℂ) : Band d (fun z => f (a*z)) := by
  induction h with
  | @atom i j hi hj b =>
    convert Band.atom hi hj (b*a^i*(conj a)^j) using 1
    funext z
    simp only [map_mul,mul_pow]
    ring
  | add _ _ h₁ h₂ => exact h₁.add h₂

lemma Band.flip (h : Band d f) : Band d (fun z => f (conj z)) := by
  induction h with
  | atom hi hj b =>
    convert Band.atom hj hi b using 1
    funext z
    simp only [starRingEnd_self_apply]
    ring
  | add _ _ h₁ h₂ => exact h₁.add h₂

lemma Band.mul_atom (h : Band d f) {i j : ℕ} (hi : i ≤ e) (hj : j ≤ e) (c : ℂ) :
    Band (d+e) (fun z => f z * (c*z^i*(conj z)^j)) := by
  induction h with
  | atom hk hl b =>
    convert Band.atom (Nat.add_le_add hk hi) (Nat.add_le_add hl hj) (b*c) using 1
    funext z
    simp only [pow_add]
    ring
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂

lemma Band.mul (h : Band d f) (k : Band e g) : Band (d+e) (fun z => f z * g z) := by
  induction k with
  | atom hi hj c => exact h.mul_atom hi hj c
  | add _ _ h₁ h₂ =>
    simp only [mul_add]
    exact h₁.add h₂

lemma mono_sum {i j : ℕ} (hi : i < N) (hj : j < N) (c : ℂ) {s : ℂ} (hs : ‖s‖ = 1) :
    (∑ k ∈ range N, c * (s*root N^k)^i * (conj (s*root N^k))^j) =
      if i = j then c*N else 0 := by
  calc
    _ = c*s^i*(conj s)^j * ∑ k ∈ range N, (root N^k)^i * (conj (root N^k))^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_mul,mul_pow,mul_pow]
      ring
    _ = _ := by
      rw [ortho hi hj]
      by_cases he : i = j
      · subst j
        rw [if_pos rfl,if_pos rfl,mul_assoc c,← mul_pow,unit_conj hs,one_pow,mul_one]
      · simp only [if_neg he,mul_zero]

lemma Band.quad (h : Band d f) (hN : d < N) (hM : d < M) {s : ℂ} (hs : ‖s‖ = 1) :
    (M:ℂ) * ∑ k ∈ range N, f (s * root N^k) =
      (N:ℂ) * ∑ k ∈ range M, f (root M^k) := by
  induction h with
  | @atom i j hi hj c =>
    have h₁ := mono_sum (hi.trans_lt hN) (hj.trans_lt hN) c hs
    have h₂ := mono_sum (hi.trans_lt hM) (hj.trans_lt hM) c (s := 1) (by simp)
    simp only [one_mul] at h₂
    rw [h₁,h₂]
    split <;> ring
  | add _ _ h₁ h₂ =>
    rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add,h₁,h₂]

lemma real_quad {u : ℂ → ℝ} (h : Band d (fun z => (u z:ℂ)))
    (hN : d < N) (hM : d < M) {s : ℂ} (hs : ‖s‖ = 1) :
    (M:ℝ) * ∑ k ∈ range N, u (s * root N^k) =
      (N:ℝ) * ∑ k ∈ range M, u (root M^k) := by
  apply Complex.ofReal_injective
  push_cast
  exact h.quad hN hM hs

lemma pair_quad {u v : ℂ → ℝ} (h : Band d (fun z => (u z:ℂ)))
    (k : Band e (fun z => (v z:ℂ))) (hN : d+e < N) (hM : d+e < M)
    {s : ℂ} (hs : ‖s‖ = 1) (t : ℂ) :
    (M:ℝ) * ∑ i ∈ range N, u (s * root N^i) * v (t * conj (root N^i)) =
      (N:ℝ) * ∑ j ∈ range M, u (root M^j) * v (t*s * conj (root M^j)) := by
  have h' : Band (d+e) (fun z => ((u z * v (t*s*conj z):ℝ):ℂ)) := by
    simp only [ofReal_mul]
    exact h.mul (k.rotate (t*s)).flip
  have H := real_quad (u := fun z => u z * v (t*s*conj z)) h' hN hM hs
  have he (z : ℂ) : t*s*conj (s*z) = t*conj z := by
    rw [map_mul,← mul_assoc _ (conj s),mul_assoc t s,unit_conj hs,mul_one]
  simp only [he] at H
  exact H

end Sharp
