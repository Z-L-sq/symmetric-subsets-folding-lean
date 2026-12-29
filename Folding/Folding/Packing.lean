import Folding.Certificates

/-! Kronecker substitution. Squaring one integer checks every coefficient.
Both the no-carry condition and the correspondence with the ordered pair
counts are proved here. All evaluations are reducible by the kernel. -/
namespace Folding

variable {n d B k : ℕ} {u : ℕ → ℕ}

def pack (B : ℕ) (u : ℕ → ℕ) (n : ℕ) :=
  natSum (fun i => u i * B^i) n

def digit (B z i : ℕ) := z / B^i % B

theorem pack_zero (B n : ℕ) (u : ℕ → ℕ) :
    pack B u (n+1) = B * pack B (fun j => u (j+1)) n + u 0 := by
  unfold pack
  rw [natSum_eq,natSum_eq,Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,mul_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ];ring

theorem pack_digit (hb : 0 < B) (hu : ∀ i < n, u i < B) (hk : k < n) :
    digit B (pack B u n) k = u k := by
  induction k generalizing n u with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,pow_zero,Nat.div_one,pack_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (hu 0 hk)]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hf := hu 0 (by omega)
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,pack_zero,Nat.mul_add_div hb,
        Nat.div_eq_of_lt hf,Nat.add_zero]
      exact ih (u := fun j => u (j+1)) (n := n)
        (fun i hi => hu (i+1) (by omega)) (by omega)

theorem count_bound (hu : ∀ i < n, u i ≤ d) (k : ℕ) : count u n k ≤ n*d^2 := by
  rw [count,natSum_eq]
  conv_rhs => rw [← Finset.card_range n,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  split
  · rename_i g
    rw [pow_two]
    exact Nat.mul_le_mul (hu i (Finset.mem_range.mp hi)) (hu _ g.2)
  · exact Nat.zero_le _

theorem pack_square (B n : ℕ) (u : ℕ → ℕ) :
    (pack B u n)^2 = pack B (fun j => count u n (j+1)) (2*n) := by
  unfold pack
  rw [natSum_eq,natSum_eq,← Fin.sum_univ_eq_sum_range _ n,pow_two]
  simp only [count_eq,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have ht : i.val+j.val ∈ Finset.range (2*n) := Finset.mem_range.mpr (by omega)
  simp only [Nat.succ.injEq,ite_mul,zero_mul,Finset.sum_ite_eq,if_pos ht,pow_add]
  ring

theorem digit_count (hu : ∀ i < n, u i ≤ d) (hb : n*d^2 < B) (hk : k < 2*n) :
    digit B ((pack B u n)^2) k = count u n (k+1) := by
  rw [pack_square]
  exact pack_digit (by omega) (fun i _ => lt_of_le_of_lt (count_bound hu (i+1)) hb) hk

/-- B equals 2^e. The bound is checked from the digits of the square.
Taking a right shift instead of dividing by a large power saves work. -/
def packedCheck (u : ℕ → ℕ) (n d b e : ℕ) : Bool :=
  decide (n*d^2 < 2^e) &&
  allLt (fun i => decide (u i ≤ d)) n &&
  decide (2 * natSum u n = n*d) &&
  allLt (fun j => decide (((pack (2^e) u n)^2 >>> (e*j)) % 2^e ≤ b)) (2*n)

theorem packed_sound {b e : ℕ} (hc : packedCheck u n d b e = true) :
    check u n d b = true := by
  simp only [packedCheck,check,allLt_iff,Bool.and_eq_true,decide_eq_true_eq] at hc ⊢
  obtain ⟨⟨⟨hb,hu⟩,hm⟩,hv⟩ := hc
  refine ⟨⟨hu,hm⟩,?_⟩
  intro k hk
  cases k with
  | zero =>
    have hz : count u n 0 = 0 := by
      rw [count,natSum_eq]
      simp
    rw [hz]
    exact Nat.zero_le _
  | succ k =>
    have h := hv k (by omega)
    rw [Nat.shiftRight_eq_div_pow,pow_mul] at h
    rw [← digit_count hu hb (by omega : k < 2*n)]
    exact h

end Folding
