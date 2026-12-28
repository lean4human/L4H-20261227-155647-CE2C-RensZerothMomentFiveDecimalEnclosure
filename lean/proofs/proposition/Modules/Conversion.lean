import Target
import Numbers

namespace RensWitness

open Finset
lemma accum_real (f : ℕ → ℕ) (n : ℕ) :
    (accum f n : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

lemma accum_shift (f : ℕ → ℕ) (n : ℕ) :
    (accum (fun i => f (i+1)) n : ℝ) = ∑ i ∈ Icc 1 n, (f i : ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext x
      simp only [mem_insert,mem_Icc]
      omega
    rw [accum, Nat.cast_add, ih, e, sum_insert (by simp), add_comm]

lemma exactDen (k : ℕ) (hk : 0 < k) (hl : k ≤ 45) :
    kernel k * den k = scale * 1681 := by
  have all : ∀ i : Fin 45, kernel (i.val+1) * den (i.val+1) = scale*1681 := by decide
  simpa only [Nat.sub_add_cancel hk] using all ⟨k-1,by omega⟩

lemma realKernel (k : ℕ) (hk : 0 < k) (hl : k ≤ 45) :
    (kernel k : ℝ) = scale * rensTransfer (41/34) k := by
  have a := congrArg (Nat.cast : ℕ → ℝ) (exactDen k hk hl)
  unfold den at a
  push_cast at a
  unfold rensTransfer
  field_simp
  nlinarith only [a]

lemma realPair (i j : Fin 23) :
    (pair i.val j.val : ℝ) = scale * rensPairing (41/34) i j := by
  unfold pair rensPairing
  rw [Nat.cast_add, realKernel (i.val+j.val+1) (by omega) (by omega), mul_add]
  by_cases h : i = j
  · simp [h]
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [ite_eq_right h, ite_eq_right ne, realKernel _ (by omega) (by omega)]
end RensWitness
