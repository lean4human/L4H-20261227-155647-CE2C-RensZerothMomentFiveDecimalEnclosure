import Conversion

namespace RensWitness
open Finset

noncomputable def vec (c : ℝ) (i : Fin 23) := (coeff i.val : ℝ) * c

lemma norm (c : ℝ) : rensNormSquared (vec c) = weight * c^2 := by
  unfold rensNormSquared weight vec
  rw [accum_real, sum_mul]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

lemma mix (c : ℝ) :
    (scale : ℝ) * (∑ i, ∑ j, rensPairing (41/34) i j * vec c i * vec c j) =
    positivePart * c^2 := by
  unfold positivePart
  rw [accum_real, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [accum_real, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_mul, Nat.cast_mul, realPair]
  unfold vec
  ring

lemma diag (c : ℝ) :
    (scale : ℝ) * (∑ i : Fin 23, 2 * (∑ j ∈ Icc 1 i.val, rensTransfer (41/34) j) * (vec c i)^2) =
    diagonal * c^2 := by
  unfold diagonal
  rw [accum_real, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  have aux : (∑ j ∈ Icc 1 i.val, (kernel j : ℝ)) =
      (scale : ℝ) * ∑ j ∈ Icc 1 i.val, rensTransfer (41/34) j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    obtain ⟨h,h'⟩ := mem_Icc.mp hj
    exact realKernel j h (by omega)
  rw [Nat.cast_mul, Nat.cast_mul, accum_shift, aux, Nat.cast_pow, Nat.cast_ofNat]
  unfold vec
  ring

lemma sample : ∃ y : Fin 23 → ℝ, rensNormSquared y = 1 ∧
    (725285:ℝ)/1000000 * (41/34) < rensRayleighForm (41/34) y := by
  have hw : 0 < (weight : ℝ) := by rw [weight_eq]; norm_num
  have hs : 0 < (scale : ℝ) := by exact_mod_cast (show 0 < scale by decide)
  let c : ℝ := (Real.sqrt weight)⁻¹
  have hc : c^2 = (weight : ℝ)⁻¹ := by
    rw [show c = (Real.sqrt weight)⁻¹ from rfl, inv_pow, Real.sq_sqrt hw.le]
  refine ⟨vec c, by rw [norm, hc, mul_inv_cancel₀ hw.ne'], ?_⟩
  apply lt_of_mul_lt_mul_left _ hs.le
  unfold rensRayleighForm
  rw [mul_sub,mix,diag,hc,← sub_mul,← div_eq_mul_inv,lt_div_iff₀ hw]
  have h : (diagonal:ℝ)*34*1000000 + scale*(weight:ℝ)*41*725285 <
      (positivePart:ℝ)*34*1000000 := by exact_mod_cast lower
  linarith only [h]
end RensWitness
