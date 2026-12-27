import Mathlib

noncomputable def rensTransfer (v : ℝ) (j : ℕ) : ℝ :=
  v ^ 2 / (v ^ 2 + (j : ℝ) ^ 2)

noncomputable def rensNormSquared {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  ∑ i, (2 * (i.val : ℝ) + 1) * (y i) ^ 2

noncomputable def rensPairing {N : ℕ} (v : ℝ) (i j : Fin N) : ℝ :=
  (if i = j then 0 else rensTransfer v (max i.val j.val - min i.val j.val)) +
    rensTransfer v (i.val + j.val + 1)

noncomputable def rensRayleighForm {N : ℕ} (v : ℝ) (y : Fin N → ℝ) : ℝ :=
  (∑ i, ∑ j, rensPairing v i j * y i * y j) -
    ∑ i, 2 * (∑ j ∈ Finset.Icc 1 i.val, rensTransfer v j) * (y i) ^ 2

noncomputable def rensEinsteinTop (v : ℝ) : ℝ :=
  sSup { r | ∃ (N : ℕ) (y : Fin N → ℝ),
    rensNormSquared y = 1 ∧ rensRayleighForm v y = r }

noncomputable def rensZerothMoment : ℝ :=
  sSup { r | ∃ v > 0, r = rensEinsteinTop v / v }

def wishpool_target_prop : Prop :=
  (725285 : ℝ) / 1000000 ≤ rensZerothMoment ∧ rensZerothMoment < 725295 / 1000000
