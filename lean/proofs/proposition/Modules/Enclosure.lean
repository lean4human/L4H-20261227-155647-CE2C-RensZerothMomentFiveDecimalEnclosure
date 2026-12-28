import Witness

namespace RensWitness

def Upper (u : ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → ∀ (n : ℕ) (y : Fin n → ℝ), rensNormSquared y = 1 →
    rensRayleighForm v y ≤ u * v

lemma fromUpper {u : ℝ} (hu : Upper u) (h : u < 725295/1000000) :
    ((725285 : ℝ) / 1000000 ≤ rensZerothMoment ∧ rensZerothMoment < 725295 / 1000000) := by
  have localBound (v : ℝ) (hv : 0 < v) : rensEinsteinTop v / v ≤ u := by
    rw [div_le_iff₀ hv]
    apply csSup_le
    · refine ⟨_,1,(fun _ => 1),?_,rfl⟩
      simp [rensNormSquared]
    · rintro _ ⟨n,y,hy,rfl⟩
      exact hu v hv n y hy
  have upper : ∀ z ∈ {r : ℝ | ∃ v > 0, r = rensEinsteinTop v / v}, z ≤ u := by
    rintro _ ⟨v,hv,rfl⟩
    exact localBound v hv
  have hv : (0:ℝ) < 41/34 := by norm_num
  have mem : rensEinsteinTop (41/34) / (41/34) ∈
      {r : ℝ | ∃ v > 0, r = rensEinsteinTop v / v} := ⟨_,hv,rfl⟩
  unfold rensZerothMoment
  refine ⟨?_, lt_of_le_of_lt (csSup_le ⟨_,mem⟩ upper) h⟩
  refine le_trans ?_ (le_csSup ⟨u,upper⟩ mem)
  rw [le_div_iff₀ hv]
  obtain ⟨y,hy,ht⟩ := sample
  refine ht.le.trans (le_csSup ?_ ⟨23,y,hy,rfl⟩)
  refine ⟨u*(41/34), ?_⟩
  rintro _ ⟨n,z,hz,rfl⟩
  exact hu _ hv n z hz
end RensWitness
