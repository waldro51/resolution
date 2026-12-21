import Desingularization.LogResolution.UniformizationStates.TaylorStarData

section GaussNorm

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (r : ℝ≥0)

noncomputable def gaussNormTerm (f : PowerSeries K) (m : ℕ) : ℝ≥0 := v (PowerSeries.coeff m f) * r ^ m

noncomputable def gaussNorm (f : PowerSeries K) : ℝ≥0 := ⨆ m, gaussNormTerm v r f m

def ConvergesOnClosedDisc (f : PowerSeries K) : Prop := Tendsto (gaussNormTerm v r f) atTop (𝓝 0)

variable {v r}

theorem ConvergesOnClosedDisc.bddAbove_range_gaussNormTerm {f : PowerSeries K} (h : ConvergesOnClosedDisc v r f) : BddAbove (Set.range (gaussNormTerm v r f)) :=
  h.bddAbove_range

theorem gaussNormTerm_le_gaussNorm {f : PowerSeries K} (h : ConvergesOnClosedDisc v r f) (m : ℕ) : gaussNormTerm v r f m ≤ gaussNorm v r f :=
  le_ciSup h.bddAbove_range_gaussNormTerm m

theorem gaussNorm_le_of_forall_gaussNormTerm_le {f : PowerSeries K} {c : ℝ≥0} (h : ∀ m, gaussNormTerm v r f m ≤ c) : gaussNorm v r f ≤ c :=
  ciSup_le h

theorem ConvergesOnClosedDisc.exists_gaussNorm_eq_gaussNormTerm {f : PowerSeries K} (h : ConvergesOnClosedDisc v r f) : ∃ m, gaussNorm v r f = gaussNormTerm v r f m := by
  by_cases h0 : ∀ m, gaussNormTerm v r f m = 0
  · exact ⟨0, le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => by rw [h0 m, h0 0]) (gaussNormTerm_le_gaussNorm h 0)⟩
  push Not at h0
  obtain ⟨m0, hm0⟩ := h0
  have hpos : 0 < gaussNormTerm v r f m0 := pos_iff_ne_zero.2 hm0
  have hev : ∀ᶠ m in atTop, gaussNormTerm v r f m < gaussNormTerm v r f m0 := h (Iio_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨m, -, hmax⟩ := (Finset.range (max N (m0 + 1))).exists_max_image (gaussNormTerm v r f)
    ⟨m0, by simp⟩
  refine ⟨m, le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun n => ?_) (gaussNormTerm_le_gaussNorm h m)⟩
  by_cases hn : n < max N (m0 + 1)
  · exact hmax n (Finset.mem_range.2 hn)
  · exact (hN n ((le_max_left _ _).trans (le_of_not_gt hn))).le.trans
      (hmax m0 (by simp))

theorem gaussNormTerm_add_le (f g : PowerSeries K) (m : ℕ) :
    gaussNormTerm v r (f + g) m ≤ max (gaussNormTerm v r f m) (gaussNormTerm v r g m) := by
  unfold gaussNormTerm
  rw [map_add]
  rcases le_max_iff.1 (v.map_add (PowerSeries.coeff m f) (PowerSeries.coeff m g)) with h | h
  · exact (mul_le_mul' h le_rfl).trans (le_max_left _ _)
  · exact (mul_le_mul' h le_rfl).trans (le_max_right _ _)

theorem gaussNorm_add_le {f g : PowerSeries K} (hf : ConvergesOnClosedDisc v r f) (hg : ConvergesOnClosedDisc v r g) :
    gaussNorm v r (f + g) ≤ max (gaussNorm v r f) (gaussNorm v r g) :=
  gaussNorm_le_of_forall_gaussNormTerm_le fun m => (gaussNormTerm_add_le f g m).trans (max_le_max (gaussNormTerm_le_gaussNorm hf m) (gaussNormTerm_le_gaussNorm hg m))

theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (x : ι → K) (c t : ℝ≥0)
    (h : ∀ i ∈ s, v (x i) * t ≤ c) : v (∑ i ∈ s, x i) * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => v (x i)) hs
  exact (mul_le_mul' (v.map_sum_le fun i hi => hmax i hi) le_rfl).trans (h i0 hi0)

theorem gaussNormTerm_mul_le {f g : PowerSeries K} (hf : ConvergesOnClosedDisc v r f) (hg : ConvergesOnClosedDisc v r g) (n : ℕ) :
    gaussNormTerm v r (f * g) n ≤ gaussNorm v r f * gaussNorm v r g := by
  unfold gaussNormTerm
  rw [PowerSeries.coeff_mul]
  refine valuation_sum_mul_le _ _ _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n =
      gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 := by
    unfold gaussNormTerm; rw [map_mul, ← hp, pow_add]; ring
  rw [e]; exact mul_le_mul' (gaussNormTerm_le_gaussNorm hf _) (gaussNormTerm_le_gaussNorm hg _)

theorem gaussNorm_mul_le {f g : PowerSeries K} (hf : ConvergesOnClosedDisc v r f) (hg : ConvergesOnClosedDisc v r g) :
    gaussNorm v r (f * g) ≤ gaussNorm v r f * gaussNorm v r g := gaussNorm_le_of_forall_gaussNormTerm_le (gaussNormTerm_mul_le hf hg)

theorem gaussNormTerm_zero (f : PowerSeries K) : gaussNormTerm v r f 0 = v (PowerSeries.coeff 0 f) := by
  simp [gaussNormTerm]

theorem gaussNormTerm_le_of_radius_le {f : PowerSeries K} {r' : ℝ≥0} (hr : r' ≤ r) (m : ℕ) : gaussNormTerm v r' f m ≤ gaussNormTerm v r f m :=
  mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hr m)

theorem ConvergesOnClosedDisc.mono {f : PowerSeries K} {r' : ℝ≥0} (h : ConvergesOnClosedDisc v r f) (hr : r' ≤ r) : ConvergesOnClosedDisc v r' f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun m => gaussNormTerm_le_of_radius_le hr m)

end

section
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {r : ℝ≥0}

theorem valuation_coeff_mul_coeff_mul_pow_eq (f g : PowerSeries K) {n : ℕ} (p : ℕ × ℕ) (hp : p.1 + p.2 = n) :
    v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n = gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 := by
  unfold gaussNormTerm; rw [map_mul, ← hp, pow_add]; ring

theorem mul_gaussNorm_le_gaussNorm_mul {f g : PowerSeries K} (hf : ConvergesOnClosedDisc v r f) (hg : ConvergesOnClosedDisc v r g) (hfg : ConvergesOnClosedDisc v r (f * g))
    (hr : 0 < r) : gaussNorm v r f * gaussNorm v r g ≤ gaussNorm v r (f * g) := by
  by_cases hF : gaussNorm v r f = 0
  · simp [hF]
  by_cases hG : gaussNorm v r g = 0
  · simp [hG]
  have hFp : 0 < gaussNorm v r f := pos_iff_ne_zero.2 hF
  have hGp : 0 < gaussNorm v r g := pos_iff_ne_zero.2 hG
  have ef : ∃ m, gaussNormTerm v r f m = gaussNorm v r f := hf.exists_gaussNorm_eq_gaussNormTerm.imp fun _ h => h.symm
  have eg : ∃ m, gaussNormTerm v r g m = gaussNorm v r g := hg.exists_gaussNorm_eq_gaussNormTerm.imp fun _ h => h.symm
  classical
  set i0 := Nat.find ef with hi0d
  set j0 := Nat.find eg with hj0d
  have hi0 : gaussNormTerm v r f i0 = gaussNorm v r f := Nat.find_spec ef
  have hj0 : gaussNormTerm v r g j0 = gaussNorm v r g := Nat.find_spec eg
  have hlti : ∀ i < i0, gaussNormTerm v r f i < gaussNorm v r f := fun i hi =>
    lt_of_le_of_ne (gaussNormTerm_le_gaussNorm hf i) (Nat.find_min ef hi)
  have hltj : ∀ j < j0, gaussNormTerm v r g j < gaussNorm v r g := fun j hj =>
    lt_of_le_of_ne (gaussNormTerm_le_gaussNorm hg j) (Nat.find_min eg hj)
  refine le_trans ?_ (gaussNormTerm_le_gaussNorm hfg (i0 + j0))
  have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
  have hLeadingTermEq : v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) * r ^ (i0 + j0) =
      gaussNorm v r f * gaussNorm v r g := by
    rw [valuation_coeff_mul_coeff_mul_pow_eq f g (i0, j0) rfl, hi0, hj0]
  have hLeadingTermNeZero : v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hLeadingTermEq; exact (mul_pos hFp hGp).ne' hLeadingTermEq.symm
  have hrest : ∀ p : ℕ × ℕ, p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0) →
      v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hlt : gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 < gaussNorm v r f * gaussNorm v r g := by
      rcases lt_trichotomy p.1 i0 with h | h | h
      · calc gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 ≤ gaussNormTerm v r f p.1 * gaussNorm v r g := mul_le_mul' le_rfl (gaussNormTerm_le_gaussNorm hg _)
          _ < gaussNorm v r f * gaussNorm v r g := mul_lt_mul_of_pos_right (hlti _ h) hGp
      · exfalso; apply hne; ext
        · exact h
        · simp only; omega
      · have h2 : p.2 < j0 := by omega
        calc gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 ≤ gaussNorm v r f * gaussNormTerm v r g p.2 := mul_le_mul' (gaussNormTerm_le_gaussNorm hf _) le_rfl
          _ < gaussNorm v r f * gaussNorm v r g := mul_lt_mul_of_pos_left (hltj _ h2) hFp
    rw [← valuation_coeff_mul_coeff_mul_pow_eq f g p hp, ← hLeadingTermEq] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le
  have hsum : v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) := v.map_sum_lt hLeadingTermNeZero hrest
  unfold gaussNormTerm
  rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem, v.map_add_eq_of_lt_left hsum]
  exact hLeadingTermEq.ge

theorem gaussNorm_mul {f g : PowerSeries K} (hf : ConvergesOnClosedDisc v r f) (hg : ConvergesOnClosedDisc v r g) (hfg : ConvergesOnClosedDisc v r (f * g))
    (hr : 0 < r) : gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g :=
  le_antisymm (gaussNorm_mul_le hf hg) (mul_gaussNorm_le_gaussNorm_mul hf hg hfg hr)

theorem valuation_coeff_zero_le_gaussNorm {f : PowerSeries K} (hf : ConvergesOnClosedDisc v r f) : v (PowerSeries.coeff 0 f) ≤ gaussNorm v r f := by
  rw [← gaussNormTerm_zero (r := r)]; exact gaussNormTerm_le_gaussNorm hf 0

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end GaussNorm

section WeierstrassDivision

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0) (A : Subalgebra k K) (W : K)

structure WeierstrassDivisionData : Prop where
  pos : 0 < ρ
  const : ∀ g, familyCoeff θ 0 g = g
  conv : ∀ g ∈ A, ConvergesOnClosedDisc v ρ (θ g)
  unit : ∀ g ∈ A, IsIndexZero v θ ρ g → g⁻¹ ∈ A
  WA : W ∈ A
  Wlt : v W < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W
  div : ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ g ∧
    (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x) ≤ ε ∨ IsIndexZero v θ ρ (g - W * x))

variable {v θ ρ A W}

theorem gaussNorm_eq_gaussNorm_map (r : ℝ≥0) (g : K) : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r g = gaussNorm v r (θ g) := rfl

theorem familyCoeff_eq_coeff (m : ℕ) (g : K) : familyCoeff θ m g = PowerSeries.coeff m (θ g) := rfl

theorem gaussNormTerm_map_eq_valuation_familyCoeff (r : ℝ≥0) (g : K) (m : ℕ) : gaussNormTerm v r (θ g) m = v (familyCoeff θ m g) * r ^ m := rfl

theorem gaussNorm_eq_valuation_of_isIndexZero {r : ℝ≥0} (hc : ∀ g, familyCoeff θ 0 g = g) {γ : K} (hr : r ≤ ρ) (hγ : IsIndexZero v θ ρ γ) :
    Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r γ = v γ := by
  refine le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => ?_) ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [gaussNormTerm_map_eq_valuation_familyCoeff, hc, pow_zero, mul_one]
    · exact (gaussNormTerm_le_of_radius_le (f := θ γ) hr m).trans (hγ.2 m hm).le
  · have hb : BddAbove (Set.range fun m => v (familyCoeff θ m γ) * r ^ m) := by
      refine ⟨v γ, ?_⟩
      rintro _ ⟨m, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hc]
      · exact (gaussNormTerm_le_of_radius_le (f := θ γ) hr m).trans (hγ.2 m hm).le
    calc v γ = v (familyCoeff θ 0 γ) * r ^ 0 := by simp [hc]
      _ ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r γ := le_ciSup (f := fun m => v (familyCoeff θ m γ) * r ^ m) hb 0

theorem valuation_le_gaussNorm {r : ℝ≥0} (hc : ∀ g, familyCoeff θ 0 g = g) {g : K} (hg : ConvergesOnClosedDisc v r (θ g)) :
    v g ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r g := by
  have := valuation_coeff_zero_le_gaussNorm hg; rwa [← familyCoeff_eq_coeff, hc] at this

theorem valuation_le_gaussNorm_add_mul_of_isIndexZero (hc : ∀ g, familyCoeff θ 0 g = g) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ)
    (hconv : ∀ g ∈ A, ConvergesOnClosedDisc v r (θ g)) (hWA : W ∈ A) (hW : v W < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r W)
    {γ x : K} (hγA : γ ∈ A) (hγ : IsIndexZero v θ ρ γ) (hx : x ∈ A) :
    v γ ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (γ + W * x) := by
  have hγr : ∀ m, 0 < m → v (familyCoeff θ m γ) * r ^ m < v γ := fun m hm =>
    lt_of_le_of_lt (gaussNormTerm_le_of_radius_le (f := θ γ) hr m) (hγ.2 m hm)
  have hWx : W * x ∈ A := A.mul_mem hWA hx
  have hsum : γ + W * x ∈ A := A.add_mem hγA hWx
  by_cases hx0 : x = 0
  · subst hx0; simpa using valuation_le_gaussNorm hc (hconv γ hγA)
  have hvx : 0 < v x := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hx0
  have hlow : v (W * x) < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (W * x) := by
    have e1 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (W * x) = Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r W * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r x := by
      rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, show θ (W * x) = θ W * θ x from map_mul θ W x]
      exact gaussNorm_mul (hconv W hWA) (hconv x hx) (by rw [← map_mul]; exact hconv _ hWx) hr0
    rw [e1, map_mul]
    calc v W * v x < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r W * v x := mul_lt_mul_of_pos_right hW hvx
      _ ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r W * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r x := mul_le_mul' le_rfl (valuation_le_gaussNorm hc (hconv x hx))
  by_cases hc1 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (W * x) < v γ
  · have h1 : v (W * x) < v γ := lt_of_le_of_lt (valuation_le_gaussNorm hc (hconv _ hWx)) hc1
    have := valuation_le_gaussNorm hc (hconv _ hsum)
    rwa [v.map_add_eq_of_lt_left h1] at this
  · push Not at hc1
    obtain ⟨m, hm⟩ := (hconv _ hWx).exists_gaussNorm_eq_gaussNormTerm
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [← gaussNorm_eq_gaussNorm_map, gaussNormTerm_map_eq_valuation_familyCoeff, hc, pow_zero, mul_one] at hm; exact hlow.ne hm.symm
    have hlt : v (familyCoeff θ m γ) * r ^ m < v (familyCoeff θ m (W * x)) * r ^ m :=
      lt_of_lt_of_le (hγr m (Nat.pos_of_ne_zero hm0)) (hc1.trans (by rw [← gaussNormTerm_map_eq_valuation_familyCoeff, ← hm]; rfl))
    have hlt' : v (familyCoeff θ m γ) < v (familyCoeff θ m (W * x)) := lt_of_mul_lt_mul_right hlt zero_le
    have : v (familyCoeff θ m (γ + W * x)) * r ^ m = v (familyCoeff θ m (W * x)) * r ^ m := by
      rw [familyCoeff_eq_coeff, map_add, map_add, ← familyCoeff_eq_coeff, ← familyCoeff_eq_coeff, v.map_add_eq_of_lt_right hlt']
    calc v γ ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (W * x) := hc1
      _ = v (familyCoeff θ m (W * x)) * r ^ m := hm
      _ = v (familyCoeff θ m (γ + W * x)) * r ^ m := this.symm
      _ ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (γ + W * x) := gaussNormTerm_le_gaussNorm (hconv _ hsum) m

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end WeierstrassDivision
