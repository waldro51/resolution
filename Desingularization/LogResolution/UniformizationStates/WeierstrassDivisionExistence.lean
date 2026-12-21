module

public import Desingularization.LogResolution.UniformizationStates.TaylorStarData
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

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

section ResidueSeminorm

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

variable (v θ ρ A W) in
noncomputable def residueSeminorm (g : K) : ℝ≥0 := ⨅ x : A, Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)

theorem residueSeminorm_le_gaussNorm_sub_mul (g : K) {x : K} (hx : x ∈ A) : residueSeminorm v θ ρ A W g ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x) :=
  ciInf_le (OrderBot.bddBelow _) (⟨x, hx⟩ : A)

theorem le_residueSeminorm {g : K} {c : ℝ≥0} (h : ∀ x ∈ A, c ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)) : c ≤ residueSeminorm v θ ρ A W g :=
  le_ciInf fun x => h x x.2

theorem gaussNorm_zero (r : ℝ≥0) : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (0 : K) = 0 :=
  le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => by simp [gaussNormTerm]) zero_le

theorem gaussNorm_neg (r : ℝ≥0) (b : K) : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (-b) = Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r b := by
  simp only [Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm, familyCoeff, map_neg, Valuation.map_neg]

theorem residueSeminorm_apply_le_gaussNorm {g : K} : residueSeminorm v θ ρ A W g ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ g := by
  simpa using residueSeminorm_le_gaussNorm_sub_mul (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) g A.zero_mem

theorem residueSeminorm_W_mul_eq_zero {x : K} (hx : x ∈ A) : residueSeminorm v θ ρ A W (W * x) = 0 :=
  le_antisymm ((residueSeminorm_le_gaussNorm_sub_mul _ hx).trans (by rw [sub_self, gaussNorm_zero])) zero_le

theorem residueSeminorm_neg (a : K) : residueSeminorm v θ ρ A W (-a) = residueSeminorm v θ ρ A W a := by
  refine le_antisymm (le_residueSeminorm fun x hx => ?_) (le_residueSeminorm fun x hx => ?_)
  · refine (residueSeminorm_le_gaussNorm_sub_mul _ (A.neg_mem hx)).trans (le_of_eq ?_)
    rw [← gaussNorm_neg ρ (a - W * x)]; congr 1; ring
  · refine (residueSeminorm_le_gaussNorm_sub_mul _ (A.neg_mem hx)).trans (le_of_eq ?_)
    rw [← gaussNorm_neg ρ (-a - W * x)]; congr 1; ring

theorem familyCoeff_algebraMap_eq_zero (c : k) {m : ℕ} (hm : 0 < m) : familyCoeff θ m (algebraMap k K c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, familyCoeff, map_smul, map_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_one, if_neg hm.ne', smul_zero]

theorem isIndexZero_algebraMap {c : k} (hc : v (algebraMap k K c) = 1) : IsIndexZero v θ ρ (algebraMap k K c) := by
  refine ⟨fun h0 => by rw [h0, map_zero] at hc; exact zero_ne_one hc, fun m hm => ?_⟩
  rw [familyCoeff_algebraMap_eq_zero c hm, map_zero, zero_mul, hc]; exact one_pos

theorem isIndexZero_one : IsIndexZero v θ ρ (1 : K) := by
  simpa using isIndexZero_algebraMap (θ := θ) (ρ := ρ) (v := v) (c := (1 : k)) (by simp)

theorem IndexZero.valuation_pos {γ : K} (hγ : IsIndexZero v θ ρ γ) : 0 < v γ := by
  rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hγ.1

theorem gaussNormTerm_le_valuation_of_isIndexZero (hc : ∀ g, familyCoeff θ 0 g = g) {γ : K} (hγ : IsIndexZero v θ ρ γ) (i : ℕ) :
    gaussNormTerm v ρ (θ γ) i ≤ v γ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [gaussNormTerm_map_eq_valuation_familyCoeff, hc, pow_zero, mul_one]
  · exact (hγ.2 i hi).le

theorem isIndexZero_mul (hc : ∀ g, familyCoeff θ 0 g = g) {γ γ' : K} (hγ : IsIndexZero v θ ρ γ)
    (hγ' : IsIndexZero v θ ρ γ') : IsIndexZero v θ ρ (γ * γ') := by
  refine ⟨mul_ne_zero hγ.1 hγ'.1, fun m hm => ?_⟩
  have hpos : 0 < v γ * v γ' := mul_pos (IndexZero.valuation_pos hγ) (IndexZero.valuation_pos hγ')
  rw [familyCoeff_eq_coeff, map_mul, PowerSeries.coeff_mul, map_mul]
  rcases (Finset.HasAntidiagonal.antidiagonal m).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, map_zero, zero_mul]; exact hpos
  obtain ⟨p0, hp0, hmax⟩ := (Finset.HasAntidiagonal.antidiagonal m).exists_max_image
    (fun p => v (PowerSeries.coeff p.1 (θ γ) * PowerSeries.coeff p.2 (θ γ'))) hne
  refine lt_of_le_of_lt (mul_le_mul' (v.map_sum_le fun p hp => hmax p hp) le_rfl) ?_
  have hp0' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp0
  rw [valuation_coeff_mul_coeff_mul_pow_eq _ _ p0 hp0']
  rcases Nat.eq_zero_or_pos p0.1 with h1 | h1
  · have h2 : 0 < p0.2 := by omega
    calc gaussNormTerm v ρ (θ γ) p0.1 * gaussNormTerm v ρ (θ γ') p0.2 ≤ v γ * gaussNormTerm v ρ (θ γ') p0.2 :=
          mul_le_mul' (gaussNormTerm_le_valuation_of_isIndexZero hc hγ _) le_rfl
      _ < v γ * v γ' := mul_lt_mul_of_pos_left (hγ'.2 _ h2) (IndexZero.valuation_pos hγ)
  · calc gaussNormTerm v ρ (θ γ) p0.1 * gaussNormTerm v ρ (θ γ') p0.2 ≤ gaussNormTerm v ρ (θ γ) p0.1 * v γ' :=
          mul_le_mul' le_rfl (gaussNormTerm_le_valuation_of_isIndexZero hc hγ' _)
      _ < v γ * v γ' := mul_lt_mul_of_pos_right (hγ.2 _ h1) (IndexZero.valuation_pos hγ')

variable (h : WeierstrassDivisionData v θ ρ A W)
include h

theorem gaussNorm_add_le_of_mem {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (a + b) ≤ max (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ a) (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b) := by
  rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_add]; exact gaussNorm_add_le (h.conv a ha) (h.conv b hb)

theorem gaussNorm_mul_le_of_mem {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (a * b) ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ a * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b := by
  rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_mul]; exact gaussNorm_mul_le (h.conv a ha) (h.conv b hb)

theorem gaussNorm_mul_of_mem {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (a * b) = Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ a * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b := by
  rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_mul]
  exact gaussNorm_mul (h.conv a ha) (h.conv b hb) (by rw [← map_mul]; exact h.conv _ (A.mul_mem ha hb)) h.pos

theorem residueSeminorm_add_mul_eq_valuation_of_isIndexZero {γ x : K} (hγA : γ ∈ A) (hγ : IsIndexZero v θ ρ γ) (hx : x ∈ A) :
    residueSeminorm v θ ρ A W (γ + W * x) = v γ := by
  refine le_antisymm ((residueSeminorm_le_gaussNorm_sub_mul _ hx).trans (le_of_eq ?_)) (le_residueSeminorm fun x' hx' => ?_)
  · rw [add_sub_cancel_right]; exact gaussNorm_eq_valuation_of_isIndexZero h.const le_rfl hγ
  · have e : γ + W * x - W * x' = γ + W * (x - x') := by ring
    rw [e]
    exact valuation_le_gaussNorm_add_mul_of_isIndexZero h.const h.pos le_rfl h.conv h.WA h.Wlt hγA hγ (A.sub_mem hx hx')

theorem residueSeminorm_eq_valuation_of_isIndexZero {γ : K} (hγA : γ ∈ A) (hγ : IsIndexZero v θ ρ γ) : residueSeminorm v θ ρ A W γ = v γ := by
  simpa using residueSeminorm_add_mul_eq_valuation_of_isIndexZero h hγA hγ A.zero_mem

theorem residueSeminorm_eq_zero_or_exists_isIndexZero {g : K} (hg : g ∈ A) :
    residueSeminorm v θ ρ A W g = 0 ∨ ∃ γ ∈ A, IsIndexZero v θ ρ γ ∧ ∃ x ∈ A, g = γ + W * x := by
  by_cases hQ : residueSeminorm v θ ρ A W g = 0
  · exact Or.inl hQ
  right
  have hpos : 0 < residueSeminorm v θ ρ A W g := pos_iff_ne_zero.2 hQ
  obtain ⟨x, hx, -, hx2⟩ := h.div g hg (residueSeminorm v θ ρ A W g / 2) (half_pos hpos)
  rcases hx2 with hx2 | hx2
  · exact absurd ((residueSeminorm_le_gaussNorm_sub_mul g hx).trans hx2) (not_le.2 (half_lt_self hpos))
  · exact ⟨g - W * x, A.sub_mem hg (A.mul_mem h.WA hx), hx2, x, hx, by ring⟩

theorem residueSeminorm_add_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    residueSeminorm v θ ρ A W (a + b) ≤ max (residueSeminorm v θ ρ A W a) (residueSeminorm v θ ρ A W b) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨x, hx⟩, hx'⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨⟨y, hy⟩, hy'⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  have e : a + b - W * (x + y) = (a - W * x) + (b - W * y) := by ring
  have := (residueSeminorm_le_gaussNorm_sub_mul (v := v) (θ := θ) (ρ := ρ) (W := W) (a + b) (A.add_mem hx hy)).trans
    (le_of_eq (congrArg (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ) e))
  have hWx := A.mul_mem h.WA hx
  have hWy := A.mul_mem h.WA hy
  exact absurd (this.trans (gaussNorm_add_le_of_mem h (A.sub_mem ha hWx) (A.sub_mem hb hWy)))
    (not_le.2 (max_lt hx' hy'))

theorem residueSeminorm_mul_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    residueSeminorm v θ ρ A W (a * b) ≤ residueSeminorm v θ ρ A W a * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b := by
  have key : ∀ x ∈ A, residueSeminorm v θ ρ A W (a * b) ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (a - W * x) * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b := by
    intro x hx
    have e : a * b - W * (x * b) = (a - W * x) * b := by ring
    calc residueSeminorm v θ ρ A W (a * b) ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (a * b - W * (x * b)) := residueSeminorm_le_gaussNorm_sub_mul _ (A.mul_mem hx hb)
      _ = Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ ((a - W * x) * b) := by rw [e]
      _ ≤ _ := gaussNorm_mul_le_of_mem h (A.sub_mem ha (A.mul_mem h.WA hx)) hb
  by_cases hb0 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b = 0
  · have := key 0 A.zero_mem; rw [hb0, mul_zero] at this; rw [hb0, mul_zero]; exact this
  have hbp : 0 < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b := pos_iff_ne_zero.2 hb0
  have : residueSeminorm v θ ρ A W (a * b) / Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ b ≤ residueSeminorm v θ ρ A W a :=
    le_residueSeminorm fun x hx => (div_le_iff₀ hbp).2 (key x hx)
  exact (div_le_iff₀ hbp).1 this

theorem residueSeminorm_mul {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    residueSeminorm v θ ρ A W (a * b) = residueSeminorm v θ ρ A W a * residueSeminorm v θ ρ A W b := by
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h ha with h0 | ⟨γ, hγA, hγ, x, hx, rfl⟩
  · rw [h0, zero_mul]; exact le_antisymm ((residueSeminorm_mul_le h ha hb).trans (by rw [h0, zero_mul])) zero_le
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h hb with h0 | ⟨γ', hγA', hγ', y, hy, rfl⟩
  · rw [h0, mul_zero, mul_comm]
    exact le_antisymm ((residueSeminorm_mul_le h hb ha).trans (by rw [h0, zero_mul])) zero_le
  have e : (γ + W * x) * (γ' + W * y) = γ * γ' + W * (x * γ' + γ * y + W * x * y) := by ring
  have hz : x * γ' + γ * y + W * x * y ∈ A :=
    A.add_mem (A.add_mem (A.mul_mem hx hγA') (A.mul_mem hγA hy)) (A.mul_mem (A.mul_mem h.WA hx) hy)
  rw [e, residueSeminorm_add_mul_eq_valuation_of_isIndexZero h (A.mul_mem hγA hγA') (isIndexZero_mul h.const hγ hγ') hz, residueSeminorm_add_mul_eq_valuation_of_isIndexZero h hγA hγ hx,
    residueSeminorm_add_mul_eq_valuation_of_isIndexZero h hγA' hγ' hy, map_mul]

theorem residueSeminorm_congr_of_sub {a b : K} (ha : a ∈ A) (hb : b ∈ A) (hab : residueSeminorm v θ ρ A W (a - b) = 0) :
    residueSeminorm v θ ρ A W a = residueSeminorm v θ ρ A W b := by
  have h1 := residueSeminorm_add_le h hb (A.sub_mem ha hb)
  rw [add_sub_cancel, hab, max_eq_left zero_le] at h1
  have h2 := residueSeminorm_add_le h ha (A.sub_mem hb ha)
  rw [add_sub_cancel, ← neg_sub, residueSeminorm_neg, hab, max_eq_left zero_le] at h2
  exact le_antisymm h1 h2

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end ResidueSeminorm

section ResidueValuation

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem residueSeminorm_zero : residueSeminorm v θ ρ A W 0 = 0 := by
  simpa using residueSeminorm_W_mul_eq_zero (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) A.zero_mem

def residueZeroIdeal (h : WeierstrassDivisionData v θ ρ A W) : Ideal A where
  carrier := {g | residueSeminorm v θ ρ A W (g : K) = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *
    exact le_antisymm ((residueSeminorm_add_le h a.2 b.2).trans (by rw [ha, hb, max_self])) zero_le
  zero_mem' := by simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero]; exact residueSeminorm_zero
  smul_mem' c g hg := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [mul_comm]; exact le_antisymm ((residueSeminorm_mul_le h g.2 c.2).trans (by rw [hg, zero_mul])) zero_le

theorem residueZeroIdeal_isMaximal (h : WeierstrassDivisionData v θ ρ A W) : (residueZeroIdeal h).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hle hx hxJ => ?_⟩
  · have h1' : residueSeminorm v θ ρ A W (1 : K) = 0 := h1
    rw [residueSeminorm_eq_valuation_of_isIndexZero h A.one_mem isIndexZero_one, map_one] at h1'; exact one_ne_zero h1'
  · rcases residueSeminorm_eq_zero_or_exists_isIndexZero h x.2 with h0 | ⟨γ, hγA, hγ, y, hy, hxy⟩
    · exact absurd h0 hx
    have hinv := h.unit γ hγA hγ
    let g : A := ⟨γ⁻¹, hinv⟩
    let w : A := ⟨W * (y * γ⁻¹), A.mul_mem h.WA (A.mul_mem hy hinv)⟩
    have hw : w ∈ residueZeroIdeal h := residueSeminorm_W_mul_eq_zero (A.mul_mem hy hinv)
    have e : (1 : A) = x * g - w := by
      apply Subtype.ext
      change (1 : K) = (x : K) * γ⁻¹ - W * (y * γ⁻¹)
      rw [hxy, add_mul, mul_inv_cancel₀ hγ.1]; ring
    rw [e]; exact J.sub_mem (J.mul_mem_right g hxJ) (hle hw)

noncomputable abbrev fieldQuotient (h : WeierstrassDivisionData v θ ρ A W) : Field (A ⧸ residueZeroIdeal h) :=
  @Ideal.Quotient.field _ _ (residueZeroIdeal h) (residueZeroIdeal_isMaximal h)

noncomputable def residueSeminormQuotient (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : ℝ≥0 :=
  residueSeminorm v θ ρ A W ((Function.surjInv (Ideal.Quotient.mk_surjective (I := residueZeroIdeal h)) y : A) : K)

theorem residueSeminormQuotient_mk (h : WeierstrassDivisionData v θ ρ A W) (g : A) : residueSeminormQuotient h (Ideal.Quotient.mk (residueZeroIdeal h) g) = residueSeminorm v θ ρ A W g := by
  unfold residueSeminormQuotient
  have e : Ideal.Quotient.mk (residueZeroIdeal h) (Function.surjInv (Ideal.Quotient.mk_surjective (I := residueZeroIdeal h))
      (Ideal.Quotient.mk (residueZeroIdeal h) g)) = Ideal.Quotient.mk (residueZeroIdeal h) g := Function.surjInv_eq _ _
  rw [Ideal.Quotient.eq] at e
  exact residueSeminorm_congr_of_sub h (Subtype.prop _) g.2 e

noncomputable def residueValuation (h : WeierstrassDivisionData v θ ρ A W) : Valuation (A ⧸ residueZeroIdeal h) ℝ≥0 where
  toFun := residueSeminormQuotient h
  map_zero' := by rw [← map_zero (Ideal.Quotient.mk (residueZeroIdeal h)), residueSeminormQuotient_mk]; exact residueSeminorm_zero
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (residueZeroIdeal h)), residueSeminormQuotient_mk, OneMemClass.coe_one, residueSeminorm_eq_valuation_of_isIndexZero h A.one_mem isIndexZero_one,
      map_one]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, residueSeminormQuotient_mk, residueSeminormQuotient_mk, residueSeminormQuotient_mk, Subalgebra.coe_mul]; exact residueSeminorm_mul h a.2 b.2
  map_add_le_max' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, residueSeminormQuotient_mk, residueSeminormQuotient_mk, residueSeminormQuotient_mk, Subalgebra.coe_add]; exact residueSeminorm_add_le h a.2 b.2

theorem residueValuation_mk (h : WeierstrassDivisionData v θ ρ A W) (g : A) : residueValuation h (Ideal.Quotient.mk (residueZeroIdeal h) g) = residueSeminorm v θ ρ A W g :=
  residueSeminormQuotient_mk h g

theorem mk_eq_zero_iff_residueSeminorm_eq_zero (h : WeierstrassDivisionData v θ ρ A W) (g : A) :
    Ideal.Quotient.mk (residueZeroIdeal h) g = 0 ↔ residueSeminorm v θ ρ A W g = 0 := Ideal.Quotient.eq_zero_iff_mem

theorem exists_isIndexZero_mk_eq (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) (hy : y ≠ 0) :
    ∃ γ : A, IsIndexZero v θ ρ γ ∧ Ideal.Quotient.mk (residueZeroIdeal h) γ = y := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h g.2 with h0 | ⟨γ, hγA, hγ, x, hx, hgx⟩
  · exact absurd ((mk_eq_zero_iff_residueSeminorm_eq_zero h g).2 h0) hy
  refine ⟨⟨γ, hγA⟩, hγ, ?_⟩
  rw [Ideal.Quotient.eq]
  change residueSeminorm v θ ρ A W ((γ : K) - g) = 0
  rw [hgx, show γ - (γ + W * x) = W * (-x) by ring]; exact residueSeminorm_W_mul_eq_zero (A.neg_mem hx)

end

end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end ResidueValuation

section WeierstrassDivisionExistence

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem weierstrassDivisionData_of_isDivisionData (hS : AlmostIterativeTaylorExpansion v θ ρ A c0) (hDv : IsDivisionData v θ ρ A W) : WeierstrassDivisionData v θ ρ A W := by
  obtain ⟨hWA, ⟨q, hq, hdom⟩, hdiv⟩ := hDv
  refine ⟨hS.pos, hS.const, hS.conv, hS.unit, hWA, ?_, hdiv⟩
  have h1 := hdom 0 hq.ne
  rw [pow_zero, mul_one, hS.const] at h1
  exact lt_of_lt_of_le h1 (gaussNormTerm_le_gaussNorm (f := θ W) (hS.conv W hWA) q)

theorem exists_gaussNorm_eq_familyCoeff_mul_pow (hS : AlmostIterativeTaylorExpansion v θ ρ A c0) (hDv : IsDivisionData v θ ρ A W) :
    ∃ q, 0 < q ∧ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W = v (familyCoeff θ q W) * ρ ^ q := by
  obtain ⟨hWA, ⟨q, hq, hdom⟩, -⟩ := hDv
  refine ⟨q, hq, le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => ?_) (gaussNormTerm_le_gaussNorm (f := θ W) (hS.conv W hWA) q)⟩
  by_cases hm : m = q
  · subst hm; exact le_rfl
  · exact (hdom m hm).le

theorem exists_lt_one_lt_pow {t : ℝ≥0} (ht : t < 1) {q : ℕ} (hq : q ≠ 0) : ∃ lm : ℝ≥0, lm < 1 ∧ t < lm ^ q := by
  set x : ℝ≥0 := (1 + t) / 2
  have htx : t < x := by
    rw [← NNReal.coe_lt_coe]; simp only [x, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 ht; simp only [NNReal.coe_one] at this; linarith
  have hx1 : x < 1 := by
    rw [← NNReal.coe_lt_coe]; simp only [x, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 ht; simp only [NNReal.coe_one] at this; linarith
  refine ⟨x ^ ((q : ℝ)⁻¹), NNReal.rpow_lt_one hx1 (by positivity), ?_⟩
  rw [NNReal.rpow_inv_natCast_pow x hq]; exact htx

theorem exists_radius_gaussNorm_mul_le_mul (h : WeierstrassDivisionData v θ ρ A W) (hS : AlmostIterativeTaylorExpansion v θ ρ A c0) (hDv : IsDivisionData v θ ρ A W) :
    ∃ ρ' ϑ : ℝ≥0, 0 < ρ' ∧ ρ' ≤ ρ ∧ ϑ < 1 ∧ v W < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' W ∧
      ∀ x ∈ A, Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' (W * x) ≤ ϑ * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) := by
  obtain ⟨q, hq, hNq⟩ := exists_gaussNorm_eq_familyCoeff_mul_pow hS hDv
  have hNpos : 0 < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := lt_of_le_of_lt zero_le h.Wlt
  set t := v W / Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W with htdef
  have ht : t < 1 := (div_lt_one hNpos).2 h.Wlt
  obtain ⟨lm, hlm1, hlmt⟩ := exists_lt_one_lt_pow ht hq.ne'
  have hlm0 : 0 < lm := by
    rw [pos_iff_ne_zero]; rintro rfl; rw [zero_pow hq.ne'] at hlmt; exact absurd hlmt (not_lt.2 zero_le)
  have hvW : v W = t * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := by rw [htdef, div_mul_cancel₀ _ hNpos.ne']
  have hconv' : ∀ g ∈ A, ConvergesOnClosedDisc v (lm * ρ) (θ g) := fun g hg =>
    (h.conv g hg).mono (mul_le_of_le_one_left zero_le hlm1.le)
  have hρ' : 0 < lm * ρ := mul_pos hlm0 h.pos
  refine ⟨lm * ρ, max t lm, hρ', mul_le_of_le_one_left zero_le hlm1.le, max_lt ht hlm1, ?_, ?_⟩
  · calc v W = t * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := hvW
      _ < lm ^ q * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := mul_lt_mul_of_pos_right hlmt hNpos
      _ = v (familyCoeff θ q W) * (lm * ρ) ^ q := by rw [hNq, mul_pow]; ring
      _ ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W := gaussNormTerm_le_gaussNorm (f := θ W) (hconv' W h.WA) q
  · have hW' : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W ≤ max t lm * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := by
      refine gaussNorm_le_of_forall_gaussNormTerm_le fun m => ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [gaussNormTerm_map_eq_valuation_familyCoeff, pow_zero, mul_one, h.const, hvW]
        exact mul_le_mul' (le_max_left _ _) le_rfl
      · rw [gaussNormTerm_map_eq_valuation_familyCoeff, mul_pow]
        calc v (familyCoeff θ m W) * (lm ^ m * ρ ^ m) = lm ^ m * (v (familyCoeff θ m W) * ρ ^ m) := by ring
          _ ≤ lm * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := mul_le_mul' (pow_le_of_le_one zero_le hlm1.le hm.ne')
              (gaussNormTerm_le_gaussNorm (f := θ W) (h.conv W h.WA) m)
          _ ≤ max t lm * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W := mul_le_mul' (le_max_right _ _) le_rfl
    intro x hx
    have hWx := A.mul_mem h.WA hx
    have e1 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) (W * x) = Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) x := by
      rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_mul]
      exact gaussNorm_mul (hconv' W h.WA) (hconv' x hx) (by rw [← map_mul]; exact hconv' _ hWx) hρ'
    rw [e1, gaussNorm_mul_of_mem h h.WA hx]
    calc Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) x ≤ (max t lm * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W) * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ x :=
          mul_le_mul' hW' (gaussNorm_le_of_forall_gaussNormTerm_le fun m => (gaussNormTerm_le_of_radius_le (mul_le_of_le_one_left zero_le hlm1.le) m).trans
            (gaussNormTerm_le_gaussNorm (h.conv x hx) m))
      _ = max t lm * (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ W * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ x) := by ring

theorem gaussNorm_le_mul_of_residueSeminorm_eq_zero (h : WeierstrassDivisionData v θ ρ A W) {ρ' ϑ : ℝ≥0} (hρ' : ρ' ≤ ρ) (hϑ1 : ϑ < 1)
    (hWx : ∀ x ∈ A, Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' (W * x) ≤ ϑ * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (W * x)) {g : K} (hg : g ∈ A)
    (hQ : residueSeminorm v θ ρ A W g = 0) : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g ≤ ϑ * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ g := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g := lt_of_le_of_lt zero_le hlt
  have hε : residueSeminorm v θ ρ A W g < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g / 2 := by rw [hQ]; exact half_pos hpos
  obtain ⟨⟨x, hx⟩, hx'⟩ := exists_lt_of_ciInf_lt hε
  simp only at hx'
  have hWxA := A.mul_mem h.WA hx
  have hconv' : ∀ g ∈ A, ConvergesOnClosedDisc v ρ' (θ g) := fun g hg => (h.conv g hg).mono hρ'
  have hsplit : g = (g - W * x) + W * x := by ring
  have h1 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g ≤ max (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' (g - W * x)) (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' (W * x)) := by
    conv_lhs => rw [hsplit]
    rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_add]
    exact gaussNorm_add_le (hconv' _ (A.sub_mem hg hWxA)) (hconv' _ hWxA)
  have h2 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' (g - W * x) ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x) :=
    gaussNorm_le_of_forall_gaussNormTerm_le fun m => (gaussNormTerm_le_of_radius_le hρ' m).trans (gaussNormTerm_le_gaussNorm (h.conv _ (A.sub_mem hg hWxA)) m)
  have h3 : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) ≤ max (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ g) (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)) := by
    have := gaussNorm_add_le_of_mem h hg (A.neg_mem (A.sub_mem hg hWxA))
    rwa [show g + -(g - W * x) = W * x by ring, gaussNorm_neg] at this
  have hhalf : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g / 2 < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g := half_lt_self hpos
  have hA : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' (g - W * x) < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g := lt_of_le_of_lt (h2.trans hx'.le) hhalf
  have hB : ϑ * Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' g := by
    refine lt_of_le_of_lt (mul_le_mul' le_rfl h3) ?_
    rcases le_total (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ g) (Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)) with hc | hc
    · rw [max_eq_right hc]
      exact lt_of_le_of_lt ((mul_le_of_le_one_left zero_le hϑ1.le).trans hx'.le) hhalf
    · rw [max_eq_left hc]; exact hlt
  exact absurd (h1.trans_lt (max_lt hA (lt_of_le_of_lt (hWx x hx) hB))) (lt_irrefl _)

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end WeierstrassDivisionExistence
