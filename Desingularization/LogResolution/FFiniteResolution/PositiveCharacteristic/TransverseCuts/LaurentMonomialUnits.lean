import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ZpowMonomials

section DerivationOfExpansion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  simp only [radicalIn, spanIn, Submodule.span_eq]

theorem range_finAppend {α : Type u} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x; constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a b j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left a b j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right a b j⟩

noncomputable def toFreeCoord {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) :
    LogCoordinates R (spanIn R {1}) where
  r := 0
  c := C.r + C.c
  d := C.d
  e := fun i => i.elim0
  Q := ⊤
  y := Fin.append (fun i => (C.e i : K)) C.y
  W := C.W
  fg := ⟨∅, by
    ext a
    simp only [Finset.coe_empty, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, AddSubmonoid.mem_top,
      iff_true]
    exact Subsingleton.elim _ _⟩
  sat := fun _ _ _ _ => AddSubmonoid.mem_top _
  gen := by
    ext a
    simp only [AddSubgroup.mem_top, iff_true]
    rw [Subsingleton.elim a 0]; exact zero_mem _
  maxl := by
    rw [nonUnitsIn_eq_spanIn_baseUnits_freeParams C hC, range_finAppend]
    congr 1
    ext f
    simp only [Set.mem_union, Set.mem_setOf_eq, AddSubmonoid.mem_top, true_and]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨a, ha, -⟩ | h)
      · exact absurd (Subsingleton.elim a 0) ha
      · exact h
  res := C.res
  dim := by
    have h : 0 + (C.r + C.c) + C.d = C.r + C.c + C.d := by omega
    rw [h]; exact C.dim
  bdry := ⟨0, AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩, by
    rw [radicalIn_spanIn]; simp⟩

theorem toFreeCoord_numMonomials {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) : (toFreeCoord C hC).r = 0 := rfl
theorem toFreeCoord_freeParams {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) :
    (toFreeCoord C hC).y = Fin.append (fun i => (C.e i : K)) C.y := rfl
theorem toFreeCoord_residueBasisLift {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) : (toFreeCoord C hC).W = C.W := rfl

theorem coeff_single_one_mul {σ : Type} (F G : MvPowerSeries σ K) (i : σ) :
    coeff (Finsupp.single i 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

noncomputable def derivationOfExpansion {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (i : σ) :
    Derivation (Desingularization.LogResolution.primeSubfield k) K K where
  toFun f := coeff (Finsupp.single i 1) (τ f)
  map_add' f g := by simp only [map_add]
  map_smul' c f := by
    show coeff (Finsupp.single i 1) (τ (c • f)) = c • coeff (Finsupp.single i 1) (τ f)
    rw [map_smul]
    first
      | rfl
      | exact MvPowerSeries.coeff_smul _ _ _
      | (rw [Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply]; simp [MvPowerSeries.coeff_C_mul])
  map_one_eq_zero' := by
    classical
    simp [coeff_one]
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_single_one_mul, h0, smul_eq_mul]
    ring

theorem derivationOfExpansion_apply {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (i : σ) (f : K) :
    derivationOfExpansion τ h0 i f = coeff (Finsupp.single i 1) (τ f) := rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end DerivationOfExpansion

section TaylorCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def allCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Fin (C.r + C.c + C.d) → K :=
  Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W

def freeChartIndex {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    Fin (C.r + C.c + C.d) → (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) :=
  Fin.append (fun j => Sum.inr (Sum.inl j)) (fun l => Sum.inr (Sum.inr l))

theorem freeChartIndex_injective {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    Function.Injective (freeChartIndex C) := by
  intro a b h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [freeChartIndex, Fin.append_left, Sum.inr.injEq, Sum.inl.injEq] at h
      rw [h]
    | right b => simp [freeChartIndex, Fin.append_left, Fin.append_right] at h
  | right a =>
    induction b using Fin.addCases with
    | left b => simp [freeChartIndex, Fin.append_left, Fin.append_right] at h
    | right b =>
      simp only [freeChartIndex, Fin.append_right, Sum.inr.injEq] at h
      rw [h]

theorem allCoords_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) (m) :
    allCoords C m ∈ R := by
  induction m using Fin.addCases with
  | left j =>
    rw [allCoords, Fin.append_left]
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (baseUnits_mem_nonUnitsIn C hC i).1
    | right l =>
      rw [Fin.append_right]
      exact (freeParams_mem_nonUnitsIn C l).1
  | right l =>
    rw [allCoords, Fin.append_right]
    exact residueBasisLift_mem C l

theorem isTaylorMap_apply_allCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C)
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) K)
    (hT : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsTaylorMap (k := k) (toFreeCoord C hC).e (toFreeCoord C hC).y (toFreeCoord C hC).W 1 τ) (m) :
    τ (allCoords C m) = MvPowerSeries.C (allCoords C m) + X (freeChartIndex C m) := by
  obtain ⟨-, -, hy, hW⟩ := hT
  induction m using Fin.addCases with
  | left j =>
    have h1 := hy j
    simp only [map_one, one_mul] at h1
    simp only [allCoords, freeChartIndex, Fin.append_left]
    exact h1
  | right l =>
    have h1 := hW l
    simp only [map_one, one_mul] at h1
    simp only [allCoords, freeChartIndex, Fin.append_right]
    exact h1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end TaylorCoordinates

section EtaleCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem twistedDerivation_map_one {M : Type u} [CommRing M] [Algebra k M] (σ : K →ₐ[Desingularization.LogResolution.primeSubfield k] M) (δ : K →ₗ[Desingularization.LogResolution.primeSubfield k] M)
    (hδ : ∀ f g, δ (f * g) = σ f * δ g + σ g * δ f) : δ 1 = 0 := by
  have h := hδ 1 1
  simp only [mul_one, map_one, one_mul] at h
  have h2 : δ 1 + δ 1 - δ 1 = δ 1 := by abel
  rw [← h, sub_self] at h2
  exact h2.symm

theorem eq_zero_of_isPGenerating {M : Type u} [CommRing M] (σ : K →+* M) (δ : K → M)
    (hadd : ∀ f g, δ (f + g) = δ f + δ g) (hmul : ∀ f g, δ (f * g) = σ f * δ g + σ g * δ f)
    (A : Subalgebra k K) (S : Set K) (hG : IsPGenerating A S) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (hS : ∀ x ∈ S, δ x = 0) : ∀ f, δ f = 0 := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hG.1
  have hz : δ 0 = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    exact (add_eq_left.1 h.symm)
  have hneg : ∀ g, δ (-g) = -δ g := fun g => by
    have h := hadd g (-g)
    rw [add_neg_cancel, hz] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hd1 : δ 1 = 0 := by
    have h := hmul 1 1
    simp only [mul_one, map_one, one_mul] at h
    have h2 : δ 1 + δ 1 - δ 1 = δ 1 := by abel
    rw [← h, sub_self] at h2
    exact h2.symm
  have hpow : ∀ g (n : ℕ), δ (g ^ (n + 1)) = ((n + 1 : ℕ) : M) * σ g ^ n * δ g := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hmul, ih, map_pow]
      push_cast; ring
  have hpp : ∀ g, δ (g ^ ringExpChar K) = 0 := by
    intro g
    obtain ⟨n, hn⟩ : ∃ n, ringExpChar K = n + 1 := ⟨ringExpChar K - 1, by have := hp.one_lt; omega⟩
    rw [hn, hpow, ← hn]
    have h0 : ((ringExpChar K : ℕ) : M) = 0 := by
      rw [← map_natCast σ, CharP.cast_eq_zero K (ringExpChar K), map_zero]
    rw [h0, zero_mul, zero_mul]
  let T : Subring K :=
    { carrier := {g | δ g = 0}
      mul_mem' := fun {f g} hf hg => by
        show δ (f * g) = 0
        rw [hmul, show δ f = 0 from hf, show δ g = 0 from hg]; ring
      add_mem' := fun {f g} hf hg => by
        show δ (f + g) = 0
        rw [hadd, show δ f = 0 from hf, show δ g = 0 from hg, add_zero]
      one_mem' := hd1
      zero_mem' := hz
      neg_mem' := fun {f} hf => by
        show δ (-f) = 0
        rw [hneg, show δ f = 0 from hf, neg_zero] }
  have hle : Subring.closure ({z | ∃ g ∈ A, z = g ^ ringExpChar K} ∪ S) ≤ T := by
    rw [Subring.closure_le]
    rintro z (⟨g, -, rfl⟩ | hz')
    · exact hpp g
    · exact hS z hz'
  have hA : ∀ a ∈ A, δ a = 0 := fun a ha => hle (hG.2.2 a ha)
  intro f
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac f
  have e1 := hmul (a / b) b
  rw [div_mul_cancel₀ a hb0, hA a ha, hA b hb, mul_zero, zero_add] at e1
  have e2 : σ b⁻¹ * σ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  calc δ (a / b) = (σ b⁻¹ * σ b) * δ (a / b) := by rw [e2, one_mul]
    _ = σ b⁻¹ * (σ b * δ (a / b)) := by ring
    _ = 0 := by rw [← e1, mul_zero]

theorem exists_isEtaleCoordinates_allCoords (hGC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k) {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hR : IsPoint R) (hC : IsSimpleNormalCrossings C) :
    ∃ D : Fin (C.r + C.c + C.d) → Derivation (Desingularization.LogResolution.primeSubfield k) K K, IsEtaleCoordinates R (allCoords C) D := by
  classical
  have hB := subalgebraSpec_properties k
  obtain ⟨A, hA, hRA⟩ := hR
  let π' : IdealSheaf k K := fun R' => spanIn R' {1}
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π' A R hA hRA
    ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 A.one_mem, fun _ _ => rfl⟩ (toFreeCoord C hC)
  have hs0 : s ≠ 0 := hsU.2.1
  have hRA' : R ∈ spec (localizationAway A s) := by
    rw [(hB.away_chart hA hsA hs0).2]; exact ⟨hRA, hsU⟩
  obtain ⟨-, hA'R, hfracR⟩ := hB.spec_iff.1 hRA'
  obtain ⟨hτex, -⟩ := hLogChartTaylorMapExistsUnique K π' (localizationAway A s) _ _ _ _ _ _ _ _ hLC
  obtain ⟨τ₀, hT₀, hcoef⟩ := hτex 1
  let τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) K := τ₀
  have hT : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsTaylorMap (k := k) (toFreeCoord C hC).e (toFreeCoord C hC).y (toFreeCoord C hC).W 1 τ := hT₀
  have h0 : ∀ f, constantCoeff (τ f) = f := hT.1
  have hcA : ∀ f ∈ localizationAway A s, ∀ d, coeff d (τ f) ∈ localizationAway A s :=
    fun f hf d => hcoef (Subalgebra.one_mem _) f hf d
  let D : Fin (C.r + C.c + C.d) → Derivation (Desingularization.LogResolution.primeSubfield k) K K := fun m => derivationOfExpansion τ h0 (freeChartIndex C m)
  have hDt : ∀ l m, D l (allCoords C m) = if l = m then 1 else 0 := by
    intro l m
    show coeff (Finsupp.single (freeChartIndex C l) 1) (τ (allCoords C m)) = _
    rw [isTaylorMap_apply_allCoords C hC τ hT m, map_add, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
    simp only [zero_add, Finsupp.single_left_inj (one_ne_zero' ℕ), (freeChartIndex_injective C).eq_iff]
  refine ⟨D, allCoords_mem C hC, ?_, hDt, ?_⟩
  · intro m g hg
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfracR g hg
    have hb0 : b ≠ 0 := hbU.2.1
    have hDa : D m a ∈ R := hA'R (hcA a ha _)
    have hDb : D m b ∈ R := hA'R (hcA b hb _)
    have e1 := (D m).leibniz (a / b) b
    rw [div_mul_cancel₀ a hb0, smul_eq_mul, smul_eq_mul] at e1
    have hq : D m (a / b) = (D m a - a / b * D m b) * b⁻¹ := by
      rw [e1]; field_simp; ring
    rw [hq]
    exact R.mul_mem (R.sub_mem hDa (R.mul_mem hg hDb)) hbU.2.2
  · intro M _ _ σ δ hδ f
    let δ' : K → M := fun g => δ g - ∑ m, σ (D m g) * δ (allCoords C m)
    suffices hz : ∀ g, δ' g = 0 by exact sub_eq_zero.1 (hz f)
    have hadd : ∀ f g, δ' (f + g) = δ' f + δ' g := by
      intro f g
      simp only [δ', map_add, add_mul, Finset.sum_add_distrib]; abel
    have hmul : ∀ f g, δ' (f * g) = σ f * δ' g + σ g * δ' f := by
      intro f g
      have e1 : ∑ m, σ (D m (f * g)) * δ (allCoords C m) =
          σ f * ∑ m, σ (D m g) * δ (allCoords C m) + σ g * ∑ m, σ (D m f) * δ (allCoords C m) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring
      simp only [δ']
      rw [hδ, e1]; ring
    have hdt : ∀ m, δ' (allCoords C m) = 0 := by
      intro m
      simp only [δ', hDt]
      simp [Finset.sum_ite_eq']
    have hy' : ∀ j : Fin (C.r + C.c), δ' (Fin.append (fun i => (C.e i : K)) C.y j) = 0 := fun j => by
      have h := hdt (Fin.castAdd C.d j)
      rwa [allCoords, Fin.append_left] at h
    have hW' : ∀ l : Fin C.d, δ' (C.W l) = 0 := fun l => by
      have h := hdt (Fin.natAdd (C.r + C.c) l)
      rwa [allCoords, Fin.append_right] at h
    have hd1' : δ' 1 = 0 := by
      have h := hmul 1 1
      simp only [mul_one, map_one, one_mul] at h
      have h2 : δ' 1 + δ' 1 - δ' 1 = δ' 1 := by abel
      rw [← h, sub_self] at h2
      exact h2.symm
    refine eq_zero_of_isPGenerating σ.toRingHom δ' hadd hmul (localizationAway A s) _ hLC.2.2.2.2.1 hLC.1.2.1 ?_
    rintro g ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · haveI : IsEmpty (Fin (toFreeCoord C hC).r) := by rw [toFreeCoord_numMonomials]; infer_instance
      have hm : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial (toFreeCoord C hC).e a = 1 := by simp [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial]
      rw [hm]; exact hd1'
    · exact hy' j
    · exact hW' l

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end EtaleCoordinates

section DerivationsOfSquares

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_mem_nonUnitsIn_of_mem_sq {R : Subalgebra k K} (hN : spanIn R (nonUnitsIn R) = nonUnitsIn R) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K)
    (hD : ∀ g ∈ R, D g ∈ R) {x : K}
    (hx : x ∈ ((Submodule.span R (nonUnitsIn R) * Submodule.span R (nonUnitsIn R) : Submodule R K) : Set K)) :
    D x ∈ nonUnitsIn R := by
  have hN' : ∀ z, z ∈ Submodule.span R (nonUnitsIn R) ↔ z ∈ nonUnitsIn R := fun z => Set.ext_iff.1 hN z
  have hsm : ∀ f ∈ R, ∀ g ∈ nonUnitsIn R, f * g ∈ nonUnitsIn R := by
    intro f hf g hg
    rw [← hN'] at hg ⊢
    have h := Submodule.smul_mem _ (⟨f, hf⟩ : R) hg
    simpa [Subalgebra.smul_def] using h
  refine Submodule.mul_induction_on (C := fun x => D x ∈ nonUnitsIn R) hx ?_ ?_
  · intro f hf g hg
    rw [hN'] at hf hg
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hN']
    refine Submodule.add_mem _ ((hN' _).2 ?_) ((hN' _).2 ?_)
    · rw [mul_comm]
      exact hsm _ (hD g hg.1) _ hf
    · rw [mul_comm]
      exact hsm _ (hD f hf.1) _ hg
  · intro a b ha hb
    rw [map_add, ← hN']
    exact Submodule.add_mem _ ((hN' _).2 ha) ((hN' _).2 hb)

theorem coeffs_mem_nonUnitsIn_of_linearCombination_mem_sq (hGC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k) {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hR : IsPoint R) (hC : IsSimpleNormalCrossings C) (a : Fin C.r → K) (b : Fin C.c → K) (ha : ∀ i, a i ∈ R)
    (hb : ∀ l, b l ∈ R)
    (hx : ∑ i, a i * C.e i + ∑ l, b l * C.y l ∈
      ((Submodule.span R (nonUnitsIn R) * Submodule.span R (nonUnitsIn R) : Submodule R K) : Set K)) :
    (∀ i, a i ∈ nonUnitsIn R) ∧ ∀ l, b l ∈ nonUnitsIn R := by
  have hB := subalgebraSpec_properties k
  have hloc := (hB.pt hR).1
  have hN := hB.nonU_add hloc
  have hN' : ∀ z, z ∈ Submodule.span R (nonUnitsIn R) ↔ z ∈ nonUnitsIn R := fun z => Set.ext_iff.1 hN z
  obtain ⟨D, -, hDR, hDt, -⟩ := exists_isEtaleCoordinates_allCoords hGC hLogChartTaylorMapExistsUnique C hR hC
  let κ : Fin (C.r + C.c + C.d) → K := Fin.append (Fin.append a b) 0
  have hκR : ∀ m, κ m ∈ R := by
    intro m
    induction m using Fin.addCases with
    | left j =>
      simp only [κ, Fin.append_left]
      induction j using Fin.addCases with
      | left i => simp only [Fin.append_left]; exact ha i
      | right l => simp only [Fin.append_right]; exact hb l
    | right l => simp only [κ, Fin.append_right, Pi.zero_apply]; exact R.zero_mem
  have hsum : ∑ i, a i * C.e i + ∑ l, b l * C.y l = ∑ m, κ m * allCoords C m := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp [κ, allCoords, Fin.append_left, Fin.append_right]
  have hsm : ∀ f ∈ R, ∀ g ∈ nonUnitsIn R, f * g ∈ nonUnitsIn R := by
    intro f hf g hg
    rw [← hN'] at hg ⊢
    have h := Submodule.smul_mem _ (⟨f, hf⟩ : R) hg
    simpa [Subalgebra.smul_def] using h
  have key : ∀ l, κ l ∈ nonUnitsIn R := by
    intro l
    have h1 := derivation_mem_nonUnitsIn_of_mem_sq hN (D l) (hDR l) hx
    rw [hsum, map_sum] at h1
    have h2 : ∑ m, D l (κ m * allCoords C m) = κ l + ∑ m, allCoords C m * D l (κ m) := by
      simp only [Derivation.leibniz, smul_eq_mul, hDt, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      try ring
    have h3 : ∑ m, allCoords C m * D l (κ m) ∈ nonUnitsIn R := by
      rw [← hN']
      refine Submodule.sum_mem _ fun m _ => (hN' _).2 ?_
      induction m using Fin.addCases with
      | left j =>
        rw [mul_comm]
        refine hsm _ (hDR l _ (hκR _)) _ ?_
        simp only [allCoords, Fin.append_left]
        induction j using Fin.addCases with
        | left i => simp only [Fin.append_left]; exact baseUnits_mem_nonUnitsIn C hC i
        | right j => simp only [Fin.append_right]; exact freeParams_mem_nonUnitsIn C j
      | right j =>
        simp only [κ, Fin.append_right, Pi.zero_apply, map_zero, mul_zero]
        exact (hN' 0).1 (Submodule.zero_mem _)
    rw [h2] at h1
    have h4 := Submodule.sub_mem _ ((hN' _).2 h1) ((hN' _).2 h3)
    rw [add_sub_cancel_right] at h4
    exact (hN' _).1 h4
  refine ⟨fun i => ?_, fun l => ?_⟩
  · have h := key (Fin.castAdd C.d (Fin.castAdd C.c i))
    simpa [κ, Fin.append_left] using h
  · have h := key (Fin.castAdd C.d (Fin.natAdd C.r l))
    simpa [κ, Fin.append_left, Fin.append_right] using h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end DerivationsOfSquares

section LaurentMonomialUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod_pow_of_nonneg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ (a i).toNat := by
  simp only [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem exists_isUnitIn_div_prod_pow_of_subset_radicalIn (hMonomialDivEqUnitMulMonomial : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hR : IsPoint R) (hC : IsSimpleNormalCrossings C) (m : K) (hm : m ∈ R) (h0 : m ≠ 0) (hπ : πR ⊆ radicalIn R {m}) :
    ∃ a : Fin C.r → ℕ, IsUnitIn R (m / ∏ i, (C.e i : K) ^ a i) := by
  obtain ⟨a, ha, hu⟩ := hMonomialDivEqUnitMulMonomial K (fun _ => πR) R hR C m ⟨hm, h0, hπ⟩
  refine ⟨fun i => (a i).toNat, ?_⟩
  rw [← laurentMonomial_eq_prod_pow_of_nonneg _ _ ((hC a).1 ha)]
  exact hu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end LaurentMonomialUnits
