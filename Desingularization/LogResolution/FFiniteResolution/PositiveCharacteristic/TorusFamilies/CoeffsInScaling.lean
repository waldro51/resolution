module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan

@[expose] public section

section SpanInGenerators

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S :=
  (Submodule.span R S).zero_mem

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_addSubgroup_coe_eq_of_spanIn_eq {R : Subalgebra k K} {I : Set K} (h : spanIn R I = I) :
    ∃ S : AddSubgroup K, (S : Set K) = I :=
  ⟨(Submodule.span R I).toAddSubgroup,
    (show ((Submodule.span R I).toAddSubgroup : Set K) = spanIn R I from rfl).trans h⟩

theorem exists_addSubgroup_coe_eq_subalgebra (R : Subalgebra k K) : ∃ S : AddSubgroup K, (S : Set K) = (R : Set K) :=
  ⟨R.toSubring.toAddSubgroup, rfl⟩

theorem exists_algEquiv_map_C_eq_and_hasCoeffsIn_iff (hS : PowerSeriesHomExtensionLaws k) {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (hm : IsConstantCoeffSection τ) :
    ∃ θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K, (∀ f, θ (C f) = τ f) ∧
      ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → Preserves τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F := by
  obtain ⟨θ, -, -, hC, -, hK⟩ := hS.til τ hm
  refine ⟨θ, hC, ?_⟩
  rintro I ⟨S, rfl⟩ hI F
  exact hK S hI F

theorem mul_mem_spanIn_of_forall_mem {R : Subalgebra k K} {T S : Set K} {b : K} (_hb : b ∈ R)
    (hT : ∀ t ∈ T, b * t ∈ spanIn R S) : ∀ f ∈ spanIn R T, b * f ∈ spanIn R S := by
  intro f hf
  have hle : Submodule.span R T ≤ (Submodule.span R S).comap (LinearMap.mulLeft R b) := by
    rw [Submodule.span_le]
    intro t ht
    exact hT t ht
  exact hle hf

theorem exists_isUnitIn_mul_mem_spanIn_of_subset_spanIn (hB : SubalgebraSpecProperties k) {z ξ : Subalgebra k K} {S I : Set K} (hξ : ξ ∈ spec z) (hzn : IsNoetherianRing z)
    (hI : I ⊆ z) (hIs : spanIn z I = I) (hsub : I ⊆ spanIn ξ S) :
    ∃ b ∈ z, IsUnitIn ξ b ∧ ∀ f ∈ I, b * f ∈ spanIn z S := by
  classical
  have hloc : IsLocalizationOf z ξ := (hB.spec_iff.mp hξ).2
  obtain ⟨T, hTSubIdeal, hTf, hTs⟩ := hB.fin_span hzn hI
  have key : ∀ T' : Finset K, (T' : Set K) ⊆ I → ∃ b ∈ z, IsUnitIn ξ b ∧ ∀ t ∈ T', b * t ∈ spanIn z S := by
    intro T'
    refine Finset.induction_on T' ?_ ?_
    · intro _
      exact ⟨1, z.one_mem, isUnitIn_one ξ, fun t ht => absurd ht (Finset.notMem_empty t)⟩
    · intro a s _ ih hsub'
      obtain ⟨b, hbz, hbU, hb⟩ := ih (fun x hx => hsub' (by simp [hx]))
      have haI : a ∈ I := hsub' (by simp)
      obtain ⟨c, hcz, hcU, hc⟩ := (hB.span_loc hloc).mp (hsub haI)
      refine ⟨c * b, z.mul_mem hcz hbz, isUnitIn_mul hcU hbU, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · rw [mul_comm c b, mul_assoc]
        exact mul_mem_spanIn hbz hc
      · rw [mul_assoc]
        exact mul_mem_spanIn hcz (hb t ht')
  obtain ⟨b, hbz, hbU, hb⟩ := key hTf.toFinset (by rw [Set.Finite.coe_toFinset]; exact hTSubIdeal)
  refine ⟨b, hbz, hbU, ?_⟩
  have := mul_mem_spanIn_of_forall_mem (R := z) (T := T) (S := S) hbz (fun t ht => hb t (hTf.mem_toFinset.mpr ht))
  intro f hf
  apply this
  rw [hTs, hIs]
  exact hf

theorem exists_eq_sum_C_mul_of_hasCoeffsIn_spanIn {σ : Type} {R : Subalgebra k K} (T : Finset K) (P : MvPowerSeries σ K)
    (hP : HasCoeffsIn (spanIn R (T : Set K)) P) :
    ∃ G : K → MvPowerSeries σ K, (∀ t, HasCoeffsIn (R : Set K) (G t)) ∧ P = ∑ t ∈ T, C t * G t := by
  have h : ∀ d, ∃ c : K → R, ∑ t ∈ T, c t • t = coeff d P := fun d => by
    have := hP d
    simp only [spanIn, SetLike.mem_coe] at this
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp this
    exact ⟨c, hc⟩
  choose c hc using h
  obtain ⟨G, hG⟩ : ∃ G : K → MvPowerSeries σ K, ∀ t d, coeff d (G t) = (c d t : K) :=
    ⟨fun t d => (c d t : K), fun t d => rfl⟩
  refine ⟨G, fun t d => by rw [hG]; exact (c d t).2, ?_⟩
  ext d
  rw [map_sum, ← hc d]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_C_mul, hG, Subalgebra.smul_def, smul_eq_mul, mul_comm]

theorem hasCoeffsIn_spanIn_mul {σ : Type} {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (spanIn R S) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (spanIn R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  show _ ∈ Submodule.span R S
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [mul_comm]
  exact mul_mem_spanIn (hG e.2) (hF e.1)

theorem hasCoeffsIn_spanIn_sum {σ : Type} {R : Subalgebra k K} {S : Set K} (T : Finset K) (P : K → MvPowerSeries σ K)
    (hP : ∀ t ∈ T, HasCoeffsIn (spanIn R S) (P t)) : HasCoeffsIn (spanIn R S) (∑ t ∈ T, P t) := by
  intro d
  rw [map_sum]
  show _ ∈ Submodule.span R S
  exact Submodule.sum_mem _ fun t ht => hP t ht d

theorem hasCoeffsIn_C_of_mem {σ : Type} {R : Subalgebra k K} {I : Set K} {f : K} (hIs : spanIn R I = I) (hf : f ∈ I) :
    HasCoeffsIn I (C f : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hf
  · rw [← hIs]
    exact zero_mem_spanIn

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators

end SpanInGenerators

section CoeffsInScaling

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_symm_C_of_mem {σ : Type} (τ : PowerSeriesHom k K σ) (θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → Preserves τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {R : Subalgebra k K} {I : Set K} {f : K} (hIs : spanIn R I = I) (hI : Preserves τ I) (hf : f ∈ I) :
    HasCoeffsIn I (θ.symm (C f)) := by
  refine (hθ I (exists_addSubgroup_coe_eq_of_spanIn_eq hIs) hI _).mp ?_
  rw [θ.apply_symm_apply]
  exact hasCoeffsIn_C_of_mem hIs hf

theorem exists_hasCoeffsIn_mul_C_eq_mul {σ : Type} (τ : PowerSeriesHom k K σ) (θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hθC : ∀ f, θ (C f) = τ f)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → Preserves τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {z : Subalgebra k K} {I : Set K} {b g f : K} (hz : Preserves τ z) (hIs : spanIn z I = I) (hI : Preserves τ I)
    (hbI : ∀ x ∈ I, b * x ∈ spanIn z {g}) (hf : f ∈ I) :
    ∃ F, HasCoeffsIn (z : Set K) F ∧ τ b * C f = τ g * F := by
  set H := θ.symm (C f) with hHdef
  have hH : HasCoeffsIn I H := hasCoeffsIn_symm_C_of_mem τ θ hθ hIs hI hf
  have h : ∀ d, ∃ c ∈ z, b * coeff d H = g * c := fun d => by
    have := hbI _ (hH d)
    simp only [spanIn, SetLike.mem_coe] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨a, a.2, by rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  choose c hcz hc using h
  obtain ⟨F', hF'⟩ : ∃ F' : MvPowerSeries σ K, ∀ d, coeff d F' = c d := ⟨fun d => c d, fun d => rfl⟩
  refine ⟨θ F', (hθ (z : Set K) (exists_addSubgroup_coe_eq_subalgebra z) hz _).mpr fun d => by rw [hF']; exact hcz d, ?_⟩
  have hmul : C b * H = C g * F' := by
    ext d; rw [coeff_C_mul, coeff_C_mul, hc, hF']
  calc τ b * C f = θ (C b) * θ H := by rw [hθC, hHdef, θ.apply_symm_apply]
    _ = θ (C b * H) := (map_mul θ _ _).symm
    _ = θ (C g * F') := by rw [hmul]
    _ = τ g * θ F' := by rw [map_mul, hθC]

theorem isUnit_apply_of_ne_zero {σ : Type} (τ : PowerSeriesHom k K σ) (hm : IsConstantCoeffSection τ) {g : K} (hg : g ≠ 0) : IsUnit (τ g) := by
  have h0 : constantCoeff (τ g) ≠ 0 := by rw [hm g]; exact hg
  have h1 := MvPowerSeries.mul_inv_cancel _ h0
  exact ⟨⟨τ g, (τ g)⁻¹, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators

end CoeffsInScaling
