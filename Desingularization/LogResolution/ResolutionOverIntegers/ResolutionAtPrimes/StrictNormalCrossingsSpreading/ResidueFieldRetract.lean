module

public import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.QuotSMulTopProjective
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

section QuotSMulTopProjectiveDimension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.RegularityOfFiniteProjectiveDimension

universe u

open CategoryTheory IsLocalRing Pointwise

variable {R : Type u} [CommRing R] (x : R)

noncomputable def quotSMulTopMap {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : QuotSMulTop x M →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x N :=
  linearMapOfSurjectiveAlgebraMap (algebraMap_quotient_surjective x) (QuotSMulTop.map x f)

lemma quotSMulTop_map_injective_of_isSMulRegular {K F M : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F]
    [Module R F] [AddCommGroup M] [Module R M] (ι : K →ₗ[R] F) (f : F →ₗ[R] M)
    (hι : Function.Injective ι) (hex : Function.Exact ι f) (hM : IsSMulRegular M x) :
    Function.Injective (QuotSMulTop.map x ι) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists] at hq
  obtain ⟨w, -, hw⟩ := hq
  have h1 : f (ι k) = 0 := hex.apply_apply_eq_zero k
  rw [← hw, map_smul] at h1
  have h2 : f w = 0 := hM (show x • f w = x • 0 by rw [h1, smul_zero])
  obtain ⟨k', rfl⟩ := (hex w).mp h2
  have h3 : k = x • k' := hι (by rw [map_smul, hw])
  rw [Submodule.Quotient.mk_eq_zero, h3]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

variable [IsNoetherianRing R]

theorem hasProjectiveDimensionLT_quotSMulTop (hxR : IsSMulRegular R x) :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], IsSMulRegular M x →
      HasProjectiveDimensionLT (ModuleCat.of R M) n →
        HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ hM h
  match n, ih, h with
  | 0, _, h =>
    have hz : Limits.IsZero (ModuleCat.of R M) :=
      (hasProjectiveDimensionLT_zero_iff_isZero (X := ModuleCat.of R M)).mp h
    have : Subsingleton M := (ModuleCat.isZero_iff_subsingleton).mp hz
    have : Subsingleton (QuotSMulTop x M) := (Submodule.mkQ_surjective _).subsingleton
    exact ProjectiveDimensionOfResidueField.hasProjectiveDimensionLT_of_subsingleton _ 0
  | 1, _, h =>
    have hP : Projective (ModuleCat.of R M) := projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective R M := (IsProjective.iff_projective M).mpr hP
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hfg : ∀ y, quotSMulTopMap x f (quotSMulTopMap x g y) = y := fun y => by
      show QuotSMulTop.map x f (QuotSMulTop.map x g y) = y
      rw [← LinearMap.comp_apply, ← QuotSMulTop.map_comp, hg, QuotSMulTop.map_id]
      rfl
    let ret : Retract (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
        (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (Fin k → R))) :=
      { i := ModuleCat.ofHom (quotSMulTopMap x g)
        r := ModuleCat.ofHom (quotSMulTopMap x f)
        retract := ModuleCat.hom_ext (LinearMap.ext hfg) }
    have := projective_quotSMulTop_fin_pi x k
    exact ret.hasProjectiveDimensionLT 1
  | m + 2, ih, h =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hShortExact := LinearMap.shortExact_shortComplexKer hf
    have hP : Projective (ModuleCat.of R (Fin k → R)) := ProjectiveDimensionOfResidueField.projective_moduleCat_of_projective _
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (m + 1) :=
      (hShortExact.hasProjectiveDimensionLT_X₃_iff m hP).mp h
    have hKreg : IsSMulRegular (LinearMap.ker f) x := by
      intro a b hab
      apply Subtype.ext
      funext i
      have := congrArg (fun z : LinearMap.ker f => (z : Fin k → R) i) hab
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      exact hxR this
    have hKS := ih (m + 1) (by omega) (LinearMap.ker f) hKreg hK
    have hex := LinearMap.exact_subtype_ker_map f
    have hSE' := ProjectiveDimensionOfResidueField.shortExact_of_injective_of_surjective_of_exact (quotSMulTopMap x (LinearMap.ker f).subtype) (quotSMulTopMap x f)
      (quotSMulTop_map_injective_of_isSMulRegular x _ f (LinearMap.ker f).injective_subtype hex hM)
      (QuotSMulTop.map_surjective x hf) (QuotSMulTop.map_exact x hex hf)
    have := projective_quotSMulTop_fin_pi x k
    have h2 : HasProjectiveDimensionLT
        (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (Fin k → R))) (m + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (m + 1 + 1) (by omega)
    exact hSE'.hasProjectiveDimensionLT_X₃ (m + 1) hKS h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.RegularityOfFiniteProjectiveDimension

end QuotSMulTopProjectiveDimension

section ResidueFieldRetract

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.RegularityOfFiniteProjectiveDimension

universe u

open CategoryTheory IsLocalRing Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R] (x : R)

lemma mk_mem_maximalIdeal [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R) {a : R}
    (ha : a ∈ maximalIdeal R) :
    Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ Ideal.span {x})
  have h1 : Ideal.Quotient.mk (Ideal.span {x}) (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
  have h2 : a * b - 1 ∈ maximalIdeal R := by
    have := (Ideal.Quotient.eq_zero_iff_mem).mp h1
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)) this
  have h3 : (1 : R) ∈ maximalIdeal R := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_right b _ ha) h2
    simpa using this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

lemma mem_maximalIdeal_of_mk_mem_maximalIdeal [IsLocalRing (R ⧸ Ideal.span {x})] {a : R}
    (ha : Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (R ⧸ Ideal.span {x})) :
    a ∈ maximalIdeal R := by
  by_contra h
  rw [IsLocalRing.notMem_maximalIdeal] at h
  exact (IsLocalRing.mem_maximalIdeal _).mp ha (h.map _)

noncomputable def residueFieldMapQuotient [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R) :
    ResidueField R →+* ResidueField (R ⧸ Ideal.span {x}) :=
  Ideal.Quotient.lift (maximalIdeal R)
    ((residue (R ⧸ Ideal.span {x})).comp (Ideal.Quotient.mk _)) fun a ha => by
      rw [RingHom.comp_apply, residue_eq_zero_iff]
      exact mk_mem_maximalIdeal x hxm ha

noncomputable def residueFieldLinearMapQuotient [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R) :
    ResidueField R →ₗ[R] ResidueField (R ⧸ Ideal.span {x}) where
  toFun := residueFieldMapQuotient x hxm
  map_add' := map_add _
  map_smul' r a := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
    congr 1

theorem nonempty_retract_residueField_quotSMulTop_maximalIdeal [IsLocalRing (R ⧸ Ideal.span {x})] (hxm : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    Nonempty (Retract (ModuleCat.of (R ⧸ Ideal.span {x}) (ResidueField (R ⧸ Ideal.span {x})))
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (maximalIdeal R)))) := by
  classical
  let S := R ⧸ Ideal.span {x}
  let ξ : maximalIdeal R := ⟨x, hxm⟩
  let q0 : QuotSMulTop x (maximalIdeal R) := Submodule.Quotient.mk ξ
  let iS : S →ₗ[S] QuotSMulTop x (maximalIdeal R) := LinearMap.toSpanSingleton S _ q0
  have hkill : ∀ r : R, r ∈ maximalIdeal R →
      (Submodule.Quotient.mk (r • ξ) : QuotSMulTop x (maximalIdeal R)) = 0 := by
    intro r hr
    rw [Submodule.Quotient.mk_eq_zero]
    have : r • ξ = x • (⟨r, hr⟩ : maximalIdeal R) := Subtype.ext (by simp [ξ, mul_comm])
    rw [this]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hi : maximalIdeal S ≤ LinearMap.ker iS := by
    intro s hs
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hr := mem_maximalIdeal_of_mk_mem_maximalIdeal x hs
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    show algebraMap R S r • q0 = 0
    rw [algebraMap_smul]
    exact hkill r hr
  let i : ResidueField S →ₗ[S] QuotSMulTop x (maximalIdeal R) := (maximalIdeal S).liftQ iS hi
  let v : CotangentSpace R := (maximalIdeal R).toCotangent ξ
  have hv : v ≠ 0 := by
    rw [Ne, Ideal.toCotangent_eq_zero]
    exact hx2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ResidueField R) (CotangentSpace R), f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ResidueField R) v).mp h)
  let φ : Module.Dual (ResidueField R) (CotangentSpace R) := (f v)⁻¹ • f
  have hφ : φ v = 1 := by
    simp only [φ, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  let ψ : maximalIdeal R →ₗ[R] ResidueField S :=
    residueFieldLinearMapQuotient x hxm ∘ₗ (φ.restrictScalars R) ∘ₗ (maximalIdeal R).toCotangent
  have hψ : x • (⊤ : Submodule R (maximalIdeal R)) ≤ LinearMap.ker ψ := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def]
    have : algebraMap R (ResidueField S) x = 0 := by
      rw [IsScalarTower.algebraMap_apply R S]
      have : algebraMap R S x = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self x)
      rw [this, map_zero]
    rw [this, zero_mul]
  let ρ : QuotSMulTop x (maximalIdeal R) →ₗ[S] ResidueField S :=
    linearMapOfSurjectiveAlgebraMap (algebraMap_quotient_surjective x) ((x • (⊤ : Submodule R (maximalIdeal R))).liftQ ψ hψ)
  have hψξ : ψ ξ = 1 := by
    show residueFieldMapQuotient x hxm (φ v) = 1
    rw [hφ, map_one]
  have hret : ∀ t, ρ (i t) = t := by
    intro t
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    show ρ (iS (Ideal.Quotient.mk _ r)) = _
    rw [LinearMap.toSpanSingleton_apply]
    show ρ (algebraMap R S r • q0) = _
    rw [algebraMap_smul]
    show ((x • (⊤ : Submodule R (maximalIdeal R))).liftQ ψ hψ) (r • q0) = _
    rw [map_smul]
    show r • ψ ξ = _
    rw [hψξ, Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply R S]
    rfl
  exact ⟨⟨ModuleCat.ofHom i, ModuleCat.ofHom ρ, ModuleCat.hom_ext (LinearMap.ext hret)⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.RegularityOfFiniteProjectiveDimension

end ResidueFieldRetract
