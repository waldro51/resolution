module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
public import Desingularization.LogResolution.ThickLocalUniformization.SharpFamilyRepresentation
public import Desingularization.LogResolution.ThickLocalUniformization.ThickOfEtaleBallInvariance
public import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFiniteEquivalences

@[expose] public section

section OverPrimeSubfield

open scoped NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]
theorem mem_overPrimeSubfield {L : IntermediateField k Ω} {z : Ω} : z ∈ overPrimeSubfield L ↔ z ∈ L := Iff.rfl
theorem IsImageOf.eq_overPrimeSubfield_fieldRange {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω} (h : IsImageOf P L) : L = overPrimeSubfield P.fieldRange :=
  IntermediateField.ext fun z => (h z).trans (AlgHom.mem_fieldRange (f := P)).symm
theorem isImageField_fieldRange (P : K →ₐ[k] Ω) : IsImageField P P.fieldRange := fun _ => AlgHom.mem_fieldRange
theorem adjoinTuple_overPrimeSubfield (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : adjoinTuple (overPrimeSubfield L) a = overPrimeSubfield (adjoinTuple L a) := by
  apply le_antisymm
  · refine sup_le (fun x hx => (le_sup_left : L ≤ adjoinTuple L a) hx) (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact (le_sup_right : _ ≤ adjoinTuple L a) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  · let M : IntermediateField k Ω := (adjoinTuple (overPrimeSubfield L) a).toSubfield.toIntermediateField fun c =>
      (le_sup_left : overPrimeSubfield L ≤ adjoinTuple (overPrimeSubfield L) a) (L.algebraMap_mem c)
    have : adjoinTuple L a ≤ M := by
      refine sup_le (fun x hx => (le_sup_left : overPrimeSubfield L ≤ adjoinTuple (overPrimeSubfield L) a) hx) (IntermediateField.adjoin_le_iff.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact (le_sup_right : _ ≤ adjoinTuple (overPrimeSubfield L) a) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    exact fun x hx => this hx
theorem isGaussTuple_overPrimeSubfield_iff {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} :
    IsGaussTuple (normValuation Ω) (overPrimeSubfield L).val a r ↔ IsGaussTuple (normValuation Ω) L.val a r := Iff.rfl

theorem norm_eval₂_le_of_coeff_le {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) {σ : Type} (a : σ → Ω) (ha : ∀ i, ‖a i‖ ≤ 1)
    (F : MvPolynomial σ K) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ d, η.v (F.coeff d) ≤ ε) :
    ‖MvPolynomial.eval₂ (P : K →+* Ω) a F‖ ≤ ε := by
  rw [MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)).trans ?_
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)
  · exact (hP.2 _).trans_le (h d)

theorem apply_eq_eval₂_of_approxRepresents {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) {N M : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple (normValuation Ω) P.fieldRange.val a 1) (e : Fin M ↪ Fin N) {τ : K → MvPowerSeries (Fin M) K} {g : Ω ≃+* Ω}
    (hr : ApproxRepresents η P (fun i => a (e i)) τ g) (f : K) (F : MvPolynomial (Fin M) K) (hF : τ f = F) :
    g (P f) = MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) F := by
  classical
  have ha1 : ∀ i, ‖a (e i)‖ ≤ 1 := fun i => (congrArg NNReal.toReal (ha.1 (e i))).le
  refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨N', Q, hQ0, h1, h2⟩ := hr f ε hε
  have h3 : ‖MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) (F * Q - N')‖ ≤ ε :=
    norm_eval₂_le_of_coeff_le hP _ ha1 _ hε.le fun d => by
      have e1 : ((F * Q - N' : MvPolynomial (Fin M) K) : MvPowerSeries (Fin M) K) = τ f * Q - N' := by
        rw [hF, ← MvPolynomial.coe_mul]; exact map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin M) (R := K)) (F * Q) N'
      rw [← MvPolynomial.coeff_coe, e1]; exact h1 d
  have hQ : 1 ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) Q‖ := by
    let ρ : K →+* P.fieldRange := (P : K →+* Ω).codRestrict P.fieldRange.toSubfield fun x => ⟨x, rfl⟩
    have h0 := ha.2 (MvPolynomial.rename e (MvPolynomial.map ρ Q)) 0
    have e0 : AddMonoidAlgebra.coeff (MvPolynomial.rename e (MvPolynomial.map ρ Q)) 0 = 1 := by
      have := MvPolynomial.constantCoeff_rename e (MvPolynomial.map ρ Q)
      rw [MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq] at this
      rw [this, MvPolynomial.coeff_map, hQ0, map_one]
    have e2 : MvPolynomial.eval₂ (P.fieldRange.val : P.fieldRange →+* Ω) a (MvPolynomial.rename e (MvPolynomial.map ρ Q)) =
        MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) Q :=
      (MvPolynomial.eval₂_rename _ _ _ _).trans (MvPolynomial.eval₂_map _ _ _ _)
    rw [e0, e2, map_one, map_one, one_mul, Finset.prod_eq_one fun i _ => by simp] at h0
    exact NNReal.one_le_coe.2 h0
  rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul] at h3
  set q := MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) Q
  set n := MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) N'
  set x := MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) F
  have h4 : ‖(g (P f) - x) * q‖ ≤ ε := by
    rw [show (g (P f) - x) * q = (g (P f) * q - n) + -(x * q - n) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rwa [norm_neg]))
  rw [norm_mul] at h4
  rw [zero_add]
  exact (le_mul_of_one_le_right (norm_nonneg _) hQ).trans h4
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem imageIsThickOfBallInvariant : ImageIsThickOfBallInvariant k := by
  intro K _ _ Ω _ _ _ η P L hP hL hF
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  exact Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.isThickOfInvariantUnderEtaleBall k η P _ hP (isImageField_fieldRange P) hF

theorem embeddingExtendsToGaussExtension_of_isometric (h : IsometricEmbeddingExtendsToGauss k) : EmbeddingExtendsToGaussExtension k := by
  intro K K' _ _ _ _ Ω _ _ _ _ s η η' i v c P L u hP hL hV hG hc hu
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  obtain ⟨P', h1, h2, h3⟩ := h η η' i v c P _ u hP (isImageField_fieldRange P) hV hG hc (isGaussTuple_overPrimeSubfield_iff.1 hu)
  exact ⟨P', h1, fun z => by rw [adjoinTuple_overPrimeSubfield]; exact h2 z, h3⟩

theorem familyGivesAmbientFamily : FamilyGivesAmbientFamily k := by
  intro K _ _ Ω _ _ _ _ N c η P L a R₀ S p e hB hc hP hL hK ha hcen hF
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  have ha' := isGaussTuple_overPrimeSubfield_iff.1 ha
  obtain ⟨g, hiso, hfix, hlink, hrep⟩ := Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.existsIsometricAutomorphismRepresenting k c η P _ a R₀ S p e hB.extS hc hP (isImageField_fieldRange P) ha' hcen hF
  have hh := Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.preservesSharpClosureOfRepresents k η P _ a R₀ S p e g hP (isImageField_fieldRange P) hK ha' hcen hF hiso hfix hlink hrep
  obtain ⟨cc, hcc, hgrp⟩ := Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.satisfiesGroupLawOfRepresents k η P _ a R₀ S p e g hP (isImageField_fieldRange P) ha' hcen hF hrep
  have e1 : (adjoinTuple (overPrimeSubfield P.fieldRange) a).toSubfield = (adjoinTuple P.fieldRange a).toSubfield := by rw [adjoinTuple_overPrimeSubfield]; rfl
  have e2 : groundField k Ω ⊓ (adjoinTuple P.fieldRange a).toSubfield = (algebraMap k Ω).fieldRange :=
    inf_eq_left.2 (by rintro _ ⟨x, rfl⟩; exact (adjoinTuple P.fieldRange a).algebraMap_mem x)
  refine ⟨⟨primeSubfieldAlgEquiv g, hiso, hfix, ?_, ?_⟩, hrep, cc, hcc, fun a' a'' hg Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  · unfold Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver
    rw [e1, e2]; exact hh
  · obtain ⟨ρ, h1, h2⟩ := hlink
    exact ⟨ρ, h1, by rintro _ ⟨x, rfl⟩; exact h2 x⟩
  · obtain ⟨j₁, h1⟩ := h1
    obtain ⟨j₂, h2⟩ := h2
    obtain ⟨j₃, h3⟩ := h3
    exact hgrp a' a'' hg Q₁.toRingHom Q₂.toRingHom Q₃.toRingHom ⟨j₁.toRingEquiv, h1⟩ ⟨j₂.toRingEquiv, h2⟩
      ⟨j₃.toRingEquiv, h3⟩

theorem torusMapsToTorus : TorusMapsToTorus k := by
  intro K _ _ Ω _ _ _ N j η P L a K₀ χ i₀ p e Φ hP hL ha ⟨l, h1, h2⟩ hr
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  have ha' := isGaussTuple_overPrimeSubfield_iff.1 ha
  refine ⟨e l, ?_, fun i' => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    simpa using apply_eq_eval₂_of_approxRepresents hP ha' e hr f (MvPolynomial.C f) (by rw [h1 f hf, MvPolynomial.coe_C])
  · split_ifs with h
    · have := apply_eq_eval₂_of_approxRepresents hP ha' e hr (χ i') (MvPolynomial.C (χ i') * (1 + MvPolynomial.X l))
        (by rw [h2, if_pos h]; simp)
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_one,
        MvPolynomial.eval₂_X] at this
      exact this
    · simpa using apply_eq_eval₂_of_approxRepresents hP ha' e hr (χ i') (MvPolynomial.C (χ i')) (by rw [h2, if_neg h, MvPolynomial.coe_C])
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

end OverPrimeSubfield

open scoped NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]
theorem groundField_frobenius_finite [Desingularization.LogResolution.FFiniteCharPos k] : ∃ _ : ExpChar (groundField k Ω) (ringExpChar Ω), (frobenius (groundField k Ω) (ringExpChar Ω)).Finite := by
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω]
  obtain ⟨hp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hp⟩
  let e : k ≃+* groundField k Ω := (algebraMap k Ω).rangeRestrictFieldEquiv
  haveI : CharP (groundField k Ω) (ringExpChar k) := charP_of_injective_ringHom (f := e.toRingHom) e.injective _
  refine ⟨inferInstance, ?_⟩
  have h : (frobenius k (ringExpChar k)).Finite := (Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite.fFiniteCharPos_iff_isFFinite k (ringExpChar k)).1 inferInstance
  have e2 : frobenius (groundField k Ω) (ringExpChar k) = e.toRingHom.comp ((frobenius k (ringExpChar k)).comp e.symm.toRingHom) :=
    RingHom.ext fun x => by simp [frobenius_def]
  rw [e2]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

theorem normValuation_eq_one_of_mem_groundField {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) : ∀ c ∈ groundField k Ω, c ≠ 0 → normValuation Ω c = 1 := by
  have hle : ∀ x : k, ‖algebraMap k Ω x‖ ≤ 1 := fun x => by rw [← P.commutes, hP.2]; exact η.triv x
  rintro _ ⟨x, rfl⟩ h0
  refine NNReal.eq (le_antisymm (hle x) ?_)
  have := hle x⁻¹
  rw [map_inv₀, norm_inv] at this
  exact (inv_le_one₀ (norm_pos_iff.2 h0)).1 this

theorem isAffineModel_imageSubalgebra [Desingularization.LogResolution.FFiniteCharPos k] {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) {L : IntermediateField (PrimeField Ω) Ω}
    (hL : IsImageOf P L) {A : Subalgebra k K} (hA : A.FG) (hle : ∀ f ∈ A, η.v f ≤ 1) (hfr : IsFractionSubalgebra A) :
    IsAffineModel (groundField k Ω) (normValuation Ω) L (imageSubalgebra P A) := by
  classical
  refine ⟨⟨?_, groundField_frobenius_finite, ?_⟩, ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, A.algebraMap_mem x, P.commutes x⟩
  · obtain ⟨s, rfl⟩ := hA
    refine ⟨s.image P, le_antisymm ?_ (Algebra.adjoin_le ?_)⟩
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem P hx)))
      | algebraMap c => exact Algebra.subset_adjoin (Or.inl ⟨c, (P.commutes c).symm⟩)
      | add x y _ _ hx hy => rw [RingHom.map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [RingHom.map_mul]; exact mul_mem hx hy
    · rintro z (⟨x, rfl⟩ | hz)
      · exact ⟨_, Subalgebra.algebraMap_mem _ x, P.commutes x⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨x, Algebra.subset_adjoin hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact NNReal.coe_le_one.1 ((hP.2 x).trans_le (hle x hx))
  · obtain ⟨x, rfl⟩ := (hL f).1 hf
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
    exact ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, map_div₀ P a b⟩
  · rintro ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
    exact (hL _).2 ⟨a / b, map_div₀ P a b⟩
end

theorem setupImageIsAffineOverGround_of_setupProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (h2 : EssFiniteTypeOfIntermediateField k) (h8 : SetupProperties k) : SetupImageIsAffineOverGround k := by
  classical
  intro K _ _ Ω _ _ _ j K₀ χ η A R₀ Ps P hS hP
  obtain ⟨hK, -, -, -, hle, -⟩ := h8 K₀ χ η A R₀ Ps hS
  have hL : IsImageOf P (adjoinTuple (overPrimeSubfield (K₀.map P)) fun i => P (χ i)) := by
    intro z
    rw [adjoinTuple_overPrimeSubfield, mem_overPrimeSubfield]
    constructor
    · intro hz
      have : adjoinTuple (K₀.map P) (fun i => P (χ i)) ≤ P.fieldRange := by
        refine sup_le ?_ (IntermediateField.adjoin_le_iff.2 ?_)
        · rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
        · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
      exact this hz
    · rintro ⟨f, rfl⟩
      have : IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ) ≤
          (adjoinTuple (K₀.map P) fun i => P (χ i)).comap P := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
        · exact (le_sup_left : K₀.map P ≤ _) ⟨x, x.2, rfl⟩
        · exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      rw [hS.vars.2] at this
      exact this trivial
  refine ⟨hL, ⟨?_, normValuation_eq_one_of_mem_groundField hP, groundField_frobenius_finite, ?_⟩, ?_, isAffineModel_imageSubalgebra hP hL hS.fg hle hS.frac⟩
  · rintro _ ⟨x, rfl⟩
    exact (K₀.map P).algebraMap_mem x
  · obtain ⟨s, hs⟩ := IntermediateField.fg_top_iff.2 (h2 hK K₀)
    refine ⟨s.image fun x : K₀ => P x, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (⟨x, hx⟩ : K₀) ∈ IntermediateField.adjoin k (s : Set K₀) := by rw [hs]; trivial
    have key : ∀ y ∈ IntermediateField.adjoin k (s : Set K₀),
        P y ∈ Subfield.closure ((groundField k Ω : Set Ω) ∪ ↑(s.image fun x : K₀ => P x)) := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy => exact Subfield.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
      | algebraMap c => exact Subfield.subset_closure (Or.inl ⟨c, (P.commutes c).symm⟩)
      | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul]; exact mul_mem hx hy
      | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀]; exact inv_mem hx
    exact key _ hx'
  · let f : K₀.val.fieldRange →+* overPrimeSubfield (K₀.map P) :=
      ((P : K →+* Ω).comp K₀.val.fieldRange.val.toRingHom).codRestrict (overPrimeSubfield (K₀.map P)).toSubfield fun x => by
        obtain ⟨_, y, rfl⟩ := x
        exact ⟨y, y.2, rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, ⟨x, hx⟩, rfl⟩, rfl⟩
    exact AlgebraicIndependent.ringHom_of_comp_eq f (P : K →+* Ω) hS.vars.1 hf P.injective rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
