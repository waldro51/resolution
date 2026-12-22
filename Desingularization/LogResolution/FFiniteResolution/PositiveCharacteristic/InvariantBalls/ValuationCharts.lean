module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ChartsAlongAxes
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AmbientFieldLargeResidue
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HahnFieldEmbedding
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PerfectPrimeField
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroundField
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageCharts
public import Mathlib.FieldTheory.FinTrdeg
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SeminormPointLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties

@[expose] public section

section HahnFieldAmbient

open Cardinal
open scoped NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
universe u

theorem existsUniversalAmbientFieldLargeResidue_of_hahnField (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hHahnFieldLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) : ExistsUniversalAmbientFieldLargeResidue k := by
  intro hExistsStableTranslationChart c
  obtain ⟨κ, _, _, _, hκ, hc, hemb⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.existsHahnFieldRealizingValuations k c
  obtain ⟨hp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hp⟩
  haveI : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) (ringExpChar k) :=
    charP_of_injective_algebraMap (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).injective _
  haveI : CharP (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) (ringExpChar k) := inferInstance
  let f : κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ := algebraMap κ (Desingularization.AbsorbingWords.RealHahnSeries κ)
  let φ : PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ) →+* κ := f.rangeRestrictFieldEquiv.symm.toRingHom.comp
    (Subfield.inclusion (bot_le : (⊥ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) ≤ f.fieldRange))
  have hφ : ∀ x, f (φ x) = x := fun x =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply (Subfield.inclusion bot_le x))
  letI : Algebra (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) κ := φ.toAlgebra
  haveI : Desingularization.LogResolution.IsPerfectPrimeField (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isPerfectPrimeField_bot (Desingularization.AbsorbingWords.RealHahnSeries κ) (ringExpChar k)
  have hT := hExistsStableTranslationChart (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) κ (ringExpChar k) hκ
  have hB' := (hHahnFieldLargeComplete (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) κ (ringExpChar k) hκ).1
  have hc' : #κ ≤ #(IsLocalRing.ResidueField (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)).valuationSubring) :=
    mk_le_of_injective ((IsLocalRing.residue _).comp (f.codRestrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)).valuationSubring fun a =>
      (NNReal.coe_le_one.1 (((congrArg norm (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C (k := κ) a)).trans_le (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _))) :
        normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (f a) ≤ 1))).injective
  have hG := fun L hL n r hr => Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_gauss_valuation_le (k := PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) hκ L hL n r hr
  have hB : @IsLargeHahnFieldOfCard (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ _ (Desingularization.AbsorbingWords.instAlgebraRealHahnSeries (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ))) #κ :=
    @IsLargeHahnFieldOfCard.mk _ _ _ _ _ (Desingularization.AbsorbingWords.instAlgebraRealHahnSeries (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ))) _
      (fun L hL σ hσ => Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_ringEquiv_extend_isometry hκ L hL σ hσ) hG
  have e : Desingularization.AbsorbingWords.instAlgebraRealHahnSeries (κ := κ) (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) =
      (inferInstance : Algebra (⊥ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.RealHahnSeries κ)) :=
    Algebra.algebra_ext _ _ fun x =>
      (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C x).trans (((Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C (k := κ) (φ x)).symm).trans (hφ x))
  beta_reduce at hT hB'
  rw [e] at hT hB hB'
  exact ⟨Desingularization.AbsorbingWords.RealHahnSeries κ, inferInstance, inferInstance, Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ),
    Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ, inferInstance, #κ, hc, hemb, hB, hB', hc', hT⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

end HahnFieldAmbient

section IsometricGaussExtension

section FullSupportNorm

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_zero (η : SeminormPoint k K) : η.v 0 = 0 := by
  have h := η.supp 0 (zero_mem _)
  exact h.2 (fun hu => hu.2.1 rfl)

theorem toFun_mul_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) (x y : K) : η.v (x * y) = η.v x * η.v y :=
  η.mul x (by simp [hR]) y (by simp [hR])

theorem toFun_prod_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) {ι : Type*} (t : Finset ι) (f : ι → K) :
    η.v (∏ x ∈ t, f x) = ∏ x ∈ t, η.v (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using η.one
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul_of_support_eq_top η hR, ih]

theorem toFun_pow_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) (x : K) (n : ℕ) : η.v (x ^ n) = η.v x ^ n := by
  induction n with
  | zero => simpa using η.one
  | succ n ih => rw [pow_succ, toFun_mul_of_support_eq_top η hR, ih, pow_succ]

theorem exists_toFun_sum_le_of_support_eq_top (η : SeminormPoint k K) (hR : η.R = ⊤) {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → K) :
    ∃ j ∈ t, η.v (∑ x ∈ t, f x) ≤ η.v (f j) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp⟩
  | cons a t ha hs ih =>
    obtain ⟨j, hj, hle⟩ := ih
    rw [Finset.sum_cons]
    have hadd := η.add (f a) (by simp [hR]) (∑ x ∈ t, f x) (by simp [hR])
    rcases le_total (η.v (f a)) (η.v (∑ x ∈ t, f x)) with h | h
    · exact ⟨j, Finset.mem_cons.2 (Or.inr hj), hadd.trans (max_le (h.trans hle) hle)⟩
    · exact ⟨a, Finset.mem_cons_self a t, hadd.trans (max_le le_rfl h)⟩

end

theorem exists_ringHom_comp_eq_of_forall_eq_div {A F Ω : Type*} [CommRing A] [IsDomain A] [Field F] [Field Ω] (ψ : A →+* F) (φ : A →+* Ω)
    (hψ : Function.Injective ψ) (hφ : Function.Injective φ) (hs : ∀ z, ∃ p q, z = ψ p / ψ q) :
    ∃ G : F →+* Ω, ∀ p, G (ψ p) = φ p := by
  let _ : Algebra A F := ψ.toAlgebra
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hψ
  have : IsFractionRing A F := IsFractionRing.of_field A F hs
  exact ⟨IsFractionRing.lift hφ, fun p => IsFractionRing.lift_algebraMap hφ p⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms

end FullSupportNorm

section PureTranscendentalEvaluation

open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem radiusPow_eq_prod (c : Fin s → ℝ) (d : Fin s →₀ ℕ) : radiusPow c d = ∏ a, c a ^ d a := by
  unfold radiusPow
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem eval₂Hom_injective_of_isPureTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) :
    Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let iF : K →+* i.fieldRange := (i : K →+* K').codRestrict i.fieldRange (fun f => ⟨f, rfl⟩)
  have hcomp : (algebraMap i.fieldRange K').comp iF = (i : K →+* K') := RingHom.ext fun _ => rfl
  have hA : Function.Injective (MvPolynomial.aeval v : MvPolynomial (Fin s) i.fieldRange →ₐ[i.fieldRange] K') :=
    algebraicIndependent_iff_injective_aeval.1 hV.1
  have hM : Function.Injective (MvPolynomial.map iF : MvPolynomial (Fin s) K → _) :=
    MvPolynomial.map_injective _ iF.injective
  intro p q hpq
  apply hM
  apply hA
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
  simpa using hpq

theorem eval₂_mem_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} {S : Set K'} (hi : ∀ f, i f ∈ S) (hv : ∀ a, v a ∈ S)
    (p : MvPolynomial (Fin s) K) : MvPolynomial.eval₂ (i : K →+* K') v p ∈ Algebra.adjoin k S := by
  induction p using MvPolynomial.induction_on with
  | C f => simpa using Algebra.subset_adjoin (hi f)
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (Algebra.subset_adjoin (hv a))

theorem exists_eq_eval₂_div_of_isPureTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) (z : K') :
    ∃ p q : MvPolynomial (Fin s) K, z = MvPolynomial.eval₂ (i : K →+* K') v p / MvPolynomial.eval₂ (i : K →+* K') v q := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  have key : ∀ x ∈ Algebra.adjoin k (Set.range i ∪ Set.range v), ∃ p : MvPolynomial (Fin s) K,
      MvPolynomial.eval₂ (i : K →+* K') v p = x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C f, by simp⟩
      · exact ⟨MvPolynomial.X a, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p * q, by simp⟩
  obtain ⟨p, rfl⟩ := key r hr
  obtain ⟨q, rfl⟩ := key t ht
  exact ⟨p, q, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms

end PureTranscendentalEvaluation

section GaussTuple

open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_isGaussTuple {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (a : Fin s) : ‖u a‖ = c a := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 a)
  simpa [Real.coe_toNNReal _ (hc a).le] using h

theorem le_norm_eval₂_of_isGaussTuple {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hL : IsImageField P L) (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (p : MvPolynomial (Fin s) K)
    (d : Fin s →₀ ℕ) : ‖P (p.coeff d)‖ * ∏ a, c a ^ d a ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ := by
  let PL : K →+* L := (P : K →+* Ω).codRestrict L (fun f => (hL _).2 ⟨f, rfl⟩)
  have h := hG.2 (MvPolynomial.map PL p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hcomp : ((L.val : L →ₐ[k] Ω) : L →+* Ω).comp PL = (P : K →+* Ω) := RingHom.ext fun _ => rfl
  rw [hcomp] at h
  have h2 := NNReal.coe_le_coe.2 h
  simpa [Real.coe_toNNReal _ (hc _).le, PL] using h2

theorem exists_norm_eval₂_le_of_isGaussTuple {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} {c : Fin s → ℝ} (hc : ∀ a, 0 < c a)
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) {p : MvPolynomial (Fin s) K} (hp : p ≠ 0) :
    ∃ d ∈ p.support, ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ ≤ ‖P (p.coeff d)‖ * ∏ a, c a ^ d a := by
  have hne : p.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  rw [MvPolynomial.eval₂_eq']
  obtain ⟨d, hd, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun d => (P : K →+* Ω) (p.coeff d) * ∏ a, u a ^ d a)
  refine ⟨d, hd, hle.trans (le_of_eq ?_)⟩
  simp [norm_prod, norm_pow, norm_eq_of_isGaussTuple hc hG]

theorem le_toFun_eval₂_of_isGaussExtension {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hR : η.R = ⊤) (hE : IsGaussExtension i v c η η') (p : MvPolynomial (Fin s) K) (d : Fin s →₀ ℕ) :
    η.v (p.coeff d) * ∏ a, c a ^ d a ≤ η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
  have h := hE.2.2.2 p (fun d => by simp [hR]) d
  rwa [radiusPow_eq_prod] at h

theorem exists_toFun_eval₂_le_of_isGaussExtension {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hR' : η'.R = ⊤) (hE : IsGaussExtension i v c η η') {p : MvPolynomial (Fin s) K} (hp : p ≠ 0) :
    ∃ d ∈ p.support, η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) ≤ η.v (p.coeff d) * ∏ a, c a ^ d a := by
  have hne : p.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  rw [MvPolynomial.eval₂_eq']
  obtain ⟨d, hd, hle⟩ := exists_toFun_sum_le_of_support_eq_top η' hR' hne (fun d => (i : K →+* K') (p.coeff d) * ∏ a, v a ^ d a)
  refine ⟨d, hd, hle.trans (le_of_eq ?_)⟩
  rw [toFun_mul_of_support_eq_top η' hR', toFun_prod_of_support_eq_top η' hR']
  simp only [toFun_pow_of_support_eq_top η' hR', hE.2.2.1]
  rw [hE.1.2]
  rfl

theorem norm_eval₂_eq_toFun_eval₂ {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {u : Fin s → Ω} (hc : ∀ a, 0 < c a)
    (hP : IsIsometricEmbedding η P) (hR' : η'.R = ⊤) (hL : IsImageField P L) (hE : IsGaussExtension i v c η η')
    (hG : IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal)) (p : MvPolynomial (Fin s) K) :
    ‖MvPolynomial.eval₂ (P : K →+* Ω) u p‖ = η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [toFun_zero]
  apply le_antisymm
  · obtain ⟨d, -, h⟩ := exists_norm_eval₂_le_of_isGaussTuple (P := P) hc hG hp
    refine h.trans ?_
    rw [hP.2]
    exact le_toFun_eval₂_of_isGaussExtension hP.1 hE p d
  · obtain ⟨d, -, h⟩ := exists_toFun_eval₂_le_of_isGaussExtension hR' hE hp
    refine h.trans ?_
    rw [← hP.2]
    exact le_norm_eval₂_of_isGaussTuple hc hL hG p d

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms

end GaussTuple

section IsometricGaussExtension

open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isometricEmbeddingExtendsToGauss : IsometricEmbeddingExtendsToGauss k := by
  intro K K' _ _ _ _ Ω _ _ _ _ s η η' i v c P L u hP hL hV hE hc hG
  have hφ : Function.Injective (MvPolynomial.eval₂Hom (P : K →+* Ω) u) := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    by_contra hp
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hp
    have h := le_norm_eval₂_of_isGaussTuple hc hL hG p d
    have hpos : 0 < ‖P (p.coeff d)‖ * ∏ a, c a ^ d a :=
      mul_pos (norm_pos_iff.2 ((map_ne_zero P).2 hd)) (Finset.prod_pos fun a _ => pow_pos (hc a) _)
    have h0 : MvPolynomial.eval₂ (P : K →+* Ω) u p = 0 := hp0
    rw [h0, norm_zero] at h
    linarith
  have hA : ∀ r : MvPolynomial (Fin s) K, MvPolynomial.eval₂ (i : K →+* K') v r ∈ η'.R := fun r =>
    hE.2.1.1 (eval₂_mem_adjoin (S := i '' (η.R : Set K) ∪ Set.range v)
      (fun f => Or.inl ⟨f, by simp [hP.1], rfl⟩) (fun a => Or.inr ⟨a, rfl⟩) r)
  have hR' : η'.R = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, rfl⟩ := exists_eq_eval₂_div_of_isPureTranscendentalBy hV z
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hq
    have hpos : 0 < η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      refine lt_of_lt_of_le (mul_pos ?_ (Finset.prod_pos fun a _ => pow_pos (hc a) _)) (le_toFun_eval₂_of_isGaussExtension hP.1 hE q d)
      rw [← hP.2]
      exact norm_pos_iff.2 ((map_ne_zero P).2 hd)
    have hU : IsUnitIn η'.R (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      by_contra h
      exact hpos.ne' ((η'.supp _ (hA q)).2 h)
    rw [div_eq_mul_inv]
    exact mul_mem (hA p) hU.2.2
  obtain ⟨G, hGψ⟩ := exists_ringHom_comp_eq_of_forall_eq_div (MvPolynomial.eval₂Hom (i : K →+* K') v)
    (MvPolynomial.eval₂Hom (P : K →+* Ω) u) (eval₂Hom_injective_of_isPureTranscendentalBy hV) hφ (exists_eq_eval₂_div_of_isPureTranscendentalBy hV)
  have hG' : ∀ p, G (MvPolynomial.eval₂ (i : K →+* K') v p) = MvPolynomial.eval₂ (P : K →+* Ω) u p := hGψ
  have hk : ∀ x : k, G (algebraMap k K' x) = algebraMap k Ω x := by
    intro x
    have h1 : algebraMap k K' x = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.C (algebraMap k K x)) := by
      simp
    rw [h1, hG']
    simp
  let P' : K' →ₐ[k] Ω := { G with commutes' := hk }
  have hPi : ∀ f, P' (i f) = P f := fun f => by
    have h1 : i f = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.C f) := by simp
    show G (i f) = P f
    rw [h1, hG']
    simp
  have hPv : ∀ a, P' (v a) = u a := fun a => by
    have h1 : v a = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.X a) := by simp
    show G (v a) = u a
    rw [h1, hG']
    simp
  refine ⟨P', ⟨hR', ?_⟩, ?_, hPi, hPv⟩
  · intro z
    obtain ⟨p, q, rfl⟩ := exists_eq_eval₂_div_of_isPureTranscendentalBy hV z
    show ‖G _‖ = _
    rw [map_div₀, hG', hG', norm_div]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [toFun_zero]
    have hq' : MvPolynomial.eval₂ (i : K →+* K') v q ≠ 0 := by
      have := (map_ne_zero_iff _ (eval₂Hom_injective_of_isPureTranscendentalBy hV)).2 hq
      simpa using this
    have hφq : MvPolynomial.eval₂ (P : K →+* Ω) u q ≠ 0 := by
      have := (map_ne_zero_iff _ hφ).2 hq
      simpa using this
    have hmul : η'.v (MvPolynomial.eval₂ (i : K →+* K') v p / MvPolynomial.eval₂ (i : K →+* K') v q) *
        η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) = η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
      rw [← toFun_mul_of_support_eq_top η' hR', div_mul_cancel₀ _ hq']
    have hqpos : 0 < η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      rw [← norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG q]
      exact norm_pos_iff.2 hφq
    rw [norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG p, norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG q, eq_comm, eq_div_iff hqpos.ne']
    exact hmul
  · intro z
    constructor
    · intro hz
      have hle : adjoinTuple L u ≤ P'.fieldRange := by
        refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
        · obtain ⟨f, rfl⟩ := (hL x).1 hx
          exact AlgHom.mem_fieldRange.2 ⟨i f, hPi f⟩
        · rintro _ ⟨a, rfl⟩
          exact AlgHom.mem_fieldRange.2 ⟨v a, hPv a⟩
      exact AlgHom.mem_fieldRange.1 (hle hz)
    · rintro ⟨f, rfl⟩
      have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ (adjoinTuple L u).comap P' := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
        · show P' (i f) ∈ adjoinTuple L u
          rw [hPi]
          exact (le_sup_left : L ≤ adjoinTuple L u) ((hL _).2 ⟨f, rfl⟩)
        · show P' (v a) ∈ adjoinTuple L u
          rw [hPv]
          exact (le_sup_right : IntermediateField.adjoin k (Set.range u) ≤ adjoinTuple L u)
            (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      rw [hV.2] at hle
      exact hle IntermediateField.mem_top

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end IsometricGaussExtension

end IsometricGaussExtension

section IntermediateFieldFG

section AdjoinCoefficients

open MvPolynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialCoordinates
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_aeval_eq_of_mem_adjoin {E : IntermediateField k K} {σ : Type*} (y : σ → K) {z : K}
    (hz : z ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y)) : ∃ Q : MvPolynomial σ E, aeval y Q = z := by
  have : Algebra.adjoin k ((E : Set K) ∪ Set.range y) ≤ ((aeval (R := E) y).restrictScalars k).range := by
    rw [Algebra.adjoin_le_iff]
    rintro w (hw | ⟨i, rfl⟩)
    · exact ⟨C ⟨w, hw⟩, by simp⟩
    · exact ⟨X i, by simp⟩
  obtain ⟨Q, hQ⟩ := this hz
  exact ⟨Q, hQ⟩

theorem coeff_eq_zero_of_mem_algebraAdjoin {A E : IntermediateField k K} (hEA : E ≤ A) {σ : Type*} {y : σ → K}
    (hy : AlgebraicIndependent A y) {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ∈ A)
    (hli : ∀ c : ι → K, (∀ i, c i ∈ E) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (c : ι → K) (hc : ∀ i, c i ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y)) (h0 : ∑ i, c i * a i = 0) :
    ∀ i, c i = 0 := by
  choose Q hQ using fun i => exists_aeval_eq_of_mem_adjoin y (hc i)
  let ι' : E →+* A := (IntermediateField.inclusion hEA).toRingHom
  set R : MvPolynomial σ A := ∑ i, C ⟨a i, ha i⟩ * map ι' (Q i) with hRdef
  have hcomp : (algebraMap A K).comp ι' = algebraMap E K := by ext; rfl
  have hR : aeval y R = 0 := by
    rw [← h0, hRdef, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_def, eval₂_map, hcomp, ← aeval_def, hQ, mul_comm]
    rfl
  have hR0 : R = 0 := (injective_iff_map_eq_zero _).1 hy R hR
  have hcoef : ∀ m i, (((Q i).coeff m : E) : K) = 0 := by
    intro m
    apply hli (fun i => (((Q i).coeff m : E) : K)) (fun i => ((Q i).coeff m).2)
    have := congrArg (fun P => ((P.coeff m : A) : K)) hR0
    simp only [hRdef, coeff_sum, coeff_C_mul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      IntermediateField.coe_sum,
      IntermediateField.coe_mul, IntermediateField.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  intro i
  have : Q i = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact_mod_cast hcoef m i
  rw [← hQ i, this, map_zero]

theorem exists_eq_div_of_mem_adjoin {S : Set K} {z : K} (hz : z ∈ IntermediateField.adjoin k S) :
    ∃ r ∈ Algebra.adjoin k S, ∃ q ∈ Algebra.adjoin k S, q ≠ 0 ∧ z = r / q := by
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases h : q = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨r, hr, q, hq, h, rfl⟩

theorem coeff_eq_zero_of_mem_fieldAdjoin {A E : IntermediateField k K} (hEA : E ≤ A) {σ : Type*} {y : σ → K}
    (hy : AlgebraicIndependent A y) {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ∈ A)
    (hli : ∀ c : ι → K, (∀ i, c i ∈ E) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (c : ι → K) (hc : ∀ i, c i ∈ IntermediateField.adjoin k ((E : Set K) ∪ Set.range y))
    (h0 : ∑ i, c i * a i = 0) : ∀ i, c i = 0 := by
  classical
  choose r hr q hq hq0 hcq using fun i => exists_eq_div_of_mem_adjoin (hc i)
  have hD : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hq0 i
  have hmem : ∀ i, c i * ∏ j, q j ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y) := by
    intro i
    have : c i * ∏ j, q j = r i * ∏ j ∈ Finset.univ.erase i, q j := by
      rw [hcq i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      field_simp [hq0 i]
    rw [this]
    exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hq j)
  have h0' : ∑ i, c i * (∏ j, q j) * a i = 0 := by
    calc ∑ i, c i * (∏ j, q j) * a i = (∏ j, q j) * ∑ i, c i * a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  have := coeff_eq_zero_of_mem_algebraAdjoin hEA hy ha hli (fun i => c i * ∏ j, q j) hmem h0'
  intro i
  exact (mul_eq_zero.1 (this i)).resolve_right hD

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialCoordinates

end AdjoinCoefficients

section IntermediateFieldFG

open MvPolynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialCoordinates
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem intermediateField_fg [Algebra.EssFiniteType k K] (K₀ : IntermediateField k K) : K₀.FG := by
  classical
  obtain ⟨sx, hx⟩ := exists_isTranscendenceBasis k K₀
  obtain ⟨sy, hy⟩ := exists_isTranscendenceBasis K₀ K
  have hu := hx.sumElim_comp hy
  have hfin : Finite (sy ⊕ sx) := finite_of_isTranscendenceBasis hu
  have hfx : Finite sx := Finite.of_injective (Sum.inr : sx → sy ⊕ sx) Sum.inr_injective
  set u := Sum.elim ((↑) : sy → K) (algebraMap K₀ K ∘ ((↑) : sx → K₀)) with hudef
  set L := IntermediateField.adjoin k (Set.range u) with hLdef
  have halg : Algebra.IsAlgebraic L K := hu.isAlgebraic_field
  have hess : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have hfinL : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  set xs : sx → K := fun i => ((i : K₀) : K) with hxs
  set E := IntermediateField.adjoin k (Set.range xs) with hEdef
  have hEK : E ≤ K₀ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact (i : K₀).2)
  have hLE : L ≤ IntermediateField.adjoin k ((E : Set K) ∪ Set.range ((↑) : sy → K)) := by
    rw [hLdef, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i | i, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  let K₀' := IntermediateField.extendScalars hEK
  have hrank : Module.rank E K₀' ≤ Module.finrank L K := by
    apply rank_le
    intro s hs
    have hli : ∀ c : s → K, (∀ i, c i ∈ E) → ∑ i, c i * ((i : K₀') : K) = 0 → ∀ i, c i = 0 := by
      intro c hc h0
      have := Fintype.linearIndependent_iff.1 hs (fun i => ⟨c i, hc i⟩) (Subtype.ext (by
        simpa [Algebra.smul_def] using h0))
      intro i; exact congrArg Subtype.val (this i)
    have hLI : LinearIndependent L (fun i : s => ((i : K₀') : K)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      apply Subtype.ext
      exact coeff_eq_zero_of_mem_fieldAdjoin (ι := s) (a := fun i : s => ((i : K₀') : K)) hEK hy.1 (fun i => (i : K₀').2) hli (fun i => (g i : K)) (fun i => hLE (g i).2)
        (by simpa [Algebra.smul_def] using hg) i
    simpa using hLI.fintype_card_le_finrank
  have hfd : Module.Finite E K₀' :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := E) (M := K₀')
  have hxf : (Set.range xs).Finite := Set.finite_range xs
  refine ⟨hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)), le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨w, -, rfl⟩
    · exact (i : K₀).2
    · exact w.2
  · intro z hz
    have hET : E ≤ IntermediateField.adjoin k ((hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)) : Finset K) : Set K) := by
      show IntermediateField.adjoin k (Set.range xs) ≤ _
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl hw
    have hmem : (⟨z, hz⟩ : K₀') ∈ Submodule.span E (S : Set K₀') := by rw [hS]; exact Submodule.mem_top
    suffices key : ∀ w : K₀', w ∈ Submodule.span E (S : Set K₀') →
        (w : K) ∈ IntermediateField.adjoin k ((hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)) : Finset K) : Set K) from
      key _ hmem
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      exact Or.inr ⟨w, hw, rfl⟩
    | zero => exact zero_mem _
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul e w _ h =>
      rw [IntermediateField.coe_smul, Algebra.smul_def]
      exact mul_mem (hET e.2) h

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialCoordinates

end IntermediateFieldFG

end IntermediateFieldFG

section ImageChartCorrespondence

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem pointIsValuation : PointIsValuation k := by
  intro K _ _ η hR
  have hmem : ∀ x, x ∈ η.R := fun x => hR ▸ Algebra.mem_top
  refine ⟨{ toFun := fun f => (η.v f).toNNReal
            map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    fun f => Real.coe_toNNReal _ (η.nonneg f), ?_⟩
  · show (η.v 0).toNNReal = 0
    rw [(η.supp 0 (hmem 0)).2 (fun h => h.2.1 rfl)]; simp
  · show (η.v 1).toNNReal = 1
    rw [η.one]; simp
  · intro x y
    show (η.v (x * y)).toNNReal = (η.v x).toNNReal * (η.v y).toNNReal
    rw [η.mul x (hmem x) y (hmem y), Real.toNNReal_mul (η.nonneg x)]
  · intro x y
    show (η.v (x + y)).toNNReal ≤ max (η.v x).toNNReal (η.v y).toNNReal
    exact (Real.toNNReal_le_toNNReal (η.add x (hmem x) y (hmem y))).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le
  · intro c hc
    show (η.v (algebraMap k K c)).toNNReal = 1
    have h1 := η.triv c
    have h2 := η.triv c⁻¹
    have hm : η.v (algebraMap k K c) * η.v (algebraMap k K c⁻¹) = 1 := by
      rw [← η.mul _ (hmem _) _ (hmem _), ← map_mul, mul_inv_cancel₀ hc, map_one, η.one]
    have h0 := η.nonneg (algebraMap k K c)
    have h0' := η.nonneg (algebraMap k K c⁻¹)
    have : η.v (algebraMap k K c) = 1 := le_antisymm h1 (by nlinarith)
    rw [this]; simp

theorem essFiniteTypeOfIntermediateField : EssFiniteTypeOfIntermediateField k := by
  intro K _ _ hK K₀
  have := hK
  exact IntermediateField.essFiniteType_iff.2 (MonomialCoordinates.intermediateField_fg K₀)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end ImageChartCorrespondence

section AmbientSetupProperties

section CenterLocalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CenterLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem essFiniteType_of_fg_of_isFractionSubalgebra {A : Subalgebra k K} (hfg : A.FG) (hfr : IsFractionSubalgebra A) : Algebra.EssFiniteType k K := by
  obtain ⟨s, hs⟩ := hfg
  rw [Algebra.essFiniteType_iff]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  rw [hs]
  refine ⟨b, hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rwa [div_mul_cancel₀ a hb0]

theorem mem_support_of_eq_top {η : SeminormPoint k K} (hR : η.R = ⊤) (x : K) : x ∈ η.R := hR ▸ Algebra.mem_top

theorem isUnitIn_localizationAt_div {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩,
    div_ne_zero (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.coe_ne_zero_of_not_mem ha) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.coe_ne_zero_of_not_mem hb),
    (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have key := isUnitIn_localizationAt_div hp hba hb
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [sub_div, div_self (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.coe_ne_zero_of_not_mem hb)]] at key
  · exact Or.inl (isUnitIn_localizationAt_div hp ha hb)

theorem exists_lt_one_bound {α : Type*} (f : α → ℝ) (t : Finset α) (h : ∀ g ∈ t, f g < 1) :
    ∃ c : ℝ, c < 1 ∧ 0 ≤ c ∧ ∀ g ∈ t, f g ≤ c := by
  by_cases ht : t.Nonempty
  · obtain ⟨g₀, hg₀, hmax⟩ := t.exists_max_image f ht
    exact ⟨max 0 (f g₀), max_lt (by norm_num) (h g₀ hg₀), le_max_left _ _,
      fun g hg => (hmax g hg).trans (le_max_right _ _)⟩
  · exact ⟨0, by norm_num, le_rfl, fun g hg => (ht ⟨g, hg⟩).elim⟩

theorem localizationAt_le_of_hasCenter {η : SeminormPoint k K} {A R : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hc : η.HasCenterOn (localizationAt A p)) (hR : η.HasCenterOn R) (hAR : A ≤ R) : localizationAt A p ≤ R := by
  unfold localizationAt
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAR hx
  · have hbR : (b : K) ∈ R := hAR b.2
    have h1 : ¬ η.v b < 1 := fun h =>
      ((hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p b.2)).2.1 h) ((Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.isUnitIn_localizationAt_iff hp b).2 hb)
    by_contra hn
    exact h1 ((hR.2 _ hbR).2.2 (fun hu => hn hu.2.2))

theorem maximalIdealNormBounded_localizationAt {η : SeminormPoint k K} {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (hR : η.R = ⊤) (hfg : A.FG)
    (hc : η.HasCenterOn (localizationAt A p)) : MaximalIdealNormBounded η (localizationAt A p) := by
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian p : p.FG)
  have hA : ∀ x : A, η.v x ≤ 1 := fun x => (hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p x.2)).1
  have hg : ∀ g ∈ s, η.v g < 1 := by
    intro g hg
    have hgp : g ∈ p := hs ▸ Ideal.subset_span hg
    exact (hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p g.2)).2.2
      (fun hu => ((Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.isUnitIn_localizationAt_iff hp g).1 hu) hgp)
  obtain ⟨c, hc1, hc0, hcs⟩ := exists_lt_one_bound (fun g : A => η.v g) s hg
  have hspan : ∀ x ∈ p, η.v x ≤ c := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x h => exact hcs x h
    | zero =>
      have h0 : η.v 0 = 0 := (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)
      simpa [h0] using hc0
    | add x y _ _ hx hy =>
      have hadd := η.add x (mem_support_of_eq_top hR _) y (mem_support_of_eq_top hR _)
      push_cast
      exact hadd.trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, η.mul _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)]
      calc η.v a * η.v x ≤ 1 * η.v x := mul_le_mul_of_nonneg_right (hA a) (η.nonneg _)
        _ ≤ c := by rw [one_mul]; exact hx
  refine ⟨c, hc1, fun f hf => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).1 hf.1
  have ha : a ∈ p := by
    by_contra ha
    exact hf.2 (isUnitIn_localizationAt_div hp ha hb)
  have hbi : η.v (b : K)⁻¹ ≤ 1 := (hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.inv_mem_localizationAt b hb)).1
  rw [div_eq_mul_inv, η.mul _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)]
  calc η.v a * η.v (b : K)⁻¹ ≤ η.v a * 1 := mul_le_mul_of_nonneg_left hbi (η.nonneg _)
    _ ≤ c := by rw [mul_one]; exact hspan a ha

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CenterLocalization

end CenterLocalization

section AmbientSetupProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

theorem setupProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : SetupProperties k := by
  intro K _ _ j K₀ χ η A R₀ P hS
  obtain ⟨p, hp, rfl⟩ := hS.mem
  have hA : A ≤ localizationAt A p := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p
  refine ⟨CenterLocalization.essFiniteType_of_fg_of_isFractionSubalgebra hS.fg hS.frac, CenterLocalization.isLocalSubalgebra_localizationAt hp,
    CenterLocalization.maximalIdealNormBounded_localizationAt hp hS.val hS.fg hS.cen, hA, ?_, ?_⟩
  · intro f hf
    exact (hS.cen.2 f (hA hf)).1
  · intro R hR hAR
    exact CenterLocalization.localizationAt_le_of_hasCenter hp hS.cen hR hAR

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end AmbientSetupProperties

end AmbientSetupProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem valuationCharts_of_familyExtendsToGaussExtension (hHahnFieldIsLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) (hFE : FamilyExtendsToGaussExtension k) (g2 : LocalMonomializationOverGroundOfCharP k) (g7 : ExistsImageCoordinateTranslationWithAffineCenter k) (g7' : DirectionExtendsAlongGaussExtension k) (g8 : ChartOverGroundLifts k) (g9 : StableChartKeepsFamilyOfThick k)
    (hRepExtendsToGaussExt : RepresentationExtendsToGaussExtension k) (hTorusOfVariableIsFamily : TorusOfVariableIsFamily k) (hExistsStableTranslationChart : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u}) (hLocalUniformizationThick : ∀ m, LocalUniformizationThickOfDimLEOfCharP.{u} (ringExpChar k) m) (n : ℕ) :
    ChartsAlongAxesAfterGaussExtension k n :=
  chartsAlongAxesAfterGaussExtension_of_stableChart k hExistsStableTranslationChart hLocalUniformizationThick (@pointIsValuation k _ _) (@setupProperties k _ _) (@hFE) (existsUniversalAmbientFieldLargeResidue_of_hahnField k hHahnFieldIsLargeComplete)
    (@setupImageIsAffineOverGround_of_setupProperties k _ _ (@essFiniteTypeOfIntermediateField k _ _) (@setupProperties k _ _)) g2 (@imageIsThickOfBallInvariant k _ _)
    (@embeddingExtendsToGaussExtension_of_isometric k _ _ (@isometricEmbeddingExtendsToGauss k _ _)) (@familyGivesAmbientFamily k _ _) (@torusMapsToTorus k _ _) (@g7) (@g7') (@g8) (@g9)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gaussExtensionInvariantUnderBall k _ _) (@hRepExtendsToGaussExt) (@hTorusOfVariableIsFamily) n

theorem charP_of_familyExtendsToGaussExtension (p : ℕ) [Fact p.Prime] [CharP k p] (hHahnFieldIsLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) (hFE : FamilyExtendsToGaussExtension k) (g2 : LocalMonomializationOverGroundOfCharP k) (g7 : ExistsImageCoordinateTranslationWithAffineCenter k)
    (g7' : DirectionExtendsAlongGaussExtension k) (g8 : ChartOverGroundLifts k) (g9 : StableChartKeepsFamilyOfThick k) (hRepExtendsToGaussExt : RepresentationExtendsToGaussExtension k) (hTorusOfVariableIsFamily : TorusOfVariableIsFamily k) : AllDimsOfCharPOfFFiniteGrounds k p := by
  intro hExistsStableTranslationChart hLocalUniformizationThick n
  obtain rfl : p = ringExpChar k := by
    haveI : ExpChar k p := ExpChar.prime Fact.out
    exact (ringExpChar.eq k p).symm
  exact valuationCharts_of_familyExtendsToGaussExtension k hHahnFieldIsLargeComplete (@hFE) g2 (@g7) (@g7') (@g8) (@g9) (@hRepExtendsToGaussExt) (@hTorusOfVariableIsFamily) hExistsStableTranslationChart hLocalUniformizationThick n

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
