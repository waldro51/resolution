module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.GradedChartLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizationFinite
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizationTorusInvariant
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheaf
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealCoherent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativeCriterion
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullProperty
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupUniversalProperty
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ClosureExtension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupComposition
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ModelBlowupComposition
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNormSeparation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativeSpaceTopology
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.GradedSurjectionTrdeg
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupCompStability
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesHomExtension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PreservationProperties

@[expose] public section

section IntegralClosureIdeal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
universe u

theorem integralClosureIdeal_properties_of_spec (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) : IntegralClosureProperties k where
  val := mem_integralClosureIdeal_iff_forall_valuation hB
  val_dom := fun hR => mem_integralClosureIdeal_iff_forall_dominates hB hR
  span := spanIn_integralClosureIdeal_eq_and_idem hB
  mono := integralClosureIdeal_mono hB
  mul := mul_mem_integralClosureIdeal_mul hB
  pow := pow_mem_integralClosureIdeal_pow_iff hB
  princ := integralClosureIdeal_singleton_of_isNormal hB
  sub := integralClosureIdeal_subset_radicalIn hB
  loc := integralClosureIdeal_eq_spanIn_of_isLocalizationOf hB
  idl := isCoherentIdeal_integralClosureIdeal hB
  norm := toFun_le_of_mem_integralClosureIdeal

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end IntegralClosureIdeal

section IntegralClosureInvariance

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_integralClosureIdeal_iff_div_mem_normalizedBlowupChart (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {S : Set K} (hSf : S.Finite)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) {x : K} : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S ↔ ∀ s ∈ S, x / s ∈ normalizedBlowupChart A S s := by
  constructor
  · intro hx s hs
    refine mem_normalization.2 (hB.normal_val.2 fun O hO hAO => ?_)
    have hA : A ≤ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inl hy))
    have hSs : ∀ y ∈ S, y / s ∈ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩))
    have hall : ∀ y ∈ Submodule.span O S, y / s ∈ O := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hSs y hy
      | zero => simp
      | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
      | smul r a _ ha =>
        show (r : K) * a / s ∈ O
        rw [mul_div_assoc]; exact mul_mem r.2 ha
    exact hall x (mem_spanIn_of_mem_integralClosureIdeal hx hO hA)
  · intro h
    refine (mem_integralClosureIdeal_iff_forall_valuation hB).2 fun O hO hAO => ?_
    obtain ⟨g, hgS, hg⟩ := (hB.val hO).2.2 S hSf hne
    have g0 := hnz g hgS
    have hSg : ∀ y ∈ S, y / g ∈ O := fun y hy => by
      have hy' : y ∈ spanIn O S := Submodule.subset_span hy
      rw [hg] at hy'
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy'
      rw [← ha, smul_eq_mul, mul_div_cancel_right₀ _ g0]; exact a.2
    have hA' : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / g) '' S) ≤ O :=
      Algebra.adjoin_le (Set.union_subset hAO (by rintro _ ⟨y, hy, rfl⟩; exact hSg y hy))
    have hxg : x / g ∈ O := hB.normal_val.1 (mem_normalization.1 (h g hgS)) O hO hA'
    show x ∈ spanIn O S
    rw [hg]
    exact Submodule.mem_span_singleton.2 ⟨⟨x / g, hxg⟩, by rw [smul_eq_mul, div_mul_cancel₀ _ g0]⟩

theorem component_mem_integralClosureIdeal_of_sum_mem (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} {G : TorusGrading k K j} {A : Subalgebra k K}
    {S : Set K} (hA : IsAffineChart A) (hinv : G.IsGradedSubalgebra A) (hSf : S.Finite) (hhom : ∀ f ∈ S, IsHomogeneous G f)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) (t : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K)
    (hc : ∀ l, c l ∈ G.pc l) (hsum : ∑ l ∈ t, c l ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S) : ∀ l ∈ t, c l ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S := by
  intro l hl
  rw [mem_integralClosureIdeal_iff_div_mem_normalizedBlowupChart hB hSf hnz hne] at hsum ⊢
  intro s hs
  obtain ⟨d, hd⟩ := hhom s hs
  have hinvB := (hN.blc_chart hA hSf).2 G hinv hhom ⟨d, hd⟩
  have hcomp := hG.comp (A := normalizedBlowupChart A S s) (S := {1}) (t.image fun l => l - d)
    (fun l => c (l + d) * s⁻¹) hinvB (by rintro f rfl; exact ⟨0, G.one⟩)
    (fun l => by
      have := G.mul _ _ _ _ (hc (l + d)) (G.inv d s hd)
      rwa [add_neg_cancel_right] at this)
    (by
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h), spanIn_one]
      simp only [sub_add_cancel]
      rw [← Finset.sum_mul]
      have := hsum s hs
      rw [div_eq_mul_inv] at this
      exact this)
    (l - d) (Finset.mem_image_of_mem _ hl)
  rw [spanIn_one] at hcomp
  simp only [sub_add_cancel] at hcomp
  rw [div_eq_mul_inv]
  exact hcomp

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
universe u

theorem integralClosurePreservesInvariance (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    IntegralClosurePreservesInvariance k := by
  intro K _ _ j G W J hJ hJinv A hA hinv hAW
  obtain ⟨S, hSf, ⟨hSA, hgen⟩, hhom, hnz, hne⟩ := hI.inv_fin hJ hJinv hA hinv hAW
  have hNA : IsNormal A := hA.2.2
  have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S ⊆ A := fun x hx => (integralClosureIdeal_subset_radicalIn hB hNA hSA hx).1
  have key : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S ⊆ spanIn A {f | f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S ∧ IsHomogeneous G f} := by
    intro f hf
    obtain ⟨t, c, hc, rfl⟩ := hG.decomp hinv (hsub hf)
    have hc' := component_mem_integralClosureIdeal_of_sum_mem hB hG hN hA hinv hSf hhom hnz hne t c (fun l => (hc l).1) hf
    exact Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨hc' l hl, l, (hc l).1⟩
  refine ⟨{f | f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A S ∧ IsHomogeneous G f}, fun f hf => hsub hf.1, fun f hf => hf.2, fun R hR => ?_⟩
  have hloc := (hB.spec_iff.1 hR).2
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) = spanIn R _
  rw [hgen R hR, (spanIn_integralClosureIdeal_eq_and_idem hB).2.1, integralClosureIdeal_eq_spanIn_of_isLocalizationOf hB hloc]
  refine Set.Subset.antisymm ?_ (Submodule.span_mono fun f hf => hf.1)
  exact Submodule.span_le.2 fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.mem_of_mem_span_of_subset hloc.1 Submodule.subset_span f (key hf)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end IntegralClosureInvariance

section ModelProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
universe u
variable (k : Type u) [Field k]

theorem modelProperties_of_normalizedBlowupProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosurePreservesInvariance k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) : ModelProperties k where
  var := fun hW => by obtain ⟨J, hJ, rfl⟩ := hW; exact isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  self := fun F => isNormalizedBlowup_space_and_isAdmissibleIdeal hI hN2 F
  isModel_normalizedBlowup := fun hW hJ => isNormalizedBlowup_normalizedBlowup (blowupCompExists_of_normalizedBlowupCompEqBlowupMul hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_hasCenter_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_seminormPoint_hasCenter_of_mem hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_mem_tube hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_common_isModification hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackIsAdmissible_of_normalizedBlowupProperties hB hV hI hN hN2
  piPow := boundaryPowSubsetIdeal_of_idealSheafProperties hI
  closeUp := closeUpExtendsIdeal_of_closureExtensionOfIdeal hB hV hI hN hN2 hCG
  normalizedBlowupComp := blowupCompExists_of_normalizedBlowupCompEqBlowupMul hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end ModelProperties

section NormDeterminesIntegralClosure

section IdealNormEquality

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem integralClosureIdeal_eq_and_normalizedBlowup_eq_of_idealNorm_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) {W A : BirationalSpace k K} {I J : IdealSheaf k K} (hW : F.IsNormalizedBlowup W) (hA : IsOpenIn A W)
    (hIi : IsCoherentIdeal A I) (hJi : IsCoherentIdeal A J) (hn : ∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) :
    (∀ R ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he
    refine ⟨fun R hR => hR.elim, ?_⟩
    ext R
    simp [normalizedBlowup]
  obtain ⟨J0, hJ0, rfl⟩ := hW
  have Av := hV.openVar K A _ (isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ0).1 hA hne
  have key : ∀ {I J : IdealSheaf k K}, IsCoherentIdeal A I → IsCoherentIdeal A J → (∀ w ∈ F.tube A, idealNorm A I w ≤ idealNorm A J w) →
      ∀ R ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) := by
    intro I J hIi hJi hle R hR f hf
    obtain ⟨TI, tIf, tIs, ⟨a, ha, a0⟩, eI⟩ := exists_finite_eq_spanIn (isOpenIn_self Av) hIi hR
    obtain ⟨TJ, tJf, tJs, ⟨b, hb, b0⟩, eJ⟩ := exists_finite_eq_spanIn (isOpenIn_self Av) hJi hR
    have pt := isPoint_of_mem Av hR
    rw [eI, (hIc.span (R := R) (I := TI)).2.1] at hf
    rw [eJ, (hIc.span (R := R) (I := TJ)).2.1]
    refine (hVT.test pt tJf ⟨b, hb, b0⟩).2 fun w wt c => ?_
    obtain ⟨g, hg, hgv⟩ := (hVT.test pt tIf ⟨a, ha, a0⟩).1 hf w wt c
    have tw : w ∈ F.tube A :=
      ⟨by rw [wt]; exact hV.top F.var, by rw [wt]; exact one_mem_apply_top hV F.var F.idl, R, hR, c⟩
    have h1 := (hPt.norm Av hR c tIf ⟨a, ha⟩ tIs eI).2 g (by rw [eI]; exact subset_span hg)
    obtain ⟨⟨g', hg', e'⟩, -⟩ := hPt.norm Av hR c tJf ⟨b, hb⟩ tJs eJ
    exact ⟨g', hg', hgv.trans (h1.trans ((hle w tw).trans e'.le))⟩
  have ic : ∀ R ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) := fun R hR =>
    (key hIi hJi (fun w hw => (hn w hw).le) R hR).antisymm
      (key hJi hIi (fun w hw => (hn w hw).ge) R hR)
  exact ⟨ic, hN2.icl Av hIi hJi ic⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties

end IdealNormEquality

section NormDeterminesIntegralClosure

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
universe u
variable (k : Type u) [Field k]

theorem integralClosureEqOfNormEq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) : GlobalPresentations.IntegralClosureEqOfNormEq k :=
  fun _ _ _ _ _ _ _ _ _ hW hA hIi hJi hn => integralClosureIdeal_eq_and_normalizedBlowup_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hW hA hIi hJi hn

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end NormDeterminesIntegralClosure

end NormDeterminesIntegralClosure

section IdealNormsSeparateTube

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
universe u
variable (k : Type u) [Field k]

theorem idealNormsSeparateTube_of_valuativePointProperties (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hc : ClosureExtensionOfIdeal k) (hm : ModelProperties k) : IdealNormsSeparateTube k := by
  intro K _ _ j F W V w w' hM hV hw hw' hlt hEq
  obtain ⟨hWv, -, hMod, hQ, -, hZ⟩ := hm.var hM
  obtain ⟨x, hx, cx⟩ := hw.2.2
  obtain ⟨x', hx', cx'⟩ := hw'.2.2
  have hVv : IsNormalSeparatedVariety V := hv.openVar K V W hWv hV ⟨x, hx⟩
  have hVV := isOpenIn_self_of_isOpenIn hV
  have hP : IsCoherentIdeal V (pullback F.X F.π) := isCoherentIdeal_of_subset hQ.1 hV.1
  have hOver : LiesOver V F.X := fun R hR => hMod.1 R (hV.1 hR)
  have q : idealNorm V (pullback F.X F.π) w = idealNorm F.X F.π w :=
    hp.norm_pull F.var hVv hOver F.idl ⟨x, hx, cx⟩
  have hPe := hEq _ hP (isCosupportedIn_self hi hVV hP)
  have hlt1 : idealNorm V (pullback F.X F.π) w < 1 := q ▸ hlt
  have hlt2 : idealNorm V (pullback F.X F.π) w' < 1 := hPe ▸ hlt1
  have hRW : ∀ {u : SeminormPoint k K}, u ∈ F.tube V → u.R ∈ W ∧ (1 : K) ∈ pullback F.X F.π u.R :=
    fun hu => (hZ _).2 ⟨hu.1, hu.2.1⟩
  have h1 := le_of_idealNorm_eq_of_isCosupportedIn hi hp hVV hVv hP hx cx hx' cx'
    (ne_top_of_idealNorm_lt_one hp hVv hP hx cx (hRW hw).2 hlt1) hlt1 hEq
  have h2 := le_of_idealNorm_eq_of_isCosupportedIn hi hp hVV hVv hP hx' cx' hx cx
    (ne_top_of_idealNorm_lt_one hp hVv hP hx' cx' (hRW hw').2 hlt2) hlt2
    (fun J hJ hJc => (hEq J hJ hJc).symm)
  obtain rfl := le_antisymm h1 h2
  obtain ⟨A, hA, hxA, hAV⟩ := hV.2 _ hx
  apply hp.ext (A := A)
  · exact hv.chart_mem hWv (hAV.trans hV.1) (hRW hw).1 ((le_of_mem_spec hxA).trans cx.1)
  · exact hv.chart_mem hWv (hAV.trans hV.1) (hRW hw').1 ((le_of_mem_spec hxA).trans cx'.1)
  · intro f hf
    by_cases hf0 : f = 0
    · subst hf0
      rw [toFun_zero cx, toFun_zero cx']
    · exact toFun_eq_of_idealNorm_eq hv hi hp hc hVv hP hA hAV hf hf0 hxA cx cx' hlt1 hPe hEq
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end IdealNormsSeparateTube

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem subalgebraSpecProperties : SubalgebraSpecProperties k := subalgebraSpec_properties k

theorem gradedSubalgebraProperties : GradedSubalgebraProperties k := homogeneousDecomposition_of_spec k (subalgebraSpecProperties k)

theorem varietyProperties : VarietyProperties k := varietyProperties_of_subalgebraSpecProperties k (subalgebraSpecProperties k) (gradedSubalgebraProperties k)

theorem normalizationFinite : NormalizationFinite k := normalizationFinite_of_fFiniteCharPos k

theorem idealSheafProperties : IdealSheafProperties k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.idealSheafProperties (subalgebraSpecProperties k) (gradedSubalgebraProperties k) (varietyProperties k)

theorem integralClosureProperties : IntegralClosureProperties k := integralClosureIdeal_properties_of_spec k (subalgebraSpecProperties k)

theorem valuativeCriterion : ValuativeCriterion k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.valuativeCriterion k (subalgebraSpecProperties k) (integralClosureProperties k)

theorem krullProperty : KrullProperty k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.krullProperty k (subalgebraSpecProperties k)

theorem preservationProperties : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.preservationProperties k (subalgebraSpecProperties k) (krullProperty k) (integralClosureProperties k) (normalizationFinite k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMaps.powerSeriesMapProperties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMaps.powerSeriesHomExtensionLaws k)

theorem normalizationInvariant : NormalizationInvariant k := normalizationInvariant_of_normalizationFinite k (normalizationFinite k) (preservationProperties k)

theorem normalizedBlowupProperties : NormalizedBlowupProperties k := normalizedBlowupProperties_of_normalization k (subalgebraSpecProperties k) (gradedSubalgebraProperties k) (idealSheafProperties k) (normalizationFinite k) (normalizationInvariant k)

theorem integralClosurePreservesInvariance : IntegralClosurePreservesInvariance k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosurePreservesInvariance k (subalgebraSpecProperties k) (gradedSubalgebraProperties k) (idealSheafProperties k) (normalizedBlowupProperties k)

theorem valuativePointProperties : ValuativePointProperties k := valuativePointProperties_of_integralClosureProperties k (integralClosureProperties k)

theorem normalizedBlowupUniversalProperties : NormalizedBlowupUniversalProperties k := normalizedBlowupUniversalProperties_of_valuativePoint k (subalgebraSpecProperties k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (normalizedBlowupProperties k) (valuativePointProperties k)

theorem closureExtensionOfIdeal : ClosureExtensionOfIdeal k := closureExtensionOfIdeal_of_gradedSubalgebraProperties k (subalgebraSpecProperties k) (gradedSubalgebraProperties k) (varietyProperties k)

theorem normalizedBlowupCompEqBlowupMul : NormalizedBlowupCompEqBlowupMul k :=
  normalizedBlowupCompEqBlowupMul_of_integralClosureProperties k (subalgebraSpecProperties k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (normalizedBlowupProperties k) (normalizedBlowupUniversalProperties k) (closureExtensionOfIdeal k)

theorem modelProperties : ModelProperties k :=
  modelProperties_of_normalizedBlowupProperties k (subalgebraSpecProperties k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (integralClosurePreservesInvariance k) (valuativeCriterion k) (normalizedBlowupProperties k) (normalizedBlowupUniversalProperties k)
    (valuativePointProperties k) (closureExtensionOfIdeal k) (normalizedBlowupCompEqBlowupMul k)

theorem normalizedBlowupIsVariety : NormalizedBlowupIsVariety k := (normalizedBlowupUniversalProperties k).normalizedBlowupVariety

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties
