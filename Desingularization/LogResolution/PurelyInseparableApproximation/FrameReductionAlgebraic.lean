module

public import Desingularization.LogResolution.PurelyInseparableApproximation.ResidueMvPolynomialFinite
public import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis

@[expose] public section

section HullRestriction

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def constIntegralHom : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E →+* integralRestrictedSeries σ E :=
  (MvPowerSeries.C.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype).codRestrict (integralRestrictedSeries σ E) fun c => C_mem_integralRestrictedSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 c.2)

theorem aeval_mem_integralRestrictedSeries_and_reduction_eq {k' : ℕ} (y : Fin k' → MvPowerSeries σ E) (hy : ∀ l, y l ∈ integralRestrictedSeries σ E)
    (G : MvPolynomial (Fin k') (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) :
    MvPolynomial.aeval y (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G) ∈ integralRestrictedSeries σ E ∧
      reduction (MvPolynomial.aeval y (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G)) =
        MvPolynomial.aeval (fun l => reduction (y l)) (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) G) := by
  set yI : Fin k' → integralRestrictedSeries σ E := fun l => ⟨y l, hy l⟩
  set e := MvPolynomial.eval₂ (constIntegralHom (σ := σ)) yI G
  have he : (e : MvPowerSeries σ E) = MvPolynomial.aeval y (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    show (integralRestrictedSeries σ E).subtype e = _
    rw [MvPolynomial.hom_eval₂]; rfl
  refine ⟨he ▸ e.2, ?_⟩
  rw [← he, ← reductionHom_apply, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.algebraMap_eq]
  show reduction (C (c : E)) = _
  rw [reduction_C (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 c.2), residueOrZero_coe]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : SettingWithHull p η n n' j m)

def ResIsMultiplicativeIsometric : Prop :=
  (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
  (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x)

variable {T}

lemma restrictTaylor_mk_map (h : K) : T.restrictTaylor ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h

variable (hR : ResIsMultiplicativeIsometric T)
include hR

noncomputable def resAddHom : T.KK →+ MvPowerSeries (Fin m) P :=
  AddMonoidHom.mk' T.restrictTaylor fun x y => (hR.1 x y).1

lemma restrictTaylor_sum_mul {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ T.K') (v : Fin r → T.KK) :
    T.restrictTaylor (∑ s, ⟨c s, T.le₂ (hc s)⟩ * v s) = ∑ s, c s • T.restrictTaylor (v s) := by
  have := map_sum (resAddHom hR) (fun s => (⟨c s, T.le₂ (hc s)⟩ : T.KK) * v s) Finset.univ
  simp only [resAddHom, AddMonoidHom.mk'_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(hR.1 _ _).2, hR.2.2.1 ⟨c s, T.le₂ (hc s)⟩ (hc s), smul_eq_C_mul]

lemma supNorm_sum_smul_restrictTaylor {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ T.K') (v : Fin r → T.KK) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • T.restrictTaylor (v s)) = ‖∑ s, c s * (v s : P)‖ := by
  rw [← restrictTaylor_sum_mul hR c hc v, (hR.2.1 _).2.2]
  have e : ((∑ s, (⟨c s, T.le₂ (hc s)⟩ : T.KK) * v s : T.KK) : P) = ∑ s, c s * (v s : P) := by simp
  rw [← e]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}
  {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

noncomputable def frameElement (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ∑ l, ⟨A a l, T.le₂ (hA a l)⟩ * ⟨η (h l), T.L_le (h l)⟩

lemma restrictTaylor_frameElement (hR : ResIsMultiplicativeIsometric T) (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) :
    T.restrictTaylor (frameElement h A hA a) = T.hullRestriction h A a := by
  rw [frameElement, restrictTaylor_sum_mul hR (A a) (hA a) (fun l => ⟨η (h l), T.L_le (h l)⟩), SettingWithHull.hullRestriction]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [restrictTaylor_mk_map]

lemma coe_frameElement (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) :
    (frameElement h A hA a : P) = ∑ l, A a l * η (h l) := by
  simp [frameElement]

lemma isRestricted_hullRestriction (a : Fin M) : Desingularization.NonarchimedeanAnalysis.IsRestricted (T.hullRestriction h A a) :=
  isRestricted_sum _ _ fun l _ => isRestricted_smul _ (T.H.restr _)

theorem hullRestriction_mem_integralRestrictedSeries (hR : ResIsMultiplicativeIsometric T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : T.hullRestriction h A a ∈ integralRestrictedSeries (Fin m) P := by
  refine mem_integralRestrictedSeries_of_supNorm_le_one (isRestricted_hullRestriction h A a) ?_
  rw [← restrictTaylor_frameElement h A hR hOrthonormalFlag.mem a, (hR.2.1 _).2.2]
  show ‖(frameElement h A hOrthonormalFlag.mem a : P)‖ ≤ 1
  rw [coe_frameElement]
  exact hOrthonormalFlag.le a

lemma smul_mem_span_coeffField {S : Set (MvPowerSeries (Fin m) P)} {c : P} (hc : c ∈ T.K')
    {v : MvPowerSeries (Fin m) P} (hv : v ∈ Submodule.span T.K' S) : c • v ∈ Submodule.span T.K' S :=
  Submodule.smul_mem _ (⟨c, hc⟩ : T.K') hv

theorem expansion_mem_span_hullRestriction (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) :
    T.H.ex ⟨h a, trivial⟩ ∈ Submodule.span T.K' (Set.range (T.hullRestriction h A)) := by
  classical
  set S := Submodule.span T.K' (Set.range (T.hullRestriction h A))
  have key : ∀ N, ∀ a : Fin M, (a : ℕ) = N → T.H.ex ⟨h a, trivial⟩ ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a ha
      have hrest : T.hullRestriction h A a - A a a • T.H.ex ⟨h a, trivial⟩ ∈ S := by
        rw [SettingWithHull.hullRestriction, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
        refine Submodule.sum_mem _ fun l hl => ?_
        rcases lt_trichotomy l a with hla | hla | hla
        · exact smul_mem_span_coeffField (hOrthonormalFlag.mem a l) (ih l (ha ▸ hla) l rfl)
        · exact absurd hla (Finset.ne_of_mem_erase hl)
        · rw [hOrthonormalFlag.tri a l hla, zero_smul]; exact Submodule.zero_mem _
      have h1 : A a a • T.H.ex ⟨h a, trivial⟩ ∈ S := by
        have := Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self a)) hrest
        rwa [sub_sub_cancel] at this
      have h2 := smul_mem_span_coeffField (T.K'.inv_mem (hOrthonormalFlag.mem a a)) h1
      rwa [smul_smul, inv_mul_cancel₀ (hOrthonormalFlag.diag a).2, one_smul] at h2
  exact key _ a rfl

theorem exists_integral_coeffs_eq_sum_hullRestriction (hR : ResIsMultiplicativeIsometric T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) {y : MvPowerSeries (Fin m) P}
    (hy : y ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩)) (hyI : CoeffNormLeOne y) :
    ∃ e : Fin M → P, (∀ b, e b ∈ T.K' ∧ ‖e b‖ ≤ 1) ∧ y = ∑ b, e b • T.hullRestriction h A b := by
  have hle : Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ≤
      Submodule.span T.K' (Set.range (T.hullRestriction h A)) := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact expansion_mem_span_hullRestriction h A hOrthonormalFlag a
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 (hle hy)
  have he' : y = ∑ b, (e b : P) • T.hullRestriction h A b := by rw [← he]; rfl
  refine ⟨fun b => e b, fun b => ⟨(e b).2, ?_⟩, he'⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.supNorm y ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hyI
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm y = ‖∑ b, (e b : P) * ∑ l, A b l * η (h l)‖ := by
    rw [he']
    have := supNorm_sum_smul_restrictTaylor hR (fun b => (e b : P)) (fun b => (e b).2) (frameElement h A hOrthonormalFlag.mem)
    simp only [restrictTaylor_frameElement h A hR hOrthonormalFlag.mem, coe_frameElement] at this
    exact this
  exact (hOrthonormalFlag.orth (fun b => (e b : P)) (fun b => (e b).2) b).trans (h2 ▸ h1)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_unitBall_matrix_of_isFrameDistLE (g : Q ≃+* Q) (hg : ∀ a, ‖g a‖ = ‖a‖) {M : ℕ} (B : Matrix (Fin M) (Fin M) Q)
    (hB : B.det ≠ 0) (hW : WoundFrames.IsFrameDistLE B (B.map g.symm) 1) :
    (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g (B a l) = ∑ b, U a b * B b l) ∧
    (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g.symm (B a l) = ∑ b, U a b * B b l) := by
  set N := B.map g.symm
  have hN : N.det ≠ 0 := by
    rw [show N = (g.symm : Q →+* Q).mapMatrix B from rfl, ← RingHom.map_det]
    simpa using hB
  refine ⟨⟨(B * N⁻¹).map g, fun a b => ?_, fun a l => ?_⟩, ⟨N * B⁻¹, fun a b => (hW a b).2, fun a l => ?_⟩⟩
  · rw [Matrix.map_apply, hg]; exact (hW a b).1
  · have h1 : B * N⁻¹ * N = B := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hN)
    have h2 : (B * N⁻¹ * N).map (g : Q →+* Q) = B.map (g : Q →+* Q) := by rw [h1]
    rw [Matrix.map_mul] at h2
    have h3 : N.map (g : Q →+* Q) = B := by
      ext a l; show g (g.symm (B a l)) = B a l; exact g.apply_symm_apply _
    rw [h3] at h2
    have := congrFun (congrFun h2 a) l
    rw [Matrix.mul_apply] at this
    simpa using this.symm
  · have h1 : N * B⁻¹ * B = N := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hB)
    have := congrFun (congrFun h1 a) l
    rw [Matrix.mul_apply] at this
    rw [this]; rfl

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end HullRestriction

section IsometryOfGenericIntegralPoint

open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}

theorem exists_isometry_of_isGenericIntegralPoint (hUE : FiberSystems.IsometryExtends.{u}) (hR : ResIsMultiplicativeIsometric T) (E : BigIsometricExtension k P) [CompleteSpace E.Q]
    (hcard : #P < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) (hinf : Cardinal.aleph0 ≤ #P) {z : Fin m → E.Q}
    (hz : IsGenericIntegralPoint (E.i : P →+* E.Q) E.iso z) :
    ∃ σ : E.Q ≃+* E.Q, (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ c ∈ T.K', σ (E.i c) = E.i c) ∧
      ∀ h : K, σ (E.i (η h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)) := by
  classical
  set iQ : P →+* E.Q := (E.i : P →+* E.Q)
  set S : Set P := (T.K' : Set P) ∪ Set.range η
  set R := Subring.closure S
  have hRK : ∀ y ∈ R, y ∈ T.KK := by
    intro y hy
    have hle0 : R ≤ T.KK.toSubring := by
      rw [Subring.closure_le]
      rintro x (hx | ⟨h, rfl⟩)
      · exact T.le₂ hx
      · exact T.L_le h
    exact hle0 hy
  have hRA : ∀ y ∈ R, y ∈ T.toUltrametricSetting.adjoinRangeClosure := fun y hy => subset_closure hy
  let rr : R → MvPowerSeries (Fin m) P := fun y => T.restrictTaylor ⟨y, hRK y y.2⟩
  have hrr : ∀ y, Desingularization.NonarchimedeanAnalysis.IsRestricted (rr y) := fun y => hR.2.2.2.2 _ (hRA y y.2)
  have hrrm : ∀ y, Desingularization.NonarchimedeanAnalysis.IsRestricted (map iQ (rr y)) := fun y => isRestricted_map iQ E.iso (hrr y)
  have hK'R : ∀ c ∈ T.K', c ∈ R := fun c hc => Subring.subset_closure (Or.inl hc)
  have hrrC : ∀ (c : P) (hc : c ∈ T.K'), rr ⟨c, hK'R c hc⟩ = C c := fun c hc => hR.2.2.1 _ hc
  have hev : ∀ (c : P) (hc : c ∈ T.K'), Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (rr ⟨c, hK'R c hc⟩)) = iQ c := by
    intro c hc; rw [hrrC c hc, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  let φ : R →+* E.Q :=
    { toFun := fun y => Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (rr y))
      map_one' := (hev 1 T.K'.one_mem).trans (map_one iQ)
      map_mul' := fun y y' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (T.restrictTaylor ((⟨y, hRK y y.2⟩ : T.KK) * ⟨y', hRK y' y'.2⟩))) = _
        rw [(hR.1 _ _).2, map_mul]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hz.1 (hrrm y) (hrrm y')
      map_zero' := (hev 0 T.K'.zero_mem).trans (map_zero iQ)
      map_add' := fun y y' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (T.restrictTaylor ((⟨y, hRK y y.2⟩ : T.KK) + ⟨y', hRK y' y'.2⟩))) = _
        rw [(hR.1 _ _).1, map_add]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hz.1 (hrrm y) (hrrm y') }
  have hφn : ∀ y : R, ‖φ y‖ = ‖(y : P)‖ := by
    intro y
    show ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (rr y))‖ = _
    rw [norm_evalTsum_map_eq_supNorm iQ E.iso (hrr y) hz]
    exact (hR.2.1 _).2.2
  have hφinj : Function.Injective φ := by
    intro y y' hyy
    have h0 : ‖φ (y - y')‖ = 0 := by rw [map_sub, hyy, sub_self, norm_zero]
    rw [hφn, norm_eq_zero] at h0
    exact sub_eq_zero.1 (Subtype.ext h0)
  set Mf := Subfield.closure S
  have hle : R ≤ Mf.toSubring := Subfield.subring_closure_le S
  let inc : R →+* Mf := Subring.inclusion hle
  letI : Algebra R Mf := inc.toAlgebra
  haveI : FaithfulSMul R Mf :=
    (faithfulSMul_iff_algebraMap_injective R Mf).2 (Subring.inclusion_injective hle)
  have hsurj : ∀ x : Mf, ∃ a b : R, x = algebraMap R Mf a / algebraMap R Mf b := by
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 x.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [← hab]; rfl)⟩
  haveI : IsFractionRing R Mf := IsFractionRing.of_field R Mf hsurj
  let φ' : Mf →+* E.Q := IsFractionRing.lift hφinj
  have hφ' : ∀ r : R, φ' (algebraMap R Mf r) = φ r := IsFractionRing.lift_algebraMap hφinj
  have hφ'n : ∀ x : Mf, ‖φ' x‖ = ‖(x : P)‖ := by
    intro x
    obtain ⟨a, b, rfl⟩ := hsurj x
    rw [map_div₀, hφ', hφ', norm_div, hφn, hφn]
    have hq : ((algebraMap R Mf a / algebraMap R Mf b : Mf) : P) = (a : P) / (b : P) := rfl
    rw [hq, norm_div]
  set f0 : Mf →+* E.Q := iQ.comp Mf.subtype
  set e := f0.rangeRestrictFieldEquiv
  let σ₀ : f0.fieldRange →+* E.Q := φ'.comp e.symm.toRingHom
  have hσ₀ : ∀ x : Mf, σ₀ (e x) = φ' x := by intro x; simp [σ₀]
  have hiso : ∀ x : f0.fieldRange, ‖σ₀ x‖ = ‖(x : E.Q)‖ := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [hσ₀, hφ'n]
    show _ = ‖iQ (y : P)‖
    exact (E.iso _).symm
  have hMq : #(f0.fieldRange) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    refine lt_of_le_of_lt ?_ hcard
    rw [← Cardinal.mk_congr e.toEquiv]
    exact Cardinal.mk_subtype_le _
  obtain ⟨g', hg'iso, hg'⟩ := hUE E.Q ⟨E.big.ac, E.big.sph, E.big.onto⟩ f0.fieldRange σ₀ hiso
    (Or.inl ⟨lt_of_le_of_lt hinf hcard, hMq⟩)
  have hg'e : ∀ y : Mf, g' (iQ y) = φ' y := by
    intro y
    have hy := hg' (e y)
    rw [hσ₀] at hy
    rw [← hy]; rfl
  refine ⟨g', hg'iso, fun c hc => ?_, fun h => ?_⟩
  · have hcM : c ∈ Mf := hle (hK'R c hc)
    have h2 : φ' ⟨c, hcM⟩ = φ ⟨c, hK'R c hc⟩ := hφ' ⟨c, hK'R c hc⟩
    rw [show E.i c = iQ ((⟨c, hcM⟩ : Mf) : P) from rfl, hg'e, h2]
    exact hev c hc
  · have hR' : η h ∈ R := Subring.subset_closure (Or.inr ⟨h, rfl⟩)
    have hcM : η h ∈ Mf := hle hR'
    have h2 : φ' ⟨η h, hcM⟩ = φ ⟨η h, hR'⟩ := hφ' ⟨η h, hR'⟩
    rw [show E.i (η h) = iQ ((⟨η h, hcM⟩ : Mf) : P) from rfl, hg'e, h2]
    exact congrArg (fun f => Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ f)) (restrictTaylor_mk_map h)

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end IsometryOfGenericIntegralPoint

section ExpansionMapIsometry

open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : SettingWithHull p η n n' j m) (E : BigIsometricExtension k P)

noncomputable def expansionMapQ : (⊤ : IntermediateField k K) →+* MvPowerSeries (Fin m) E.Q :=
  (MvPowerSeries.map (E.i : P →+* E.Q)).comp
    (T.H.ex : (⊤ : IntermediateField k K) →+* MvPowerSeries (Fin m) P)

lemma expansionMapQ_apply (h : (⊤ : IntermediateField k K)) : expansionMapQ T E h = map (E.i : P →+* E.Q) (T.H.ex h) := rfl

lemma isRestricted_expansionMapQ (h : (⊤ : IntermediateField k K)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (expansionMapQ T E h) :=
  isRestricted_map (E.i : P →+* E.Q) E.iso (T.H.restr h)

variable {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

lemma frameSeries_expansionMapQ_eq_map (a : Fin M) :
    frameSeries (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i) a =
      map (E.i : P →+* E.Q) (T.hullRestriction h A a) := by
  simp only [frameSeries, SettingWithHull.hullRestriction, map_sum, expansionMapQ_apply, Matrix.map_apply, smul_eq_C_mul, map_mul, map_C]
  rfl

variable {T E}

theorem exists_isometry_data_of_isGenericOver (hUE : FiberSystems.IsometryExtends.{u}) (hNu : FlagInvariantUnderIso.{u} k p) (hR : ResIsMultiplicativeIsometric T) (hO : T.toUltrametricSetting.OrthonormalOverUnitBall)
    (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) [CompleteSpace E.Q] (hcard : #P < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q))
    (hinf : Cardinal.aleph0 ≤ #P) (w : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)
    (hw : IsGenericOver (residueFieldMap (E.i : P →+* E.Q) E.iso) w) :
    ∃ (g : E.Q ≃+* E.Q) (z : Fin m → E.Q), IsNormPreservingGradedTrivial (expansionMapQ T E) g ∧ (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, residueOrZero (z l) = w l) ∧
      (∀ h', g (constantCoeff (expansionMapQ T E h')) = Desingularization.NonarchimedeanAnalysis.evalTsum z (expansionMapQ T E h')) ∧
      (∃ U : Matrix (Fin M) (Fin M) E.Q, (∀ a b, ‖U a b‖ ≤ 1) ∧
        ∀ a l, g ((A.map E.i) a l) = ∑ b, U a b * (A.map E.i) b l) ∧
      (∃ U : Matrix (Fin M) (Fin M) E.Q, (∀ a b, ‖U a b‖ ≤ 1) ∧
        ∀ a l, g.symm ((A.map E.i) a l) = ∑ b, U a b * (A.map E.i) b l) := by
  have hz : ∀ l, ∃ x : E.Q, ‖x‖ ≤ 1 ∧ residueOrZero x = w l := fun l => exists_residueOrZero_eq (w l)
  choose z hz1 hzw using hz
  have hzG : IsGenericIntegralPoint (E.i : P →+* E.Q) E.iso z := ⟨hz1, fun G hG => by
    rw [show (fun l => residueOrZero (z l)) = w from funext hzw]; exact hw G hG⟩
  obtain ⟨g, hgG, hgη, hgN⟩ := T.H.trans E z hz1
  have hGd : IsNormPreservingGradedTrivial (expansionMapQ T E) g.toRingEquiv := ⟨hgG, fun r c h' => hgN r c h'⟩
  obtain ⟨σ, hσiso, hσK, hση⟩ := exists_isometry_of_isGenericIntegralPoint hUE hR E hcard hinf hzG
  have hcomm : ∀ c : k, σ (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    rw [← E.i.commutes c]
    exact hσK _ (T.le₁ (T.P₀_k c))
  let σ' : E.Q ≃ₐ[k] E.Q := AlgEquiv.ofRingEquiv (f := σ) hcomm
  let τ : E.Q ≃ₐ[k] E.Q := σ'.trans g.symm
  have hgs : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => norm_apply_eq_norm hGd.symm y
  have hτ : IsIsometryFixing (Set.range fun h' => E.i (η h')) τ := by
    refine ⟨fun x => ?_, ?_⟩
    · show ‖g.symm (σ x)‖ = ‖x‖
      rw [hgs, hσiso]
    · rintro _ ⟨h', rfl⟩
      show g.symm (σ (E.i (η h'))) = _
      rw [hση h', ← hgη ⟨h', trivial⟩]
      exact g.symm_apply_apply _
  have hW := hNu K P η n n' j T.toUltrametricSetting T.big hO M h A hOrthonormalFlag E τ hτ
  have hmap : (A.map fun x => τ (E.i x)) = (A.map E.i).map g.symm := by
    ext a l
    show g.symm (σ (E.i (A a l))) = g.symm (E.i (A a l))
    rw [hσK _ (hOrthonormalFlag.mem a l)]
  rw [hmap] at hW
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A (fun a l hal => hOrthonormalFlag.tri a l hal)]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (hOrthonormalFlag.diag a).2
  have hB : (A.map E.i).det ≠ 0 := by
    rw [show A.map E.i = (E.i : P →+* E.Q).mapMatrix A from rfl, ← RingHom.map_det]
    exact (map_ne_zero _).2 hdetA
  obtain ⟨hU, hU'⟩ := exists_unitBall_matrix_of_isFrameDistLE g.toRingEquiv (norm_apply_eq_norm hGd) (A.map E.i) hB hW
  refine ⟨g.toRingEquiv, z, hGd, hz1, hzw, fun h' => ?_, hU, hU'⟩
  rw [expansionMapQ_apply, MvPowerSeries.constantCoeff_map, T.H.const h']
  exact hgη h'

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end ExpansionMapIsometry

section FrameReductionAlgebraic

open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m} {E : BigIsometricExtension k P}
  {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

theorem isAlgebraic_frameReductionAdjoin (hR : ResIsMultiplicativeIsometric T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (hL : T.IsLarge h) :
    ∀ x : ResidueMvPolynomial m E.Q, IsAlgebraic (frameReductionAdjoin (ex := expansionMapQ T E)
      (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i)) x := by
  classical
  set A0' := frameReductionAdjoin (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i)
  obtain ⟨-, y, hy, hG⟩ := hL
  have hfr : ∀ l, ∃ e : Fin M → P, (∀ b, e b ∈ T.K' ∧ ‖e b‖ ≤ 1) ∧ y l = ∑ b, e b • T.hullRestriction h A b :=
    fun l => exists_integral_coeffs_eq_sum_hullRestriction h A hR hOrthonormalFlag (hy l).1 (hy l).2
  choose e he hye using hfr
  have hyI : ∀ l, y l ∈ integralRestrictedSeries (Fin m) P := by
    intro l
    refine mem_integralRestrictedSeries_iff.2 ⟨(hy l).2, ?_⟩
    rw [hye l]; exact isRestricted_sum _ _ fun b _ => isRestricted_smul _ (isRestricted_hullRestriction h A b)
  set yb : Fin m → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun l => reduction (y l)
  have hind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) yb := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra hq0
    obtain ⟨q'', rfl⟩ := exists_map_residue_eq q
    obtain ⟨hI, hrd⟩ := aeval_mem_integralRestrictedSeries_and_reduction_eq y hyI q''
    rw [hq] at hrd
    have hlt := (reduction_eq_zero_iff hI).1 hrd
    obtain ⟨I, hI0⟩ := MvPolynomial.ne_zero_iff.1 hq0
    rw [MvPolynomial.coeff_map] at hI0
    have h1 : ‖(MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype q'').coeff I‖ = 1 := by
      rw [MvPolynomial.coeff_map]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hI0
    have := hG (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype q'') I
    rw [h1] at this
    exact absurd (this.trans_lt hlt) (lt_irrefl 1)
  have hbasis : IsTranscendenceBasis (Desingularization.NonarchimedeanAnalysis.NormResidueField P) yb := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  haveI halgP := hbasis.isAlgebraic
  set ι := residueFieldMap (E.i : P →+* E.Q) E.iso
  set Mp : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) →+* MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := MvPolynomial.map ι
  have hMp : Function.Injective Mp := MvPolynomial.map_injective _ ι.injective
  have hmemy : ∀ l, Mp (yb l) ∈ A0' := by
    intro l
    rw [show Mp (yb l) = reduction (map (E.i : P →+* E.Q) (y l)) from (reduction_map _ E.iso (hyI l).2).symm,
      hye l, map_sum]
    have hterm : ∀ b, map (E.i : P →+* E.Q) (e l b • T.hullRestriction h A b) =
        E.i (e l b) • frameSeries (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K)))
          (A.map E.i) b := by
      intro b; rw [frameSeries_expansionMapQ_eq_map, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
    simp only [hterm]
    have hxI : ∀ b, frameSeries (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K)))
        (A.map E.i) b ∈ integralRestrictedSeries (Fin m) E.Q := fun b => by
      rw [frameSeries_expansionMapQ_eq_map]; exact map_mem_integralRestrictedSeries _ E.iso (hullRestriction_mem_integralRestrictedSeries h A hR hOrthonormalFlag b)
    have hn : ∀ b, ‖E.i (e l b)‖ ≤ 1 := fun b => by rw [E.iso]; exact (he l b).2
    rw [reduction_sum _ _ fun b _ => smul_mem_integralRestrictedSeries (hn b) (hxI b)]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [reduction_smul (hn b) (hxI b)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  have hmem : ∀ q ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb), Mp q ∈ A0' := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmemy l
    | algebraMap c =>
      rw [MvPolynomial.algebraMap_eq]
      show MvPolynomial.map ι (MvPolynomial.C c) ∈ A0'
      rw [MvPolynomial.map_C]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  let ψ : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb) →+* A0' :=
    (Mp.comp (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb)).val.toRingHom).codRestrict A0'
      fun q => hmem q q.2
  have hψ : Function.Injective ψ := by
    intro a b hab
    have : Mp a = Mp b := congrArg Subtype.val hab
    exact Subtype.ext (hMp this)
  have hX : ∀ l, IsAlgebraic A0' (MvPolynomial.X l : ResidueMvPolynomial m E.Q) := by
    intro l
    obtain ⟨q, hq0, hq⟩ := halgP.isAlgebraic (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    refine ⟨q.map ψ, fun h0 => hq0 ?_, ?_⟩
    · exact Polynomial.map_injective ψ hψ (by rw [h0, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap A0' (ResidueMvPolynomial m E.Q)).comp ψ =
          Mp.comp (algebraMap (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb)) (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))) :=
        RingHom.ext fun q' => rfl
      rw [hc]
      have : (MvPolynomial.X l : ResidueMvPolynomial m E.Q) = Mp (MvPolynomial.X l) := (MvPolynomial.map_X ι l).symm
      rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hq, map_zero]
  intro x
  rw [← Subalgebra.mem_algebraicClosure A0' (ResidueMvPolynomial m E.Q)]
  induction x using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a, A0'.algebraMap_mem a⟩ : A0')
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p l hp =>
    exact Subalgebra.mul_mem _ hp ((Subalgebra.mem_algebraicClosure A0' (ResidueMvPolynomial m E.Q)).2 (hX l))

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end FrameReductionAlgebraic
