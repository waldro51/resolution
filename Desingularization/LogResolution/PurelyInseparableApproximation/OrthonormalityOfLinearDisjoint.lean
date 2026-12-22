module

public import Desingularization.LogResolution.PurelyInseparableApproximation.PBasisResidueExpansion
public import Desingularization.LogResolution.PurelyInseparableApproximation.UnitBallResidueRing
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ReductionRelation
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisPowSpan
public import Desingularization.LogResolution.FFiniteResolution.PBasis.NormalizedGroundChange

@[expose] public section

section PBasisDescentData

open scoped NNReal Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem existsReductionRelation (p : ℕ) [Fact p.Prime] : ExistsReductionRelation.{u} p :=
  existsReductionRelation_of_existsRingPBasisGenerators p (existsRingPBasisGenerators p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.existsSeparableDenseModel_normed p)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def descentDataOfPBasis (T : SettingWithHull p η n n' j m) (y : Fin m → K)
    (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb y)) : DenseModelData p (T.K'.comap T.KK.subtype) K where
  kst := T.an.kst
  e0 := T.an.e0
  e'' := T.an.e''
  s0 := T.an.s0
  ss := T.an.ss
  pbst := T.an.pbst
  fg := T.an.fin
  l := T.l
  m := m
  tb := T.tb
  y := y
  pb := hy
  s0_tb := T.s0_mem
  x := (η : K →+* P).codRestrict T.KK T.L_le
  x_tb := fun i => T.B₀_le _ (by rw [T.B0_eq]; exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  al := (Subfield.inclusion T.le₂).comp T.an.al
  al_mem := fun c => (T.an.al c).2
  al_le := fun c => T.an.al_le c
  al_s0 := fun i => Subtype.ext (T.an.al_s0 i)
  ρ0 := T.an.ρ0
  ρ0_lt := T.an.ρ0_lt
  al_lnk := fun c => T.an.al_lnk c

theorem mem_descentDataOfPBasis_completedCompositum (T : SettingWithHull p η n n' j m) (y : Fin m → K) (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb y))
    (w : T.KK) (hw : (w : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) : w ∈ (descentDataOfPBasis T y hy).completedCompositum := by
  show w ∈ closure (_ : Set T.KK)
  apply subset_closure
  have hle : T.K' ⊔ η.fieldRange.toSubfield ≤ (Subfield.closure
      (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (descentDataOfPBasis T y hy).x)).map T.KK.subtype := by
    refine sup_le (fun a ha => ⟨⟨a, T.le₂ ha⟩, Subfield.subset_closure (Or.inl ha), rfl⟩) ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨⟨η h, T.L_le h⟩, Subfield.subset_closure (Or.inr ⟨h, rfl⟩), rfl⟩
  obtain ⟨w', hw', hww⟩ := hle hw
  have hweq : w' = w := Subtype.ext hww
  rw [← hweq]
  exact hw'

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end PBasisDescentData

section ResidueAlgebraicIndependence

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [LinearOrder σ] [Finite σ]
  {p : ℕ} [Fact p.Prime] [CharP Q p]

lemma charP_residueFractionField : CharP (ResidueFractionField σ Q) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have h0 : (p : integralSeriesSubring σ Q) = 0 := by
    apply Subtype.ext
    show ((p : integralSeriesSubring σ Q) : MvPowerSeries σ Q) = 0
    rw [Subring.coe_natCast, ← map_natCast (C (σ := σ) (R := Q)), CharP.cast_eq_zero, map_zero]
  rw [← map_natCast (reduction σ Q), h0, map_zero]

lemma charP_subfield (S : Subfield (ResidueFractionField σ Q)) : CharP S p := by
  haveI := charP_residueFractionField (σ := σ) (Q := Q) (p := p)
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  exact S.subtype.injective (by rw [map_natCast, map_zero]; exact CharP.cast_eq_zero _ p)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

set_option maxHeartbeats 1000000 in
theorem isAlgebraic_residue_of_algebraicIndependent [Fact p.Prime] [CharP P p] (T : SettingWithHull p η n n' j m) (E : BigIsometricExtension k P) (Y : Fin m → T.KK)
    (hYL : ∀ l, (Y l : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1)
    (hy0 : AlgebraicIndependent (residueSubfield T.toUltrametricSetting E T.K' T.le₂) (fun l => residue T.toUltrametricSetting E (Y l)))
    (x : T.KK) (hxL : (x : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hx : ‖(x : P)‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueSubfield T.toUltrametricSetting E T.K' T.le₂)
      (Set.range fun l => residue T.toUltrametricSetting E (Y l))) (residue T.toUltrametricSetting E x) := by
  classical
  by_contra htr
  have hopt := AlgebraicIndependent.option_iff.2 ⟨hy0, htr⟩
  set zK : Option (Fin m) → T.KK := fun o => o.elim x Y with hzK
  have hzKn : ∀ o, ‖(zK o : P)‖ ≤ 1 := by
    rintro (_ | l)
    · exact hx
    · exact hYn l
  have hzKL : ∀ o, (zK o : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := by
    rintro (_ | l)
    · exact hxL
    · exact hYL l
  have hopt' : AlgebraicIndependent (residueSubfield T.toUltrametricSetting E T.K' T.le₂) (fun o => residue T.toUltrametricSetting E (zK o)) := by
    convert hopt using 1
    funext o; cases o <;> rfl
  have hind := hopt'.comp (finSuccEquiv m) (finSuccEquiv m).injective
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  haveI : CompleteSpace T.KK := by exact T.closed.completeSpace_coe
  haveI : CharP T.KK p := (RingHom.charP_iff_charP T.KK.subtype p).2 inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  have hK'c : IsClosed ((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) := by
    haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
    exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed.preimage continuous_subtype_val
  obtain ⟨y, hy⟩ := T.ysep
  set a : Fin (m + 1) → T.KK := fun i => zK (finSuccEquiv m i) with ha
  have han : ∀ i, ‖(a i : P)‖ ≤ 1 := fun i => hzKn _
  have hCT' : ∃ Gp : MvPolynomial (Fin (m + 1)) T.KK,
      (∀ I, Gp.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖Gp.coeff I‖ ≤ 1) ∧ (∃ I, ‖Gp.coeff I‖ = 1) ∧
        ‖MvPolynomial.eval a Gp‖ < 1 :=
    (existsReductionRelation p) T.KK (T.K'.comap T.KK.subtype) hK'c K (descentDataOfPBasis T y hy) a (fun i => ⟨mem_descentDataOfPBasis_completedCompositum T y hy _ (hzKL _), han i⟩)
  obtain ⟨Gp, hGc, ⟨I₁, hI₁⟩, hGlt⟩ := hCT'
  set cK : (Fin (m + 1) →₀ ℕ) → T.KK := fun I => Gp.coeff I with hcKdef
  have hc1 : ∀ I, ‖(cK I : P)‖ ≤ 1 := fun I => (hGc I).2
  have hcK' : ∀ I, (cK I : P) ∈ T.K' := fun I => (hGc I).1
  have hmon : ∀ I : Fin (m + 1) →₀ ℕ, ‖(((∏ i, a i ^ I i) : T.KK) : P)‖ ≤ 1 ∧
      residue T.toUltrametricSetting E (∏ i, a i ^ I i) = ∏ i, residue T.toUltrametricSetting E (a i) ^ I i := fun I => by
    obtain ⟨h1, h2⟩ := residue_prod T.toUltrametricSetting E Finset.univ (fun i => a i ^ I i)
      (fun i _ => (residue_pow T.toUltrametricSetting E _ (han i) _).1)
    exact ⟨h1, by rw [h2]; exact Finset.prod_congr rfl fun i _ => (residue_pow T.toUltrametricSetting E _ (han i) _).2⟩
  have hterm : ∀ I : Fin (m + 1) →₀ ℕ, ‖((cK I * ∏ i, a i ^ I i : T.KK) : P)‖ ≤ 1 ∧
      residue T.toUltrametricSetting E (cK I * ∏ i, a i ^ I i) = residue T.toUltrametricSetting E (cK I) * ∏ i, residue T.toUltrametricSetting E (a i) ^ I i :=
    fun I => ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hc1 I) (hmon I).1,
      by rw [residue_mul T.toUltrametricSetting E (hc1 I) (hmon I).1, (hmon I).2]⟩
  have hsum := residue_sum T.toUltrametricSetting E Gp.support (fun I => cK I * ∏ i, a i ^ I i) fun I _ => (hterm I).1
  have hSKe : (∑ I ∈ Gp.support, cK I * ∏ i, a i ^ I i) = MvPolynomial.eval a Gp := by
    rw [MvPolynomial.eval_eq']
  have hlt : ‖((∑ I ∈ Gp.support, cK I * ∏ i, a i ^ I i : T.KK) : P)‖ < 1 := by
    rw [hSKe]; exact hGlt
  have hrt0 := (residue_eq_zero_iff T.toUltrametricSetting E hsum.1).2 hlt
  have hrtSK : (0 : ResidueFractionField (Fin n ⊕ Fin n') E.Q) =
      ∑ I ∈ Gp.support, residue T.toUltrametricSetting E (cK I) * ∏ i, residue T.toUltrametricSetting E (a i) ^ I i := by
    rw [← hrt0, hsum.2]; exact Finset.sum_congr rfl fun I _ => (hterm I).2
  have hmemc : ∀ I, residue T.toUltrametricSetting E (cK I) ∈ residueSubfield T.toUltrametricSetting E T.K' T.le₂ := fun I =>
    residue_mem_residueSubfield T.toUltrametricSetting E T.le₂ (hcK' I) (hc1 I)
  set Fb : MvPolynomial (Fin (m + 1)) (residueSubfield T.toUltrametricSetting E T.K' T.le₂) :=
    ∑ I ∈ Gp.support, MvPolynomial.monomial I ⟨residue T.toUltrametricSetting E (cK I), hmemc I⟩ with hFb
  have hFb0 : MvPolynomial.aeval ((fun o => residue T.toUltrametricSetting E (zK o)) ∘ (finSuccEquiv m)) Fb = 0 := by
    rw [hrtSK]
    simp only [Fb, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    exact Finset.sum_congr rfl fun I _ => rfl
  have hI₁s : I₁ ∈ Gp.support := MvPolynomial.mem_support_iff.2 fun h => by
    rw [h, norm_zero] at hI₁; exact zero_ne_one hI₁
  have hcoef : AddMonoidAlgebra.coeff Fb I₁ = ⟨residue T.toUltrametricSetting E (cK I₁), hmemc I₁⟩ := by
    rw [hFb, MvPolynomial.coeff_sum, Finset.sum_eq_single I₁
      (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
      (fun h => absurd hI₁s h), MvPolynomial.coeff_monomial, if_pos rfl]
  have hFbne : Fb ≠ 0 := by
    intro h
    rw [h, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hcoef
    have h3 : (0 : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = residue T.toUltrametricSetting E (cK I₁) := congrArg Subtype.val hcoef
    have h4 := (residue_eq_zero_iff T.toUltrametricSetting E (hc1 I₁)).1 h3.symm
    have h5 : ‖(cK I₁ : P)‖ = 1 := hI₁
    linarith
  exact hFbne (algebraicIndependent_iff.1 hind Fb hFb0)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

theorem linearIndependent_pow_char [Fact p.Prime] (hp : 0 < p) (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P) [CharP E.Q p]
    (hTaylorFactors : TaylorFactorsThroughSubst k p) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) c))
    (r : ℕ) (b : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q) (hbB : ∀ i, b i ∈ substResidueClosure T E hp)
    (hb : LinearIndependent (residueSubfield T E T.K' T.le₂) b) :
    LinearIndependent (residueSubfield T E T.K' T.le₂) (fun i => b i ^ p) := by
  classical
  haveI := charP_residueFractionField (σ := Fin n ⊕ Fin n') (Q := E.Q) (p := p)
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g hg i
  choose x hxK hx hxe using fun i => (g i).2
  choose a ha hae using fun i => exists_residue_eq_sum_pBasisElem_mul_pow T E hp (hxK i) (hx i)
  set w : (Fin j → Fin p) → ResidueFractionField (Fin n ⊕ Fin n') E.Q := fun I => ∑ i, residue T E (a i I) * b i with hw_def
  have hw : ∀ I, w I ∈ substResidueClosure T E hp := fun I =>
    Subfield.sum_mem _ fun i _ => Subfield.mul_mem _
      (residue_mem_substResidueClosure T E hp hTaylorFactors hbig (ha i I).1 (ha i I).2) (hbB i)
  have hg' : ∑ i, ((g i : residueSubfield T E T.K' T.le₂) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) * b i ^ p = 0 := by
    have := hg
    simp only [Algebra.smul_def] at this
    exact this
  have key : ∑ I, (∏ l, residue T E (pBasisElem T l) ^ (I l : ℕ)) * w I ^ p = 0 := by
    rw [← hg']
    simp only [hw_def, sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hxe i, hae i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hw0 := eq_zero_of_sum_pBasisElem_mul_pow_eq_zero T E hp hiso w hw key
  have hai : ∀ I i, residue T E (a i I) = 0 := fun I => by
    have h := hb (fun i => ⟨residue T E (a i I), residue_mem_residueSubfield T E T.le₂ (ha i I).1 (ha i I).2⟩) (by
      have := hw0 I
      rw [hw_def] at this
      simp only [Algebra.smul_def]
      exact this)
    intro i
    have := congrArg Subtype.val (h i)
    simpa using this
  apply Subtype.ext
  show (g i : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = 0
  rw [← hxe i, hae i]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [hai I i, zero_pow hp.ne', mul_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

lemma isIntegralSeries_sum {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {ι : Type*}
    (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, IsIntegralSeries (f i)) : IsIntegralSeries (∑ i ∈ s, f i) :=
  fun J => by
    rw [map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi J

theorem supNorm_le_supNorm_sum_mul_taylorOverExtension (hp : 0 < p) (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) c))
    {r : ℕ} (yb : Fin r → T.KK) (hybn : ∀ s, ‖(yb s : P)‖ ≤ 1)
    (hB : ∀ β : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ substResidueClosure T E hp) →
      ∑ s, β s * residue T E (yb s) = 0 → ∀ s, β s = 0)
    (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (s₀ : Fin r) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c s₀) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (extendedSubstSeries T E) (c b) * taylorOverExtension T E (yb b)) := by
  classical
  obtain ⟨s₁, -, hs₁⟩ := Finset.univ.exists_max_image (fun s => Desingularization.NonarchimedeanAnalysis.supNorm (c s)) ⟨s₀, Finset.mem_univ _⟩
  set M := Desingularization.NonarchimedeanAnalysis.supNorm (c s₁)
  set F := ∑ b, subst (extendedSubstSeries T E) (c b) * taylorOverExtension T E (yb b) with hF
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
    (hasBoundedCoeffs_subst _ (constantCoeff_extendedSubstSeries T E) (isIntegralSeries_extendedSubstSeries T E hp) (hc b)) ⟨1, isIntegralSeries_taylorOverExtension T E (hybn b)⟩
  refine le_trans (hs₁ s₀ (Finset.mem_univ _)) ?_
  by_contra hlt
  push Not at hlt
  have hM0 : 0 < M := lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hlt
  obtain ⟨lam, hlam⟩ := E.big.onto M hM0.le
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; linarith
  set c' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun b => lam⁻¹ • c b
  have hc' : ∀ b, IsIntegralSeries (c' b) := fun b I => by
    simp only [c', coeff_smul, norm_mul, norm_inv, hlam]
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hc b) I).trans (hs₁ b (Finset.mem_univ _))
  have hsq : ∀ b, IsIntegralSeries (subst (extendedSubstSeries T E) (c' b)) := fun b => isIntegralSeries_subst_extendedSubstSeries T E hp (hc' b)
  have hF' : (∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b)) = lam⁻¹ • F := by
    rw [hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_mul_assoc, ← coe_substAlgHom hs, map_smul]
  have hF'I : IsIntegralSeries (∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b)) :=
    isIntegralSeries_sum _ _ fun b _ => isIntegralSeries_mul (hsq b) (isIntegralSeries_taylorOverExtension T E (hybn b))
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b)) < 1 := by
    rw [hF', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hFb, norm_inv, hlam, inv_mul_lt_iff₀ hM0, mul_one]; exact hlt
  set Fi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q := ∑ b, (⟨_, hsq b⟩ : integralSeriesSubring _ _) * ⟨_, isIntegralSeries_taylorOverExtension T E (hybn b)⟩
  have hFi : (Fi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = ∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b) := by
    rw [← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, Subring.subtype_apply]
  have hred : reduction _ _ Fi = 0 := by rw [reduction_eq_zero_iff, hFi]; exact hsup
  have hred' : ∑ b, reduction _ _ ⟨_, hsq b⟩ * residue T E (yb b) = 0 := by
    rw [← hred, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, residue_eq_reduction T E (hybn b)]
  have hβ := hB (fun b => reduction _ _ ⟨_, hsq b⟩) (fun b => Subfield.subset_closure ⟨c' b, hc' b, rfl⟩) hred' s₁
  rw [reduction_eq_zero_iff] at hβ
  have h1 := hiso (c' s₁) ⟨1, hc' s₁⟩
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (c' s₁) = 1 := by
    simp only [c']; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hc s₁), norm_inv, hlam]; exact inv_mul_cancel₀ hM0.ne'
  have : Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) (c' s₁)) < 1 := hβ
  linarith

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end ResidueAlgebraicIndependence

section TaylorSpanResidueVanishing

open scoped NNReal Topology
open MvPowerSeries Filter

universe u

namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem supNorm_le_supNorm_sum_mul_prod_taylor_pow (hp : 0 < p) (hTP : TaylorPointsDetermined k p) (hRF : RestrictionIsometricRingHom k p)
    (T : SettingWithHull p η n n' j m) (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hyS : ∀ l, y l ∈ Submodule.span T.K' (Set.range T.H.ex)) (hyI : ∀ l, CoeffNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (Y : Fin m → T.KK) (hY : ∀ l, T.restrictTaylor (Y l) = y l) (E : BigIsometricExtension k P)
    (s : Finset (Fin m →₀ ℕ)) (c : (Fin m →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I))
    (I₀ : Fin m →₀ ℕ) (hI₀ : I₀ ∈ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c I₀) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ J ∈ s, subst (fun i => map (E.i : P →+* E.Q) (T.st i)) (c J) *
      ∏ l, map (E.i : P →+* E.Q) (T.taylor (Y l)) ^ J l) := by
  classical
  letI := sumLinearOrder n n'
  have hbig := E.big
  haveI : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  haveI : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E.Q)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hon := hbig.onto
  set ι : P →+* E.Q := (E.i : P →+* E.Q) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := E.iso
  obtain ⟨hRadd, hRbdd, hRK', -, -⟩ := hRF K P η n n' j m T
  have hTPT := hTP K P η n n' j T.toUltrametricSetting T.big E
  set st' : Fin j → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun i => map ι (T.st i) with hst'
  have htayI : ∀ (x : T.KK) I, ‖coeff I (map ι (T.taylor x))‖ ≤ ‖(x : P)‖ := fun x I => by
    rw [coeff_map, hι]; exact T.norm_coeff_taylor_le x I
  have htayB : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (T.taylor x)) := fun x => ⟨_, htayI x⟩
  have htayC : ∀ x : T.KK, constantCoeff (map ι (T.taylor x)) = ι x := fun x => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor]
  have hstE : ∀ i, st' i = map ι (T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩) - C (ι (T.u i)) := fun i => by
    simp only [hst', T.st_eq, map_sub, map_C]
  have hst0 : ∀ i, constantCoeff (st' i) = 0 := fun i => by
    rw [hstE, map_sub, htayC, constantCoeff_C, sub_self]
  have hst1 : ∀ i, IsIntegralSeries (st' i) := fun i I => by
    rw [hstE, map_sub, coeff_C]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, htayC, sub_self, norm_zero]; exact zero_le_one
    · rw [sub_zero]
      exact (htayI _ I).trans ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ J ∈ s, subst st' (c J) * ∏ l, map ι (T.taylor (Y l)) ^ J l) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _)
  refine le_of_forall_lt fun ρ hρ => ?_
  obtain ⟨z, hz, hzρ⟩ := exists_lt_norm_evalTsum_of_lt_supNorm hon (hc I₀) hρ
  obtain ⟨a, ha, haz⟩ := T.st_surj E z hz
  obtain ⟨g, hg, hga⟩ := hTPT.1 a ha
  have hgn := norm_map_of_trivialOnGraded hg
  have hgsn : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hgn, AlgEquiv.apply_symm_apply]
  set d : (Fin m →₀ ℕ) → E.Q := fun J => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (c J)) with hd
  set yQ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun l => map ι (y l) with hyQ
  have hyQI : ∀ l, IsIntegralSeries (yQ l) := fun l I => by rw [hyQ, coeff_map, hι]; exact hyI l I
  set Gd : MvPolynomial (Fin m) E.Q := ∑ J ∈ s, MvPolynomial.monomial J (d J) with hGd
  have hGd0 : AddMonoidAlgebra.coeff Gd I₀ = d I₀ := by
    simp only [hGd, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      if_pos hI₀]
  have hind' := norm_coeff_le_supNorm_aeval_map ι hι y (fun l => isRestricted_of_mem_span_expansion T (hyS l)) hyI hind Gd I₀
  rw [hGd0, hd, hgsn] at hind'
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval yQ Gd) := hasBoundedCoeffs_aeval (fun l => hasBoundedCoeffs_of_isIntegralSeries (hyQI l)) Gd
  obtain ⟨ζ, hζ, hζρ⟩ := exists_lt_norm_evalTsum_of_lt_supNorm hon hGb (lt_of_lt_of_le hzρ hind')
  obtain ⟨r, hr0, hr1, hrζ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hζ
  obtain ⟨ra, hra0, hra1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hresI : ∀ (x : T.KK) I, ‖coeff I (map ι (T.restrictTaylor x))‖ ≤ ‖(x : P)‖ := fun x I => by
    rw [coeff_map, hι]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hRbdd x).1 I).trans (le_of_eq (hRbdd x).2.2)
  have hresB : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (T.restrictTaylor x)) := fun x => ⟨_, hresI x⟩
  have hresK : ∀ x : T.KK, x.1 ∈ T.K' → Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) = ι x := fun x hx => by
    rw [hRK' x hx, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  let ψ : T.KK →+* E.Q :=
    { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x))
      map_one' := by
        have := hresK 1 T.K'.one_mem
        simpa using this
      map_mul' := fun x x' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor (x * x'))) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) * Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x'))
        rw [(hRadd x x').2, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hζ (hresB x) (hresB x')]
      map_zero' := by
        have := hresK 0 T.K'.zero_mem
        simpa using this
      map_add' := fun x x' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor (x + x'))) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) + Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x'))
        rw [(hRadd x x').1, map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hζ (hresB x) (hresB x')] }
  have hψ : ∀ x : T.KK, ψ x = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) := fun x => rfl
  have hψb : ∀ x : T.KK, ‖ψ x - ι x‖ ≤ ‖(x : P)‖ * r := fun x => by
    have := norm_evalTsum_sub_constantCoeff_le hr0 hr1 hrζ (norm_nonneg _) (hresI x)
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      (hRbdd x).2.1] at this
  have hgab : ∀ x : T.KK, ‖g (ι x) - ι x‖ ≤ ‖(x : P)‖ * ra := fun x => by
    have := norm_evalTsum_sub_constantCoeff_le hra0 hra1 hra (norm_nonneg _) (htayI x)
    rw [htayC] at this
    have e : g (ι x) = Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (T.taylor x)) := hga x
    rw [e]; exact this
  set φ : T.KK →+* E.Q := (g : E.Q →+* E.Q).comp ψ with hφdef
  set cc := max r ra
  have hcc : cc < 1 := max_lt hr1 hra1
  have hφb : ∀ x : T.KK, ‖φ x - E.i x‖ ≤ cc * ‖(x : P)‖ := fun x => by
    have e : φ x - E.i x = g (ψ x - ι x) + (g (ι x) - ι x) := by
      rw [map_sub]
      show g (ψ x) - ι x = g (ψ x) - g (ι x) + (g (ι x) - ι x)
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hgn]
      refine (hψb x).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · refine (hgab x).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hφt := hTPT.2 φ cc hcc hφb
  set b : Fin n ⊕ Fin n' → E.Q := fun i => φ (T.ε i) - E.i (T.ε i) with hbdef
  have hb : ∀ i, ‖b i‖ < 1 := fun i => by
    refine lt_of_le_of_lt (hφb (T.ε i)) ?_
    calc cc * ‖((T.ε i : T.KK) : P)‖ ≤ cc * 1 :=
          mul_le_mul_of_nonneg_left (norm_ambientCoords_le_one hp T.toUltrametricSetting i) (le_trans hr0 (le_max_left _ _))
      _ < 1 := by rw [mul_one]; exact hcc
  have hbt : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι (T.taylor x)) = g (ψ x) := fun x => (hφt x).symm
  have e_st : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum b (st' i) = z i := fun i => by
    have e1 : g (ι ((⟨T.u i, T.le₂ (T.u i).2⟩ : T.KK) : P)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩)) := hga ⟨T.u i, T.le₂ (T.u i).2⟩
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum a (st' i) = z i := haz i
    rw [← e2, hstE, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (htayB _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hbt, hψ, hresK _ (T.u i).2,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha (htayB _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← e1]
  have e_Y : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι (T.taylor (Y l))) = g (Desingularization.NonarchimedeanAnalysis.evalTsum ζ (yQ l)) := fun l => by
    rw [hbt, hψ, hY l]
  have e_c : ∀ J, Desingularization.NonarchimedeanAnalysis.evalTsum b (subst st' (c J)) = g (d J) := fun J => by
    rw [evalTsum_subst hst0 hst1 hb (hc J)]
    simp only [e_st, hd, AlgEquiv.apply_symm_apply]
  have e_F : Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ J ∈ s, subst st' (c J) * ∏ l, map ι (T.taylor (Y l)) ^ J l) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum ζ (MvPolynomial.aeval yQ Gd)) := by
    rw [evalTsum_sum hb _ _ fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _)]
    rw [(hasBoundedCoeffs_aeval_and_evalTsum_aeval hζ (fun l => hasBoundedCoeffs_of_isIntegralSeries (hyQI l)) Gd).2]
    simp only [hGd, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hasBoundedCoeffs_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _), e_c,
      evalTsum_prod hb _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hb (htayB _), e_Y, map_mul, map_prod, map_pow, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hfin := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun i => (hb i).le) _ hFb
  rw [e_F, hgn] at hfin
  exact lt_of_lt_of_le hζρ hfin

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma exists_restrictTaylor_eq_of_mem_span (hRF : RestrictionIsometricRingHom k p) (T : SettingWithHull p η n n' j m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) :
    ∃ x : T.KK, (x : P) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) ∧ T.restrictTaylor x = f := by
  obtain ⟨hRadd, -, hRK', -, -⟩ := hRF K P η n n' j m T
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨h', rfl⟩ := hg
    refine ⟨⟨η h'.1, T.L_le h'.1⟩, Subring.subset_closure (Or.inr ⟨h'.1, rfl⟩), ?_⟩
    exact T.lift_L h'.1
  | zero =>
    refine ⟨0, Subring.zero_mem _, ?_⟩
    rw [hRK' 0 T.K'.zero_mem]; simp
  | add g g' _ _ hg hg' =>
    obtain ⟨x, hx, rfl⟩ := hg
    obtain ⟨x', hx', rfl⟩ := hg'
    exact ⟨x + x', Subring.add_mem _ hx hx', (hRadd x x').1⟩
  | smul c g _ hg =>
    obtain ⟨x, hx, rfl⟩ := hg
    refine ⟨⟨(c : P), T.le₂ c.2⟩ * x, Subring.mul_mem _ (Subring.subset_closure (Or.inl c.2)) hx, ?_⟩
    rw [(hRadd _ _).2, hRK' _ c.2, Subfield.smul_def, MvPowerSeries.smul_eq_C_mul]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

set_option maxHeartbeats 1000000 in
theorem eq_zero_of_aeval_residue_eq_zero (hp : 0 < p) (hTP : TaylorPointsDetermined k p) (hRF : RestrictionIsometricRingHom k p)
    (T : SettingWithHull p η n n' j m) (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hyS : ∀ l, y l ∈ Submodule.span T.K' (Set.range T.H.ex)) (hyI : ∀ l, CoeffNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (Y : Fin m → T.KK) (hY : ∀ l, T.restrictTaylor (Y l) = y l) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1) (E : BigIsometricExtension k P)
    (pB : MvPolynomial (Fin m) (substResidueClosure T.toUltrametricSetting E hp))
    (h0 : MvPolynomial.aeval (fun l => residue T.toUltrametricSetting E (Y l)) pB = 0) : pB = 0 := by
  classical
  set s := pB.support
  obtain ⟨d, hdS, hd0, hd⟩ := exists_mul_mem_of_mem_subfieldClosure (substResidueSubring T.toUltrametricSetting E hp) s
    (fun I => ((AddMonoidAlgebra.coeff pB I : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q))
    (fun I _ => (AddMonoidAlgebra.coeff pB I).2)
  have hch : ∀ I, ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, IsIntegralSeries f ∧ (I ∈ s → ∃ hf : IsIntegralSeries f,
      reduction _ _ ⟨subst (extendedSubstSeries T.toUltrametricSetting E) f, isIntegralSeries_subst_extendedSubstSeries _ _ hp hf⟩ = d * ((AddMonoidAlgebra.coeff pB I : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q)) := by
    intro I
    by_cases hI : I ∈ s
    · obtain ⟨f, hf, he⟩ := hd I hI
      exact ⟨f, hf, fun _ => ⟨hf, he⟩⟩
    · exact ⟨0, fun J => by simp, fun h => absurd h hI⟩
  choose c hcI hce using hch
  have hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I) := fun I => ⟨1, hcI I⟩
  have hYint : ∀ l, IsIntegralSeries (taylorOverExtension T.toUltrametricSetting E (Y l)) := fun l => isIntegralSeries_taylorOverExtension _ _ (hYn l)
  have hsqI : ∀ I, IsIntegralSeries (subst (extendedSubstSeries T.toUltrametricSetting E) (c I)) := fun I => isIntegralSeries_subst_extendedSubstSeries _ _ hp (hcI I)
  set G : MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    ∑ I ∈ s, subst (extendedSubstSeries T.toUltrametricSetting E) (c I) * ∏ l, taylorOverExtension T.toUltrametricSetting E (Y l) ^ I l with hG
  set Gi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q :=
    ∑ I ∈ s, (⟨_, hsqI I⟩ : integralSeriesSubring _ _) * ∏ l, (⟨_, hYint l⟩ : integralSeriesSubring _ _) ^ I l with hGi
  have hGG : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = G := by
    rw [hGi, hG, ← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
  have key : reduction _ _ Gi = d * MvPolynomial.aeval (fun l => residue T.toUltrametricSetting E (Y l)) pB := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, hGi, map_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [map_mul, map_prod, ← mul_assoc]
    have e1 : reduction _ _ ⟨subst (extendedSubstSeries T.toUltrametricSetting E) (c I), hsqI I⟩ = d * ((AddMonoidAlgebra.coeff pB I : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) := by
      obtain ⟨hf, he⟩ := hce I hI; exact he
    refine congrArg₂ (· * ·) (e1.trans rfl) (Finset.prod_congr rfl fun l _ => ?_)
    rw [map_pow, residue_eq_reduction _ _ (hYn l)]
  rw [h0, mul_zero, reduction_eq_zero_iff, hGG] at key
  have hsmall : ∀ I ∈ s, Desingularization.NonarchimedeanAnalysis.supNorm (c I) < 1 := fun I hI =>
    lt_of_le_of_lt (supNorm_le_supNorm_sum_mul_prod_taylor_pow hp hTP hRF T y hyS hyI hind Y hY E s c hc I hI) key
  refine MvPolynomial.ext _ _ fun I => ?_
  rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]
  by_cases hI : I ∈ s
  · obtain ⟨hf, he⟩ := hce I hI
    have hz : reduction _ _ ⟨subst (extendedSubstSeries T.toUltrametricSetting E) (c I), isIntegralSeries_subst_extendedSubstSeries _ _ hp hf⟩ = 0 := by
      rw [reduction_eq_zero_iff]
      exact lt_of_le_of_lt (supNorm_subst_le _ (constantCoeff_extendedSubstSeries _ _) (isIntegralSeries_extendedSubstSeries _ _ hp) (hc I)) (hsmall I hI)
    have h2 : d * ((AddMonoidAlgebra.coeff pB I : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = 0 :=
      he.symm.trans hz
    have h3 := (mul_eq_zero.1 h2).resolve_left hd0
    exact_mod_cast h3
  · exact MvPolynomial.notMem_support_iff.1 hI

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end TaylorSpanResidueVanishing

section OrthonormalityOfLinearDisjoint

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem forallOrthonormal_of_linearDisjoint {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLD : LinearDisjointOfPrimaryOfSeparable.{u} p) (hTaylorFactors : TaylorFactorsThroughSubst k p) (hTP : TaylorPointsDetermined k p) (hRF : RestrictionIsometricRingHom k p) :
    ForallOrthonormal k p := by
  intro K P _ _ _ _ _ η n n' j m T
  intro r yb hyb horth E c hc s₀
  classical
  letI := sumLinearOrder n n'
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨y, hyS, hind⟩ := T.indep
  choose Y hYc hY using fun l => exists_restrictTaylor_eq_of_mem_span hRF T (hyS l).1
  obtain ⟨-, hRbdd, -, -, -⟩ := hRF K P η n n' j m T
  have hYn : ∀ l, ‖(Y l : P)‖ ≤ 1 := fun l => by
    have h1 := (hRbdd (Y l)).2.2
    rw [hY l] at h1
    have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (y l) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hyS l).2
    exact le_of_eq_of_le h1.symm h2
  have hsupKK := coeffField_sup_fieldRange_le_ambientField T.toUltrametricSetting
  have hclos : ∀ x : P, x ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) →
      x ∈ T.K' ⊔ η.fieldRange.toSubfield := fun x hx => by
    have hle : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤
        (T.K' ⊔ η.fieldRange.toSubfield).toSubring := by
      rw [Subring.closure_le]
      refine Set.union_subset (fun z hz => (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hz) ?_
      rintro _ ⟨h, rfl⟩
      exact (le_sup_right : η.fieldRange.toSubfield ≤ T.K' ⊔ η.fieldRange.toSubfield) ⟨h, rfl⟩
    exact hle hx
  have hYL : ∀ l, (Y l : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := fun l => hclos _ (hYc l)
  have hiso : ∀ cc : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs cc → Desingularization.NonarchimedeanAnalysis.supNorm cc ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T.toUltrametricSetting E) cc) :=
    fun cc hcc => by
      have := supNorm_le_supNorm_sum_mul_prod_taylor_pow hp hTP hRF T y (fun l => (hyS l).1) (fun l => (hyS l).2) hind Y hY E
        {0} (fun _ => cc) (fun _ => hcc) 0 (Finset.mem_singleton_self 0)
      simp only [Finset.sum_singleton, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one, mul_one] at this
      exact this
  set k0S := residueSubfield T.toUltrametricSetting E T.K' T.le₂ with hk0S
  set AS := residueSubfield T.toUltrametricSetting E (T.K' ⊔ η.fieldRange.toSubfield) hsupKK with hAS
  set BS' := substResidueClosure T.toUltrametricSetting E hp with hBS'
  have hk0A : k0S ≤ AS := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact ⟨x, (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hxL, hx, rfl⟩
  have hk0B : k0S ≤ BS' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact residue_mem_substResidueClosure T.toUltrametricSetting E hp hTaylorFactors T.big hxL hx
  haveI : CharP k0S p := charP_subfield k0S
  set A : IntermediateField k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q) :=
    AS.toIntermediateField (fun x => hk0A x.2) with hA
  set B : IntermediateField k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q) :=
    BS'.toIntermediateField (fun x => hk0B x.2) with hB
  set yr : Fin m → ResidueFractionField (Fin n ⊕ Fin n') E.Q := fun l => residue T.toUltrametricSetting E (Y l) with hyr
  have hyA : ∀ l, yr l ∈ A := fun l => residue_mem_residueSubfield T.toUltrametricSetting E hsupKK (hYL l) (hYn l)
  have hyB : AlgebraicIndependent B yr := by
    rw [algebraicIndependent_iff]
    intro pB h0
    exact eq_zero_of_aeval_residue_eq_zero hp hTP hRF T y (fun l => (hyS l).1) (fun l => (hyS l).2) hind Y hY hYn E pB h0
  have hy0 : AlgebraicIndependent k0S yr :=
    AlgebraicIndependent.restrictScalars (R := k0S) (K := B) (algebraMap k0S B).injective hyB
  have hAalg : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k0S (Set.range yr)) a := by
    intro a ha
    obtain ⟨x, hxL, hx, rfl⟩ := (show a ∈ AS from ha)
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    exact isAlgebraic_residue_of_algebraicIndependent T E Y hYL hYn hy0 x hxL hx
  have hAsep : ∀ a ∈ A, IsSeparable k0S a → a ∈ (⊥ : IntermediateField k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q)) :=
    fun a ha hsep => IntermediateField.mem_bot.2 ⟨⟨a, mem_residueSubfield_of_isSeparable T.toUltrametricSetting E a ha hsep⟩, rfl⟩
  have hLDAB := hLD ↥k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q) A B m yr hyA hyB hAalg hAsep (by
    intro r' b hb
    have hb' : LinearIndependent k0S (fun i => ((b i : B) : ResidueFractionField (Fin n ⊕ Fin n') E.Q)) :=
      hb.map' (B.val.toLinearMap) (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have h2 := linearIndependent_pow_char hp T.toUltrametricSetting E hTaylorFactors T.big hiso r' (fun i => ((b i : B) : ResidueFractionField (Fin n ⊕ Fin n') E.Q))
      (fun i => (b i).2) hb'
    exact LinearIndependent.of_comp (B.val.toLinearMap) h2)
  have hyb1 : ∀ s, ∃ z : T.KK, (z : P) ∈ T.K' ⊔ η.fieldRange.toSubfield ∧ ‖(z : P)‖ ≤ 1 ∧
      residue T.toUltrametricSetting E z = residue T.toUltrametricSetting E (yb s) := fun s => by
    obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.1 (hyb s).1 1 one_pos
    have hzKK : z ∈ T.KK := by
      have hle : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring := by
        rw [Subring.closure_le]
        refine Set.union_subset (fun x hx => T.le₂ hx) ?_
        rintro _ ⟨h, rfl⟩; exact T.L_le h
      exact hle hz
    have hd : ‖((yb s : T.KK) : P) - z‖ < 1 := by rw [← dist_eq_norm]; exact hdz
    have hzn : ‖z‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max ((yb s : T.KK) : P) (-((yb s : T.KK) : P) + z)
      rw [add_neg_cancel_left] at this
      refine this.trans (max_le (hyb s).2 ?_)
      rw [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg]; exact hd.le
    refine ⟨⟨z, hzKK⟩, hclos z hz, hzn, ?_⟩
    exact (residue_eq_of_norm_sub_lt_one T.toUltrametricSetting E (hyb s).2 hzn hd).symm
  choose zb hzbL hzbn hzbe using hyb1
  set ab : Fin r → A := fun s => ⟨residue T.toUltrametricSetting E (yb s), ⟨zb s, hzbL s, hzbn s, hzbe s⟩⟩ with hab
  have hab_li : LinearIndependent k0S ab := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    choose x hxK hx hxe using fun s => (g s).2
    have hg' : ∑ s, residue T.toUltrametricSetting E (x s) * residue T.toUltrametricSetting E (yb s) = 0 := by
      have := congrArg Subtype.val hg
      rw [show (∑ s, residue T.toUltrametricSetting E (x s) * residue T.toUltrametricSetting E (yb s)) =
          ∑ s, ((g s : k0S) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) * residue T.toUltrametricSetting E (yb s) from
        Finset.sum_congr rfl fun s _ => by rw [hxe s]]
      simp [Algebra.smul_def, hab] at this
      exact this
    have hterm : ∀ s, ‖((x s * yb s : T.KK) : P)‖ ≤ 1 ∧
        residue T.toUltrametricSetting E (x s * yb s) = residue T.toUltrametricSetting E (x s) * residue T.toUltrametricSetting E (yb s) := fun s =>
      ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hx s) (hyb s).2, residue_mul T.toUltrametricSetting E (hx s) (hyb s).2⟩
    obtain ⟨hsn, hsr⟩ := residue_sum T.toUltrametricSetting E Finset.univ (fun s => x s * yb s) fun s _ => (hterm s).1
    have hsum0 : residue T.toUltrametricSetting E (∑ s, x s * yb s) = 0 := by
      rw [hsr, ← hg']; exact Finset.sum_congr rfl fun s _ => (hterm s).2
    rw [residue_eq_zero_iff T.toUltrametricSetting E hsn] at hsum0
    have hor := horth (fun s => ((x s : T.KK) : P)) (fun s => hxK s) s
    have hlt : ‖((x s : T.KK) : P)‖ < 1 := by
      refine lt_of_le_of_lt hor ?_
      have : ((∑ s, x s * yb s : T.KK) : P) = ∑ b, ((x b : T.KK) : P) * ((yb b : T.KK) : P) := by
        simp
      rw [← this]; exact hsum0
    apply Subtype.ext
    rw [← hxe s]
    exact (residue_eq_zero_iff T.toUltrametricSetting E (hx s)).2 hlt
  have hLI := hLDAB.linearIndependent_left hab_li
  have hBr : ∀ β : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ substResidueClosure T.toUltrametricSetting E hp) →
      ∑ s, β s * residue T.toUltrametricSetting E (yb s) = 0 → ∀ s, β s = 0 := by
    intro β hβ hsum s
    have h := Fintype.linearIndependent_iff.1 hLI (fun s => (⟨β s, hβ s⟩ : B)) (by
      simp only [Function.comp_apply, Algebra.smul_def]
      exact hsum) s
    exact congrArg Subtype.val h
  exact supNorm_le_supNorm_sum_mul_taylorOverExtension hp T.toUltrametricSetting E hiso yb (fun s => (hyb s).2) hBr c hc s₀

end Desingularization.LogResolution.DeckTransformations

end OrthonormalityOfLinearDisjoint
