module

public import Desingularization.LogResolution.OrthonormalFrames.RadicialSubstitution
public import Desingularization.LogResolution.ContractionFlows.FiberSystemOfTangentModel
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorCenterData
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
public import Desingularization.LogResolution.ContractionFlows.RelativePBasisSeparability

@[expose] public section

section FrobeniusRoot

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [CharP Q p] [PerfectRing Q p] {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}

noncomputable def frobeniusPreimage (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (e : ℕ)
    (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (f : O) : O :=
  ⟨Classical.choose (hroot f ((hO f).1 f.2)), (hO _).2 (Classical.choose_spec (hroot f ((hO f).1 f.2))).1⟩

variable (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g)

include hO hc in
lemma frobeniusPreimage_eq (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) : frobeniusPreimage hO e hroot f = g := by
  have hs := (Classical.choose_spec (hroot f ((hO f).1 f.2))).2
  apply Subtype.ext
  exact eq_of_subst_eq hc (Classical.choose_spec (hroot f ((hO f).1 f.2))).1 ((hO g).1 g.2)
    (hs.symm.trans h)

lemma pow_eq_subst_frobeniusPreimage (f : O) : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (frobeniusPreimage hO e hroot f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :=
  (Classical.choose_spec (hroot f ((hO f).1 f.2))).2

variable (ξ : O →+* Q)

noncomputable def frobeniusRoot (f : O) : Q := (iterateFrobeniusEquiv Q p e).symm (ξ (frobeniusPreimage hO e hroot f))

lemma frobeniusRoot_pow (f : O) : frobeniusRoot hO e hroot ξ f ^ p ^ e = ξ (frobeniusPreimage hO e hroot f) := by
  rw [frobeniusRoot, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

lemma eq_of_pow_char_pow_eq {x y : Q} (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  rw [← iterateFrobeniusEquiv_def, ← iterateFrobeniusEquiv_def] at h
  exact (iterateFrobeniusEquiv Q p e).injective h

include hc in
lemma frobeniusRoot_pow_eq_of_pow_eq_subst (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :
    frobeniusRoot hO e hroot ξ f ^ p ^ e = ξ g := by
  rw [frobeniusRoot_pow, frobeniusPreimage_eq hO hc e hroot f g h]

include hc in
noncomputable def frobeniusRootHom : O →+* Q where
  toFun := frobeniusRoot hO e hroot ξ
  map_one' := by
    apply eq_of_pow_char_pow_eq e
    rw [frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ 1 1 (by
      rw [OneMemClass.coe_one, one_pow, ← MvPowerSeries.substAlgHom_apply (hasSubst_of_isCoeffwiseInjectiveSubst hc), map_one]), map_one,
      one_pow]
  map_mul' f f' := by
    apply eq_of_pow_char_pow_eq e
    rw [mul_pow, frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ (f * f') (frobeniusPreimage hO e hroot f * frobeniusPreimage hO e hroot f') (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, subst_mul (hasSubst_of_isCoeffwiseInjectiveSubst hc), ← pow_eq_subst_frobeniusPreimage, ← pow_eq_subst_frobeniusPreimage,
        mul_pow]), map_mul, frobeniusRoot_pow, frobeniusRoot_pow]
  map_zero' := by
    apply eq_of_pow_char_pow_eq e
    rw [frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ 0 0 (by
      rw [ZeroMemClass.coe_zero, zero_pow (pow_pos hp.out.pos _).ne',
        ← MvPowerSeries.substAlgHom_apply (hasSubst_of_isCoeffwiseInjectiveSubst hc), map_zero]), map_zero, zero_pow (pow_pos hp.out.pos _).ne']
  map_add' f f' := by
    haveI := charP_polydiscSeries (n := n) (P := P) (p := p)
    apply eq_of_pow_char_pow_eq e
    rw [add_pow_char_pow, frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ (f + f') (frobeniusPreimage hO e hroot f + frobeniusPreimage hO e hroot f') (by
      rw [AddMemClass.coe_add, AddMemClass.coe_add, subst_add (hasSubst_of_isCoeffwiseInjectiveSubst hc), ← pow_eq_subst_frobeniusPreimage, ← pow_eq_subst_frobeniusPreimage,
        add_pow_char_pow]), map_add, frobeniusRoot_pow, frobeniusRoot_pow]

lemma frobeniusRootHom_apply (f : O) : frobeniusRootHom hO hc e hroot ξ f = frobeniusRoot hO e hroot ξ f := rfl

lemma frobeniusRootHom_pow_eq_of_pow_eq_subst (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :
    frobeniusRootHom hO hc e hroot ξ f ^ p ^ e = ξ g := frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ f g h

include hc in
lemma frobeniusRootHom_eq_of_eq_subst (f f' : O) (h : (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = subst c (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) : frobeniusRootHom hO hc e hroot ξ f' = ξ f := by
  apply eq_of_pow_char_pow_eq e
  rw [frobeniusRootHom_pow_eq_of_pow_eq_subst hO hc e hroot ξ f' (f ^ p ^ e) (by
    rw [h, SubmonoidClass.coe_pow, subst_pow (hasSubst_of_isCoeffwiseInjectiveSubst hc)]), map_pow]

lemma norm_frobeniusRootHom (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    ‖frobeniusRootHom hO hc e hroot ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have hb := (hO f).1 f.2
  have hg := (hO _).1 (frobeniusPreimage hO e hroot f).2
  rw [← pow_left_inj₀ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq, ← norm_pow, frobeniusRootHom_apply, frobeniusRoot_pow, hξ,
    ← supNorm_subst hc hg, ← pow_eq_subst_frobeniusPreimage, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hb]

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end FrobeniusRoot

section NoBaseVariables

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

variable {k : Type u} [Field k] {p : ℕ}

def withNoBaseVars {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n j : ℕ}
    {t : Fin n → K} (S : TangentModelData p ι t j) : TangentModelData p ι t 0 where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := fun m => absurd m.2 (Nat.not_lt_zero _)
  Φ := S.Φ
  vc := S.vc
  base := fun m => absurd m.2 (Nat.not_lt_zero _)

lemma baseSubfield_zero {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) : DeckTransformations.baseSubfield k t 0 = ⊥ := by
  unfold DeckTransformations.baseSubfield
  have hempty : t '' {m : Fin n | (m : ℕ) < 0} = ∅ := by
    ext x
    simp
  rw [hempty, IntermediateField.adjoin_empty]

theorem exists_fiberSystem_of_tangentModelData_zero (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : HasFinitePBasis K) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K)
    (ht : IsSeparatingBasis k t) (S : TangentModelData p η t 0) :
    ∃ (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (c : Fin (n - 0) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (verticalIndexEquiv n 0) I) (restrictToFiber (j := 0) (S.Φ h))) ∧
      IsFiberSystem (DeckTransformations.baseSubfield k t 0) (fun l => t (verticalIndexEquiv n 0 l).1) η Ψ ∧ ArtinSchreierFlows.IsRadicialSubst p c ∧
      (∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (h : Fin r → K),
        (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧ g = ∑ s, subst c (a s) * Ψ (h s) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n 0 S.a t S.M S.base_mem ht S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc
    (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp η S.M.val hsm)).2 0 _ yV hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = DeckTransformations.baseSubfield k t 0 := map_adjoin_eq_baseSubfield t S.M S.base_mem
  set e := verticalIndexEquiv n 0
  have hfib₀ : IsFiberSystem B (yV ∘ e) (η.comp S.M.val) (renameVars e Ψv) := isFiberSystem_renameVars e hfibv
  have hrel₀ : IsRelativePBasis B (yV ∘ e) := ArtinSchreierFlows.BaseChangeConjugation.isRelativePBasis_comp_equiv hrel e
  have hy' : IsRelativePBasis (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]
    exact isRelativePBasis_baseSubfield_of_isSeparatingBasis t ht 0
  obtain ⟨Ψ, c, hΨ, hc, hΨc, hlast⟩ := hFiberExtendsInsep S.M K P S.M.val (n - 0) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (renameVars e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀ hsm
  exact ⟨renameVars e Ψv, Ψ, c, fun h I => by rw [coeff_renameVars, hΨv], hmap ▸ hΨ, hc, hΨc, hlast⟩

theorem exists_isVirtualCoordinates_extending_seriesMap [Fact p.Prime] [CharP k p] (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration k p) (hFV : FiberSystemBaseChangeAndVolume k p)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K NNReal) (ι : K →ₐ[k] P) {n s : ℕ} (t : Fin n → K)
    (G : GroundField p K v) {e' : ℕ} (hv : ∀ g, ‖ι g‖ = v g) (hfr : ValuedPBasisFrame k p v G t s e') (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι)) {j : ℕ} (S : TangentModelData p ι t j) :
    ∃ (ΦL : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (c₀ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι ΦL ∧ ArtinSchreierFlows.IsRadicialSubst p c₀ ∧
      (∀ h : S.M, ΦL h = subst c₀ (S.Φ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (h : Fin r → K),
        (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧ g = ∑ s, subst c₀ (a s) * ΦL (h s) := by
  obtain ⟨Ψ₀, Ψ, c, hcoef, hfib, hc, hΨc, hlast⟩ :=
    exists_fiberSystem_of_tangentModelData_zero hSep hVC hFiberExtendsInsep ι (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hfr) hsm hP t (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) (withNoBaseVars S)
  have hΨ₀ : ∀ h, (Ψ₀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = S.Φ h := by
    intro h
    ext I
    rw [hcoef]
    show coeff (Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (verticalIndexEquiv n 0) I)) (S.Φ h) = _
    rw [← Finsupp.mapDomain_comp]
    have hid : (Subtype.val ∘ (verticalIndexEquiv n 0)) = (id : Fin n → Fin n) :=
      funext fun l => Fin.ext (by simp [verticalIndexEquiv])
    rw [hid, Finsupp.mapDomain_id]
  obtain ⟨Φ, hΦ⟩ := (hD0 K v (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField hfr hP ι hv) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hfr) n t
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) P hP ι hv).1
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι Ψ :=
    (hFV K P (n - 0) (DeckTransformations.baseSubfield k t 0) _ ι Ψ hP (isRelativePBasis_baseSubfield_of_isSeparatingBasis t (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) 0) hfib hsm).2.2.2
      (baseSubfield_zero t) Φ hΦ
  refine ⟨Ψ, c, hvc, hc, fun h => ?_, hlast⟩
  have h2 := hΨ₀ h
  have h3 := hΨc h
  rw [← h2]
  exact h3

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end NoBaseVariables

section FrobeniusRootMonomialExpansion

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

noncomputable def substCoord (a : O) : O := ⟨subst c (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), (hO _).2 (hasBoundedCoeffs_subst hc ((hO a).1 a.2))⟩

include hO hc in
theorem exists_frobeniusRootHom_eq_sum_mul {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    ∃ a : Fin d → O, frobeniusRootHom hO hc e hroot ξ f = ∑ i, ξ (a i) * frobeniusRootHom hO hc e hroot ξ (bas i) := by
  obtain ⟨a, ha, hf⟩ := hdec f ((hO f).1 f.2)
  let a' : Fin d → O := fun i => ⟨a i, (hO _).2 (ha i)⟩
  refine ⟨a', ?_⟩
  have : f = ∑ i, substCoord hO hc (a' i) * bas i := by
    apply Subtype.ext
    rw [hf, AddSubmonoidClass.coe_finset_sum]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, frobeniusRootHom_eq_of_eq_subst hO hc e hroot ξ (a' i) (substCoord hO hc (a' i)) rfl]

noncomputable def boundedCoeffsX (m : Fin n) : O := ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩

omit [IsUltrametricDist Q] [PerfectRing Q p] in
include hO in
lemma apply_sumMonomialMulPow {q : ℕ} (h : (Fin n → Fin q) → O) (hF : sumMonomialMulPow q (fun K => (h K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) ∈ O) :
    ξ ⟨sumMonomialMulPow q (fun K => (h K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)), hF⟩ = ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) K * ξ (h K) ^ q := by
  have : (⟨sumMonomialMulPow q (fun K => (h K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)), hF⟩ : O) = ∑ K, (∏ m, boundedCoeffsX hO m ^ (K m : ℕ)) * h K ^ q := by
    apply Subtype.ext
    simp [sumMonomialMulPow, monomialOfFin, boundedCoeffsX, AddSubmonoidClass.coe_finset_sum, SubmonoidClass.coe_finset_prod]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, map_prod]

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma norm_pow_char_pow_le_norm_sum_monomialEval (N : Subfield Q) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (e : ℕ)
    (ℓ : (Fin n → Fin (p ^ e)) → Q) (hℓ : ∀ K, ℓ K ∈ N) (K : Fin n → Fin (p ^ e)) :
    ‖ℓ K‖ ^ p ^ e ≤ ‖∑ K', Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) K' * ℓ K' ^ p ^ e‖ := by
  let ℓN : (Fin n → Fin (p ^ e)) → N := fun K => ⟨ℓ K, hℓ K⟩
  let xN : N := ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval zN K * ℓN K ^ p ^ e
  have hx : (xN : Q) = ∑ K', Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) K' * ℓ K' ^ p ^ e := by
    simp [xN, ℓN, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval]
  obtain ⟨b, hb, hbn⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_sum_monomialEval_mul_pow_pow hz e xN
  have hbl := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_of_sum_monomialEval_mul_pow_pow_eq hz e b ℓN hb.symm
  rw [← hx]
  have h1 : ‖ℓ K‖ = ‖b K‖ := by rw [hbl]; rfl
  rw [h1]
  exact hbn K

omit [IsUltrametricDist Q] in
include hc in
theorem exists_frobeniusRootHom_pow_eq_sum_monomialEval [IsAlgClosed P] (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1) :
    ∃ h : Fin d → (Fin n → Fin (p ^ e)) → O, (∀ i K, ‖ξ (h i K)‖ ≤ 1) ∧
      ∀ i, frobeniusRootHom hO hc e hroot ξ (bas i) ^ p ^ e =
        ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) K * ξ (h i K) ^ p ^ e := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have key : ∀ i, ∃ h' : (Fin n → Fin (p ^ e)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h' K)) ∧
      (frobeniusPreimage hO e hroot (bas i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = sumMonomialMulPow (p ^ e) h' := fun i =>
    exists_eq_sumMonomialMulPow e ((hO _).1 (frobeniusPreimage hO e hroot (bas i)).2)
  choose h' hb hF using key
  refine ⟨fun i K => ⟨h' i K, (hO _).2 (hb i K)⟩, fun i K => ?_, fun i => ?_⟩
  · rw [hξ]
    have h1 := supNorm_pow_le_supNorm_sumMonomialMulPow e (hb i) K
    rw [← hF i, ← supNorm_subst hc ((hO _).1 (frobeniusPreimage hO e hroot (bas i)).2), ← pow_eq_subst_frobeniusPreimage,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow ((hO _).1 (bas i).2)] at h1
    have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (h' i K) ^ p ^ e ≤ 1 :=
      h1.trans (pow_le_one₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (hint i))
    exact (pow_le_one_iff_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq).1 h2
  · rw [frobeniusRootHom_apply, frobeniusRoot_pow]
    have hmem : sumMonomialMulPow (p ^ e) (fun K => ((⟨h' i K, (hO _).2 (hb i K)⟩ : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) ∈ O := by
      rw [← hF i]; exact (frobeniusPreimage hO e hroot (bas i)).2
    rw [← apply_sumMonomialMulPow hO ξ _ hmem]
    congr 1
    exact Subtype.ext (hF i)

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end FrobeniusRootMonomialExpansion

section FrobeniusRootNormBound

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma sum_mul_pow_char_pow_eq_sum_monomialEval {d : ℕ} (b : Fin d → Q) (z : Fin n → Q) (A : Fin d → (Fin n → Fin (p ^ e)) → Q)
    (hb : ∀ i, b i ^ p ^ e = ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K * A i K ^ p ^ e) (c' : Fin d → Q) :
    (∑ i, c' i * b i) ^ p ^ e = ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K * (∑ i, c' i * A i K) ^ p ^ e := by
  rw [sum_pow_char_pow]
  simp_rw [mul_pow, hb, sum_pow_char_pow, Finset.mul_sum, mul_pow]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun i _ => by ring

include hc in
theorem norm_coeff_le_norm_sum_mul_frobeniusRootHom [IsAlgClosed P] (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (N : Subfield Q)
    (hξN : ∀ f, ξ f ∈ N) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (hzX : ∀ m, (zN m : Q) = ξ (boundedCoeffsX hO m))
    {d : ℕ} (bas : Fin d → O) (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1)
    (hort : ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)))
    (cN : Fin d → Q) (hcN : ∀ i, cN i ∈ N) (i : Fin d) :
    ‖cN i‖ ≤ ‖∑ i', cN i' * frobeniusRootHom hO hc e hroot ξ (bas i')‖ := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  obtain ⟨h, hh1, hbq⟩ := exists_frobeniusRootHom_pow_eq_sum_monomialEval hO hc e hroot ξ hξ bas hint
  set z : Fin n → Q := fun m => ξ (boundedCoeffsX hO m) with hzdef
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := fun m => by
    rw [hzdef]; simp only; rw [← hzX]; exact (hz.2 0 (fun _ => 0)).2 m
  have hmono : ∀ K : Fin n → Fin (p ^ e), ‖Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K‖ ≤ 1 := fun K => by
    unfold Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval; rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 m)
  let A : Fin d → (Fin n → Fin (p ^ e)) → Q := fun i K => ξ (h i K)
  let b : Fin d → Q := fun i => frobeniusRootHom hO hc e hroot ξ (bas i)
  have hy := sum_mul_pow_char_pow_eq_sum_monomialEval e b z A hbq
  have hii : ∀ c' : Fin d → Q, (∀ i, c' i ∈ N) → ∀ K, ‖∑ i, c' i * A i K‖ ≤ ‖∑ i, c' i * b i‖ := by
    intro c' hc' K
    have hℓ : ∀ K, ∑ i, c' i * A i K ∈ N := fun K => N.sum_mem fun i _ => N.mul_mem (hc' i) (hξN _)
    have h1 := norm_pow_char_pow_le_norm_sum_monomialEval N zN hz e _ hℓ K
    have hzz : (fun m => (zN m : Q)) = z := funext fun m => hzX m
    rw [hzz, ← hy, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 h1
  have hiii : ∀ c' : Fin d → Q, (∀ i, c' i ∈ ξ.range) → ∀ i, ∃ K, ‖c' i‖ ≤ ‖∑ i', c' i' * A i' K‖ := by
    intro c' hc' i
    choose f hf using hc'
    have hy1 : ‖c' i‖ ≤ ‖∑ i, c' i * b i‖ := by
      have h2 := hort (fun i => (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (fun i => (hO _).1 (f i).2) i
      have h3 : (∑ i', c' i' * b i') = frobeniusRootHom hO hc e hroot ξ (∑ i', substCoord hO hc (f i') * bas i') := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [map_mul, frobeniusRootHom_eq_of_eq_subst hO hc e hroot ξ (f i') (substCoord hO hc (f i')) rfl, hf]
      rw [← hf i, hξ, h3, norm_frobeniusRootHom hO hc e hroot ξ hξ]
      convert h2 using 2
      rw [AddSubmonoidClass.coe_finset_sum]; rfl
    obtain ⟨K, -, hK⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.univ_nonempty (α := Fin n → Fin (p ^ e)))
      (fun K => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K * (∑ i, c' i * A i K) ^ p ^ e)
    refine ⟨K, hy1.trans ?_⟩
    rw [← hy, norm_pow, norm_mul, norm_pow] at hK
    have h4 : ‖∑ i, c' i * b i‖ ^ p ^ e ≤ ‖∑ i, c' i * A i K‖ ^ p ^ e :=
      hK.trans (mul_le_of_le_one_left (by positivity) (hmono K))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 h4
  obtain ⟨K, hK⟩ := elim ξ.range d A (fun i K => ⟨h i K, rfl⟩) (fun i K => hh1 i K) hiii cN i
  exact hK.trans (hii cN hcN K)

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end FrobeniusRootNormBound

section ClosedSpanSubfield

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (N : Subfield Q) {d : ℕ} (b : Fin d → Q)

def spanSet : Set Q := {x | ∃ c : Fin d → Q, (∀ i, c i ∈ N) ∧ x = ∑ i, c i * b i}

variable {N b}

lemma zero_mem_spanSet : (0 : Q) ∈ spanSet N b := ⟨0, fun _ => N.zero_mem, by simp⟩

lemma add_mem_spanSet {x y : Q} (hx : x ∈ spanSet N b) (hy : y ∈ spanSet N b) : x + y ∈ spanSet N b := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨c + c', fun i => N.add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩

lemma smul_mem_spanSet {a x : Q} (ha : a ∈ N) (hx : x ∈ spanSet N b) : a * x ∈ spanSet N b := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun i => a * c i, fun i => N.mul_mem ha (hc i), by rw [Finset.mul_sum]; simp [mul_assoc]⟩

lemma neg_mem_spanSet {x : Q} (hx : x ∈ spanSet N b) : -x ∈ spanSet N b := by
  have := smul_mem_spanSet (N.neg_mem N.one_mem) hx
  simpa using this

lemma sum_mem_spanSet {ι : Type} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, f i ∈ spanSet N b) :
    ∑ i ∈ s, f i ∈ spanSet N b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_spanSet
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_spanSet (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma mul_mem_spanSet (hmul : ∀ i j, b i * b j ∈ spanSet N b) {x y : Q} (hx : x ∈ spanSet N b) (hy : y ∈ spanSet N b) :
    x * y ∈ spanSet N b := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  rw [Finset.sum_mul]
  refine sum_mem_spanSet _ _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem_spanSet _ _ fun j _ => ?_
  have : c i * b i * (c' j * b j) = (c i * c' j) * (b i * b j) := by ring
  rw [this]
  exact smul_mem_spanSet (N.mul_mem (hc i) (hc' j)) (hmul i j)

lemma mem_spanSet_of_mem (h1 : (1 : Q) ∈ spanSet N b) {a : Q} (ha : a ∈ N) : a ∈ spanSet N b := by
  have := smul_mem_spanSet ha h1
  rwa [mul_one] at this

lemma pow_mem_spanSet (h1 : (1 : Q) ∈ spanSet N b) (hmul : ∀ i j, b i * b j ∈ spanSet N b) {x : Q} (hx : x ∈ spanSet N b)
    (m : ℕ) : x ^ m ∈ spanSet N b := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ]; exact mul_mem_spanSet hmul ih hx

def spanSubfield {p : ℕ} [Fact p.Prime] [CharP Q p] (e : ℕ) (h1 : (1 : Q) ∈ spanSet N b) (hmul : ∀ i j, b i * b j ∈ spanSet N b)
    (hq : ∀ i, b i ^ p ^ e ∈ N) : Subfield Q where
  carrier := spanSet N b
  mul_mem' := mul_mem_spanSet hmul
  one_mem' := h1
  add_mem' := add_mem_spanSet
  zero_mem' := zero_mem_spanSet
  neg_mem' := neg_mem_spanSet
  inv_mem' := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact zero_mem_spanSet
    have hq0 : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    have hxq : x ^ p ^ e ∈ N := by
      obtain ⟨c, hc, rfl⟩ := hx
      rw [sum_pow_char_pow]
      exact N.sum_mem fun i _ => by rw [mul_pow]; exact N.mul_mem (N.pow_mem (hc i) _) (hq i)
    have e1 : x⁻¹ = x ^ (p ^ e - 1) * (x ^ p ^ e)⁻¹ := by
      have : x ^ p ^ e = x ^ (p ^ e - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel hq0]
      rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
    rw [e1]
    exact mul_mem_spanSet hmul (pow_mem_spanSet h1 hmul hx _) (mem_spanSet_of_mem h1 (N.inv_mem hxq))

theorem isClosed_spanSet [CompleteSpace Q] (hN : IsClosed (N : Set Q))
    (hort : ∀ c : Fin d → Q, (∀ i, c i ∈ N) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) :
    IsClosed (spanSet N b) := by
  refine IsSeqClosed.isClosed fun {xs} {x} hxs hx => ?_
  choose c hc hxc using hxs
  have hcau : ∀ i, CauchySeq fun k => c k i := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq ε hε
    refine ⟨K, fun k hk l hl => ?_⟩
    have h := hort (fun i => c k i - c l i) (fun i => N.sub_mem (hc k i) (hc l i)) i
    have e : ∑ i', (c k i' - c l i') * b i' = xs k - xs l := by
      rw [hxc k, hxc l, ← Finset.sum_sub_distrib]
      simp [sub_mul]
    rw [e] at h
    rw [dist_eq_norm]
    exact h.trans_lt (by rw [← dist_eq_norm]; exact hK k hk l hl)
  choose cl hcl using fun i => cauchySeq_tendsto_of_complete (hcau i)
  refine ⟨cl, fun i => hN.mem_of_tendsto (hcl i) (Filter.Eventually.of_forall fun k => hc k i), ?_⟩
  have ht : Filter.Tendsto (fun k => ∑ i, c k i * b i) Filter.atTop (nhds (∑ i, cl i * b i)) :=
    tendsto_finset_sum _ fun i _ => (hcl i).mul_const _
  have : (fun k => ∑ i, c k i * b i) = xs := funext fun k => (hxc k).symm
  rw [this] at ht
  exact tendsto_nhds_unique hx ht

end

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end ClosedSpanSubfield

section MonomialEvalExpansion

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_norm_le_norm_sum_mul_of_subring (R : Subring Q) {ρ κ : Type} [Fintype ρ] [Fintype κ] (A : ρ → κ → Q)
    (hR : ∀ i K, A i K ∈ R) (h1 : ∀ i K, ‖A i K‖ ≤ 1)
    (hyp : ∀ c : ρ → Q, (∀ i, c i ∈ R) → ∀ i, ∃ K, ‖c i‖ ≤ ‖∑ i', c i' * A i' K‖)
    (c : ρ → Q) (i : ρ) : ∃ K, ‖c i‖ ≤ ‖∑ i', c i' * A i' K‖ := by
  let eq := (Fintype.equivFin ρ).symm
  have hs : ∀ (c : ρ → Q) K, ∑ i', c i' * A i' K = ∑ i', c (eq i') * A (eq i') K := fun c K =>
    (eq.sum_comp (fun i' => c i' * A i' K)).symm
  obtain ⟨K, hK⟩ := elim R _ (fun i K => A (eq i) K) (fun i K => hR _ K) (fun i K => h1 _ K)
    (fun c' hc' i => by
      obtain ⟨K, hK⟩ := hyp (fun j => c' (eq.symm j)) (fun j => hc' _) (eq i)
      refine ⟨K, ?_⟩
      rw [hs] at hK; simpa using hK) (fun j => c (eq j)) (eq.symm i)
  refine ⟨K, ?_⟩
  rw [hs]; simpa using hK

lemma exists_norm_sum_le_norm {κ : Type} [Fintype κ] [Nonempty κ] (f : κ → Q) :
    ∃ K, ‖∑ K', f K'‖ ≤ ‖f K‖ := by
  obtain ⟨K, -, hK⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty (α := κ)) f
  exact ⟨K, hK⟩

end

variable {n p : ℕ} [hp : Fact p.Prime] {Q : Type u} [NormedField Q] [CharP Q p]

lemma norm_pow_char_le_norm_sum_monomialEval (N : Subfield Q) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN)
    (ℓ : (Fin n → Fin p) → Q) (hℓ : ∀ K, ℓ K ∈ N) (K : Fin n → Fin p) :
    ‖ℓ K‖ ^ p ≤ ‖∑ K', Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) K' * ℓ K' ^ p‖ := by
  have h := (hz.2 (fun K => ⟨ℓ K, hℓ K⟩) K).1
  have e : ((∑ I, (∏ m, zN m ^ (I m : ℕ)) * (⟨ℓ I, hℓ I⟩ : N) ^ p : N) : Q) =
      ∑ K', Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) K' * ℓ K' ^ p := by
    simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval]
  rw [← e]; exact h

lemma exists_eq_sum_monomialEval_mul_pow (N : Subfield Q) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (x : Q) (hx : x ∈ N) :
    ∃ a : (Fin n → Fin p) → Q, (∀ I, a I ∈ N) ∧
      x = ∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) I * a I ^ p := by
  obtain ⟨a, ha⟩ := hz.1 ⟨x, hx⟩
  refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
  have := congrArg (fun y : N => (y : Q)) ha
  simpa [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval] using this

lemma norm_le_one_of_isOrthonormalPBasis (N : Subfield Q) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (m : Fin n) :
    ‖(zN m : Q)‖ ≤ 1 := (hz.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma norm_monomialEval_le_one {z : Fin n → Q} (hz : ∀ m, ‖z m‖ ≤ 1) {q : ℕ} (K : Fin n → Fin q) :
    ‖Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K‖ ≤ 1 := by
  unfold Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval; rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz m)

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p] [IsAlgClosed P]
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)

include hO in
theorem exists_map_eq_sum_monomialEval_mul_pow (φ : O →+* Q) (g : O) :
    ∃ r : (Fin n → Fin p) → O, (∀ J, Desingularization.NonarchimedeanAnalysis.supNorm (r J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) ∧
      φ g = ∑ J, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => φ (boundedCoeffsX hO m)) J * φ (r J) ^ p := by
  obtain ⟨a, ha, hg⟩ := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.exists_eq_seriesPBasisSum (p := p) ((hO g).1 g.2)
  refine ⟨fun J => ⟨a J, (hO _).2 (ha J)⟩, fun J => ?_, ?_⟩
  · have := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.supNorm_pow_le_seriesPBasisSum ha J
    rw [← hg] at this; exact this
  · have hmem : sumMonomialMulPow p (fun K => ((⟨a K, (hO _).2 (ha K)⟩ : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) ∈ O := by
      have : sumMonomialMulPow p (fun K => ((⟨a K, (hO _).2 (ha K)⟩ : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) = g := hg.symm
      rw [this]; exact g.2
    rw [← apply_sumMonomialMulPow hO φ _ hmem]
    congr 1
    exact Subtype.ext hg
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end MonomialEvalExpansion

section FrobeniusRootSpanSet

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type u} [Field Q] [CharP Q p]

lemma sum_sum_mul_pow_mul_eq {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (α : ι → κ → Q) (mI : κ → Q)
    (bL : ι → Q) (mε : μ → Q) (ρ : ι → κ → μ → Q)
    (h : ∀ i I, mI I * bL i = ∑ J, mε J * ρ i I J ^ p) :
    ∑ i, (∑ I, mI I * α i I ^ p) * bL i = ∑ J, mε J * (∑ i, ∑ I, α i I * ρ i I J) ^ p := by
  have lhs : ∑ i, (∑ I, mI I * α i I ^ p) * bL i =
      ∑ i, ∑ I, ∑ J, α i I ^ p * (mε J * ρ i I J ^ p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.mul_sum, ← h]
    ring
  have rhs : ∑ J, mε J * (∑ i, ∑ I, α i I * ρ i I J) ^ p =
      ∑ J, ∑ i, ∑ I, α i I ^ p * (mε J * ρ i I J ^ p) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [lhs, rhs]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

end

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

include hc in
lemma frobeniusRootHom_substCoord_X (m : Fin n) : frobeniusRootHom hO hc e hroot ξ (substCoord hO hc (boundedCoeffsX hO m)) = ξ (boundedCoeffsX hO m) :=
  frobeniusRootHom_eq_of_eq_subst hO hc e hroot ξ _ _ rfl

include hc in
lemma frobeniusRootHom_mem_spanSet (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N) {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    frobeniusRootHom hO hc e hroot ξ f ∈ spanSet N (fun i => frobeniusRootHom hO hc e hroot ξ (bas i)) := by
  obtain ⟨a, ha⟩ := exists_frobeniusRootHom_eq_sum_mul hO hc e hroot ξ bas hdec f
  exact ⟨fun i => ξ (a i), fun i => hξN _, ha⟩

include hc in
theorem exists_spanSet_eq_sum_monomialEval_mul_pow (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN)
    (hzX : ∀ m, (zN m : Q) = ξ (boundedCoeffsX hO m)) {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (x : Q) (hx : x ∈ spanSet N (fun i => frobeniusRootHom hO hc e hroot ξ (bas i))) :
    ∃ a : (Fin n → Fin p) → Q, (∀ I, a I ∈ spanSet N (fun i => frobeniusRootHom hO hc e hroot ξ (bas i))) ∧
      x = ∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) I * a I ^ p := by
  obtain ⟨cc, hcc, rfl⟩ := hx
  choose α hα hαe using fun i => exists_eq_sum_monomialEval_mul_pow N zN hz (cc i) (hcc i)
  let mO : (Fin n → Fin p) → O := fun I => ∏ m, substCoord hO hc (boundedCoeffsX hO m) ^ (I m : ℕ)
  have hmO : ∀ I, frobeniusRootHom hO hc e hroot ξ (mO I) = Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) I := fun I => by
    simp only [mO, map_prod, map_pow, frobeniusRootHom_substCoord_X, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, hzX]
  choose r _ hr using fun i I => exists_map_eq_sum_monomialEval_mul_pow hO (frobeniusRootHom hO hc e hroot ξ) (mO I * bas i)
  refine ⟨fun J => ∑ i, ∑ I, α i I * frobeniusRootHom hO hc e hroot ξ (r i I J), fun J => ?_, ?_⟩
  · refine sum_mem_spanSet _ _ fun i _ => sum_mem_spanSet _ _ fun I _ => smul_mem_spanSet (hα i I) ?_
    exact frobeniusRootHom_mem_spanSet hO hc e hroot ξ N hξN bas hdec _
  · rw [← sum_sum_mul_pow_mul_eq α (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval fun m => (zN m : Q)) _ _ _
      (fun i I => by rw [← hmO, ← map_mul, hr])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hαe i]

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end FrobeniusRootSpanSet
