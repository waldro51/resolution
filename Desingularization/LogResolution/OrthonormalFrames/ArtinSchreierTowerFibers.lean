module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry

@[expose] public section

section NormDetectingFibers

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ}

theorem state_hasNormDetectingFibers [Fact p.Prime] [CharP k p] (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataConjugate k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S : TangentModelData p ι t j) (κ : QuotientKind) (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : ValuedPBasisFrame k p v G t s e')
    (hsj : s ≤ j) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hJ : S.HasNormDetectingFibers) (hsm : CardLtResidueField (Set.range ι)) (hH3 : HasFiberCloseToConstant k p S s e')
    (hst : IsQuotientCoordinates S hj κ w β) (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) : Y.S.HasNormDetectingFibers := by
  obtain ⟨g, hg, hgη⟩ := hLC K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y
  obtain ⟨S1, hS1, hJ1⟩ := hBC K P v G ι hF.vff hF.thick hv hsm n t j S E hP
  have hsmall := Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry ι E.i E.iso hsm
  obtain ⟨τ, σ, -, -, -, -, hJJ, -⟩ := hConj K E.Q (E.i.comp ι) L.η n t j hj S1 Y.S g E.big
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) (Y.M_eq.trans hS1.1.symm) hg
    (fun h => hgη h) hsmall
  exact hJJ (hJ1 hJ)

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end NormDetectingFibers

section EvalTsumFiberCount

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_evalTsum_lt_one [CompleteSpace Q] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (h0 : constantCoeff f = 0) {a : Fin j → Q}
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ < 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 f := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]
      positivity
    · have : 1 ≤ J.degree := Nat.one_le_iff_ne_zero.2 (by rwa [Ne, Finsupp.degree_eq_zero_iff])
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one]
      exact hf J
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ zero_le_one hfil
  linarith

lemma evalTsum_eq_iff_of_encard_eq (R : (Fin j → Q) → (Fin j → Q) → Prop) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (N : ℕ)
    (hWD : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m))
    (hfib : ∀ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = z m}.encard = N)
    (hcls : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → {a' | R a a'}.encard = N)
    (hsub : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) → R a a')
    (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) ↔ R a a' := by
  refine ⟨hsub a a' ha ha', fun h => ?_⟩
  set F := {b | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (W m) = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m)) m} with hFdef
  have hF : F.encard = N := hfib _ (hWD a ha)
  have hFC : F ⊆ {b | R a b} := fun b hb => hsub a b ha hb.1 (fun m => (hb.2 m).symm)
  have hfinF : F.Finite := Set.finite_of_encard_eq_coe hF
  have heq := hfinF.eq_of_subset_of_encard_le hFC (by rw [hF, hcls a ha])
  have : a' ∈ F := heq ▸ h
  exact fun m => (this.2 m).symm

lemma rel_of_evalTsum_eq_of_encard_fiber_eq_one (R : (Fin j → Q) → (Fin j → Q) → Prop) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hWD : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m))
    (hfib : ∀ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = z m}.encard = 1)
    (hrefl : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → R a a) :
    ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) → R a a' := by
  intro a a' ha ha' h
  have h1 := hfib _ (hWD a ha)
  obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h1
  have hA : a ∈ ({x} : Set (Fin j → Q)) := hx ▸ ⟨ha, fun m => rfl⟩
  have hA' : a' ∈ ({x} : Set (Fin j → Q)) := hx ▸ ⟨ha', fun m => (h m).symm⟩
  rw [Set.mem_singleton_iff] at hA hA'
  rw [hA, ← hA']
  exact hrefl a' ha'

lemma encard_rel_class_eq_of_bijOn (R R1 : (Fin j → Q) → (Fin j → Q) → Prop) (Θ : (Fin j → Q) → Fin j → Q)
    (hΘinj : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → Θ a = Θ a' → a = a')
    (hΘsurj : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Θ a = b)
    (hR : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (R a a' ↔ R1 (Θ a) (Θ a')))
    (hRPolydisc : ∀ a a', R a a' → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') (hR1D : ∀ b b', R1 b b' → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b') (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    {a' | R a a'}.encard = {b | R1 (Θ a) b}.encard := by
  have himg : Θ '' {a' | R a a'} = {b | R1 (Θ a) b} := by
    ext b
    constructor
    · rintro ⟨a', h, rfl⟩
      exact (hR a a' ha (hRPolydisc a a' h)).1 h
    · intro hb
      obtain ⟨a', ha', rfl⟩ := hΘsurj b (hR1D _ _ hb)
      exact ⟨a', (hR a a' ha ha').2 hb, rfl⟩
  rw [← himg, Set.InjOn.encard_image]
  intro x hx y hy hxy
  exact hΘinj x y (hRPolydisc a x hx) (hRPolydisc a y hy) hxy

end

section
variable {p j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma bijective_evalTsum_of_isAutFixingOrigin (hTL : FiberSystems.TowerProperties.{u} p) [CharP Q p] [CompleteSpace Q] (hQ : FiberSystems.IsMaximalValuedField Q)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : FiberSystems.IsAutFixingOrigin σ) :
    (∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m)) → a = a') ∧
    (∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) = z m) := by
  obtain ⟨-, -, -, hQ'⟩ := hTL j Q hQ 0 σ (FiberSystems.IsArtinSchreierTower.base σ hσ)
  obtain ⟨-, hle, heq⟩ := hQ' Q (RingHom.id Q) (fun x => rfl)
  simp only [map_id, RingHom.id_apply, pow_zero, Nat.cast_one] at hle heq
  refine ⟨fun a a' ha ha' h => ?_, fun z hz => ?_⟩
  · exact Set.encard_le_one_iff.1 (hle fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) a a' ⟨ha, fun m => rfl⟩
      ⟨ha', fun m => (h m).symm⟩
  · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 (heq hQ.ac z hz)
    have : x ∈ ({x} : Set (Fin j → Q)) := rfl
    rw [← hx] at this
    exact ⟨x, this⟩

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end EvalTsumFiberCount

section ArtinSchreierTowerFibers

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma inOpenUnitPolydisc_of_quotientRel {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S : TangentModelData p ι t j} {hj : j ≤ n} {κ : QuotientKind}
    {a a' : Fin j → P} (h : QuotientRel S hj κ a a') : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
  cases κ
  · obtain ⟨h1, rfl⟩ := h
    exact h1
  · exact h.1.2.1
  · exact h.2.1

lemma encard_fiber_eq_pow_of_isArtinSchreierTower {p : ℕ} (hTL : FiberSystems.TowerProperties.{u} p) {j : ℕ} {P' Q : Type u} [NormedField P'] [IsUltrametricDist P']
    [CharP P' p] (hP' : FiberSystems.IsMaximalValuedField P') [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (hQac : IsAlgClosed Q) (i : P' →+* Q) (hi : FiberSystems.IsIsometric i) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P'}
    (hW : FiberSystems.IsArtinSchreierTower p r W) :
    (∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (W m)) = z m}.encard = ((p ^ r : ℕ) : ℕ∞)) ∧
    (∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (W m))) := by
  obtain ⟨hq, -, -, hQ'⟩ := hTL j P' hP' r W hW
  obtain ⟨-, -, heq⟩ := hQ' Q i hi
  refine ⟨heq hQac, fun a ha m => norm_evalTsum_lt_one (fun I => ?_) ?_ ha⟩
  · rw [coeff_map, hi]
    exact (hq.1 m).1 I
  · rw [constantCoeff_map, (hq.1 m).2, map_zero]

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem evalTsum_tower_eq_iff_quotientRel [Fact p.Prime] (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hTL : FiberSystems.TowerProperties.{u} p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S : TangentModelData p ι t j) (κ : QuotientKind) (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : ValuedPBasisFrame k p v G t s e')
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsm : CardLtResidueField (Set.range ι)) (hst : IsQuotientCoordinates S hj κ w β)
    (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (i : E.Q →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (g : Q ≃ₐ[k] Q) (hg : FiberSystems.IsIsometric g)
    (hgη : ∀ h, g (i (E.i (ι h))) = i (L.η h)) (η'' : K →ₐ[k] Q) (hη : ∀ h, η'' h = i (L.η h))
    (S'' : TangentModelData p η'' t j) (hM : S''.M = Y.S.M)
    (hsub : κ ≠ .top → ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i : E.Q →+* Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (i : E.Q →+* Q) (Y.w m))) →
        QuotientRel S'' hj κ a a')
    (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i : E.Q →+* Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (i : E.Q →+* Q) (Y.w m))) ↔
      QuotientRel S'' hj κ a a' := by
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hQM : FiberSystems.IsMaximalValuedField Q := ⟨hQ.ac, hQ.sph, hQ.onto⟩
  have hPM : FiberSystems.IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hEM : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  let E2 : BigIsometricExtension k P := { Q := Q, big := hQ, i := i.comp E.i, iso := fun x => by simp [hi, E.iso] }
  obtain ⟨S1, hS1, -⟩ := hBC K P v G ι hF.vff hF.thick hv hsm n t j S E2 hP
  obtain ⟨τ, σ, -, hσ, -, -, -, hRel⟩ := hConj K Q (E2.i.comp ι) η'' n t j hj S1 S'' g hQ
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) (hM.trans (Y.M_eq.trans hS1.1.symm)) hg
    (fun h => by simp [E2, hgη, hη])
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry ι E2.i E2.iso hsm)
  obtain ⟨hσi, hσs⟩ := bijective_evalTsum_of_isAutFixingOrigin hTL hQM hσ
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
    have := hg (g.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hσD : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (σ m) := fun b hb m =>
    norm_evalTsum_lt_one (hσ.1.1 m).1 (hσ.2 m) hb
  obtain ⟨hfib0, hD0⟩ := encard_fiber_eq_pow_of_isArtinSchreierTower hTL hPM hQ.ac (E2.i : P →+* Q) (fun x => E2.iso x) hr
  have hcls1 : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → {b' | QuotientRel S1 hj κ b b'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    intro b hb
    have : {b' | QuotientRel S1 hj κ b b'} =
        {b' | InOpenUnitPolydisc b' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b' (map (E2.i : P →+* Q) (w m)) =
          Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E2.i : P →+* Q) (w m))} := by
      ext b'
      constructor
      · intro h
        exact ⟨inOpenUnitPolydisc_of_quotientRel h, fun m => ((hst.sepE E2 S1 hS1 b b' hb (inOpenUnitPolydisc_of_quotientRel h)).2 h m).symm⟩
      · rintro ⟨hb', h⟩
        exact (hst.sepE E2 S1 hS1 b b' hb hb').1 fun m => (h m).symm
    rw [this]
    exact hfib0 _ (hD0 b hb)
  have hcls : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → {a' | QuotientRel S'' hj κ a a'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    intro a ha
    rw [encard_rel_class_eq_of_bijOn (QuotientRel S'' hj κ) (QuotientRel S1 hj κ) (fun a m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)))
      (fun a a' ha ha' h => hσi a a' ha ha' fun m => g.symm.injective (congrFun h m))
      (fun b hb => by
        obtain ⟨a, ha, h⟩ := hσs (fun m => g (b m)) (fun m => by rw [hg]; exact hb m)
        exact ⟨a, ha, funext fun m => by rw [h m, AlgEquiv.symm_apply_apply]⟩)
      (fun a a' ha ha' => hRel κ a a' ha ha') (fun _ _ h => inOpenUnitPolydisc_of_quotientRel h) (fun _ _ h => inOpenUnitPolydisc_of_quotientRel h) a ha]
    exact hcls1 _ (fun m => by rw [hgs]; exact hσD a ha m)
  obtain ⟨hfib, hWD⟩ := encard_fiber_eq_pow_of_isArtinSchreierTower hTL hEM hQ.ac (i : E.Q →+* Q) hi (Y.tow r hr)
  have hsub' : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i : E.Q →+* Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (i : E.Q →+* Q) (Y.w m))) →
        QuotientRel S'' hj κ a a' := by
    by_cases hκ : κ = .top
    · subst hκ
      have hone : ((p ^ r : ℕ) : ℕ∞) = 1 := by
        obtain ⟨z, hz⟩ : ∃ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := ⟨0, fun m => by simp⟩
        rw [← hcls z hz]
        have : {a' | QuotientRel S'' hj .top z a'} = {z} := by
          ext a'
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2.symm, fun h => ⟨hz, h.symm⟩⟩
        rw [this, Set.encard_singleton]
      exact rel_of_evalTsum_eq_of_encard_fiber_eq_one _ _ hWD (fun z hz => (hfib z hz).trans hone) (fun a ha => ⟨ha, rfl⟩)
    · exact hsub hκ
  exact evalTsum_eq_iff_of_encard_eq _ _ (p ^ r) hWD hfib hcls hsub' a a' ha ha'

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end ArtinSchreierTowerFibers
