module

public import Desingularization.LogResolution.AdditivePolynomials.EvaluationRingHom
public import Desingularization.LogResolution.AdditivePolynomials.BestApproximation

@[expose] public section

section FiberAtZero

section TaylorExpansionAtBasePoint

open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma baseToAll_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    baseToAll hj (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X (Fin.castLE hj m) := by
  unfold baseToAll; rw [subst_X (hasSubst_X_castLE hj)]

lemma baseToAll_add {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    baseToAll hj (f + g) = baseToAll hj f + baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, map_add]

lemma baseToAll_sub {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    baseToAll hj (f - g) = baseToAll hj f - baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, map_sub]

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

structure TaylorExpansionProperties : Prop where
  taylor_eq_seriesMap : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h
  memK : ∀ h : Y.S.M, η h ∈ Y.KKj
  only : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)

lemma hasBoundedCoeffs_taylorCompleted (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tayj x) := ⟨‖x‖, Y.tayj_le x⟩

def ofBounded {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Y.O := ⟨f, (Y.O_eq f).2 hf⟩

lemma coeffCoords_eq_completedCoords (m : Fin j) : (Y.uj m : P) = Y.εj (Fin.castLE hj m) := by
  rw [Y.uj_eq m (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl,
    Y.εj_eq _ (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) rfl]

variable [CompleteSpace P]

noncomputable def evalTaylorAtBasePoint (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Y.KKj →+* P :=
  evalRingHom Y.tayj (hasBoundedCoeffs_taylorCompleted Y) (extendByZero hj a) fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp

lemma evalTaylorAtBasePoint_apply (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (x : Y.KKj) :
    evalTaylorAtBasePoint Y a ha x = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero hj a) (Y.tayj x) := rfl

lemma norm_evalTaylorAtBasePoint_sub_le {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : Y.KKj) : ‖evalTaylorAtBasePoint Y a ha x - x‖ ≤ ρ * ‖x‖ := by
  rw [evalTaylorAtBasePoint_apply]
  have h := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le hj hρ0 haρ) (norm_nonneg x)
    (Y.tayj_le x)
  rwa [Y.tayj_c] at h

lemma evalTaylorAtBasePoint_coeffCoords (a : Fin j → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin j) (hm : (Y.uj m : P) ∈ Y.KKj) :
    evalTaylorAtBasePoint Y a ha ⟨Y.uj m, hm⟩ = Y.uj m + a m := by
  have e : (⟨Y.uj m, hm⟩ : Y.KKj) = Y.εj (Fin.castLE hj m) := Subtype.ext (coeffCoords_eq_completedCoords Y m)
  have hA : ∀ i, ‖extendByZero hj a i‖ < 1 := fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp
  rw [evalTaylorAtBasePoint_apply, e, Y.tayj_ε, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, extendByZero_castLE, ← coeffCoords_eq_completedCoords]

end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end TaylorExpansionAtBasePoint

section IsometricDeckExtension

open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma charP_subfield {P : Type u} [Field P] (p : ℕ) [CharP P p] (S : Subfield P) : CharP S p :=
  ⟨fun x => by
    have e : ((x : S) : P) = (x : P) := map_natCast S.subtype x
    rw [← CharP.cast_eq_zero_iff P p x, ← e, ZeroMemClass.coe_eq_zero]⟩

lemma norm_eq_of_norm_sub_le_mul {P : Type u} [NormedField P] [IsUltrametricDist P] {x y : P} {ρ : ℝ} (hρ : ρ < 1)
    (h : ‖y - x‖ ≤ ρ * ‖x‖) : ‖y‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp at h; simp [h]
  have hlt : ‖y - x‖ < ‖x‖ := lt_of_le_of_lt h (by
    have := norm_pos_iff.2 hx; nlinarith)
  apply le_antisymm
  · calc ‖y‖ = ‖(y - x) + x‖ := by ring_nf
      _ ≤ max ‖y - x‖ ‖x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖x‖ := max_eq_right hlt.le
  · by_contra hc; push Not at hc
    have : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by ring_nf
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h1 | h1 <;> linarith

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma norm_le_displacement_of_isDeckDisplacementValue {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a) (m : Fin j) :
    ‖a m‖ ≤ displacement δ₀ := by
  rw [← norm_eq_displacement_of_isDeckDisplacementValue Y hδ hval]; exact norm_le_pi_norm a m

lemma apply_coeffCoords_of_isIsometricExtensionOfDeck {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a)
    {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) (m : Fin j) : (d (Y.uj m) : P) = Y.uj m + a m := by
  have hbδ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m) := ⟨1, (hδ.1 m).1⟩
  have h1 := hd.1 (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) (ofBounded Y (hasBoundedCoeffs_baseToAll hj hbδ)) (X m) (Y.uj m)
    (baseToAll_X hj m).symm (by simp [ofBounded, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]) (Y.uj_eq m _ rfl)
  rw [h1]
  have e : ofBounded Y (hasBoundedCoeffs_baseToAll hj hbδ) = ofBounded Y (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m)) + ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m)) := by
    apply Subtype.ext
    show baseToAll hj (δ₀ m) = baseToAll hj (δ₀ m - X m) + X (Fin.castLE hj m)
    rw [baseToAll_sub, baseToAll_X]; ring
  rw [e, map_add, ← hval m _ rfl, ← Y.uj_eq m _ rfl, add_comm]

variable [CompleteSpace P] [CharP P p]

theorem evalTaylorAtBasePoint_eq_of_isIsometricExtensionOfDeck (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) (hdisp : displacement δ₀ < 1)
    {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (x : Y.Kj) :
    evalTaylorAtBasePoint Y a ha (Subfield.inclusion Y.Kj_le x) = d x := by
  haveI := charP_subfield p Y.Kj
  set ρ := displacement δ₀
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  let φ : Y.Kj →+* P := Y.Kj.subtype.comp d.toRingHom
  let φ' : Y.Kj →+* P := (evalTaylorAtBasePoint Y a ha).comp (Subfield.inclusion Y.Kj_le)
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x => (norm_eq_of_norm_sub_le_mul hdisp (hd.2.1 x)).le
  have hclose : ∀ x, ‖φ' x - φ x‖ ≤ ρ * ‖x‖ := fun x => by
    have h1 : ‖φ' x - x‖ ≤ ρ * ‖x‖ := norm_evalTaylorAtBasePoint_sub_le Y ha hρ0 hdisp (norm_le_displacement_of_isDeckDisplacementValue Y hδ hval) _
    have h2 : ‖φ x - x‖ ≤ ρ * ‖x‖ := hd.2.1 x
    calc ‖φ' x - φ x‖ = ‖(φ' x - x) + -(φ x - x)‖ := by ring_nf
      _ ≤ max ‖φ' x - x‖ ‖-(φ x - x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := by rw [norm_neg]; exact max_le h1 h2
  have hag : ∀ m, φ' (Y.uj m) = φ (Y.uj m) := fun m => by
    show evalTaylorAtBasePoint Y a ha (Subfield.inclusion Y.Kj_le (Y.uj m)) = (d (Y.uj m) : P)
    have e : Subfield.inclusion Y.Kj_le (Y.uj m) = ⟨Y.uj m, Y.Kj_le (Y.uj m).2⟩ := rfl
    rw [e, evalTaylorAtBasePoint_coeffCoords, apply_coeffCoords_of_isIsometricExtensionOfDeck Y hδ hval hd]
  have := (hUU Y.Kj (Fin j) Y.uj Y.opbj P φ hφle).1 φ' ρ hdisp hclose hag
  exact congrArg (fun f : Y.Kj →+* P => f x) this

theorem exists_isometric_algEquiv_eq_evalTaylorAtBasePoint (hUE : FiberSystems.IsometryExtends.{u}) (hT : TaylorExpansionProperties Y) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (haρ : ∀ m, ‖a m‖ ≤ ρ) :
    ∃ g : P ≃ₐ[k] P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x : Y.KKj, g x = evalTaylorAtBasePoint Y a ha x := by
  have hbig := Y.T.big
  have hM : FiberSystems.IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  have hiso : ∀ x : Y.KKj, ‖evalTaylorAtBasePoint Y a ha x‖ = ‖(x : P)‖ := fun x =>
    norm_eq_of_norm_sub_le_mul hρ1 (norm_evalTaylorAtBasePoint_sub_le Y ha hρ0 hρ1 haρ x)
  have hsub : (Y.KKj : Set P) ⊆ (Y.T.KK : Set P) := by
    rw [Y.KK_eq]; exact le_sup_left (a := Y.KKj)
  have hsmall : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #Y.KKj < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    ⟨Y.T.small.2, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) Y.T.small.1⟩
  obtain ⟨g0, hg0, hg0x⟩ := hUE P hM Y.KKj (evalTaylorAtBasePoint Y a ha) hiso (Or.inl hsmall)
  have hk : ∀ c : k, g0 (algebraMap k P c) = algebraMap k P c := fun c => by
    let h : Y.S.M := algebraMap k Y.S.M c
    have hh : η h = algebraMap k P c := η.commutes c
    have hm := hT.memK h
    have e1 := hg0x ⟨η h, hm⟩
    rw [← hh, e1, evalTaylorAtBasePoint_apply, hT.taylor_eq_seriesMap h _ rfl, AlgHom.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    exact hh.symm
  refine ⟨AlgEquiv.ofRingEquiv (f := g0) hk, hg0, fun x => ?_⟩
  exact hg0x x
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end IsometricDeckExtension

section FiberAtZero

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma coeff_fiberAt_zero (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFiberAt hj 0 F) = coeff (Finsupp.mapDomain Subtype.val I) F := by
  show Desingularization.NonarchimedeanAnalysis.evalTsum 0 (fiberCoeff hj F I) = _
  rw [evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_fiberCoeff, Finsupp.mapDomain_zero, zero_add]

lemma fiberAt_zero_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    restrictToFiberAt hj 0 (∑ i ∈ s, F i) = ∑ i ∈ s, restrictToFiberAt hj 0 (F i) := by
  ext I; rw [map_sum, coeff_fiberAt_zero, map_sum]; simp only [coeff_fiberAt_zero]

lemma coeff_mul_of_varsSubset {F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff (Finsupp.mapDomain Subtype.val I) (F * G) =
      constantCoeff F * coeff (Finsupp.mapDomain Subtype.val I) G := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, Finsupp.mapDomain Subtype.val I)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨A, B⟩ hAB hne
    have hAB : A + B = Finsupp.mapDomain Subtype.val I := Finset.HasAntidiagonal.mem_antidiagonal.1 hAB
    by_cases hA : A = 0
    · exfalso; apply hne; subst hA; simp only [zero_add] at hAB; rw [hAB]
    · obtain ⟨m, hm⟩ : ∃ m, m ∈ A.support := by
        by_contra h; push Not at h; exact hA (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
      by_cases hc : coeff A F = 0
      · simp [hc]
      · exfalso
        have hlt : (m : ℕ) < j := hF A hc m hm
        have hm' : m ∈ (Finsupp.mapDomain Subtype.val I).support := by
          rw [Finsupp.mem_support_iff] at hm ⊢
          rw [← hAB]; simp only [Finsupp.coe_add, Pi.add_apply]; omega
        have := Finsupp.mapDomain_support hm'
        simp only [Finset.mem_image] at this
        obtain ⟨i, _, rfl⟩ := this
        exact absurd i.2 (by omega)
  · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _))
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

noncomputable def fiberAtZero (z : Y.KKj) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := restrictToFiberAt hj 0 (Y.tayj z)

lemma coeff_fiberAtZero (z : Y.KKj) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : coeff I (fiberAtZero Y z) = coeff (Finsupp.mapDomain Subtype.val I) (Y.tayj z) :=
  coeff_fiberAt_zero hj _ I

lemma fiberAtZero_sum {ι : Type*} (s : Finset ι) (z : ι → Y.KKj) : fiberAtZero Y (∑ i ∈ s, z i) = ∑ i ∈ s, fiberAtZero Y (z i) := by
  rw [fiberAtZero, map_sum, fiberAt_zero_sum]; rfl

lemma fiberAtZero_mul_of_mem_coeffField (hT : TaylorExpansionProperties Y) (κ z : Y.KKj) (hκ : (κ : P) ∈ Y.Kj) : fiberAtZero Y (κ * z) = (κ : P) • fiberAtZero Y z := by
  ext I
  rw [coeff_fiberAtZero, map_mul, coeff_mul_of_varsSubset (hT.only κ hκ), Y.tayj_c, MvPowerSeries.coeff_smul, coeff_fiberAtZero]

lemma norm_coeff_fiberAtZero_le (z : Y.KKj) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : ‖coeff I (fiberAtZero Y z)‖ ≤ ‖(z : P)‖ := by
  rw [coeff_fiberAtZero]; exact Y.tayj_le z _

lemma fiberAtZero_eq_fiberAt_seriesMap (hT : TaylorExpansionProperties Y) (h : Y.S.M) : fiberAtZero Y ⟨η h, hT.memK h⟩ = restrictToFiberAt hj 0 (Y.S.Φ h) := by
  rw [fiberAtZero, hT.taylor_eq_seriesMap h _ rfl]
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end FiberAtZero

end FiberAtZero

section PolydiscAutomorphismSupNorm

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isAdmissibleSubst_zero_of_isPolydiscAutomorphism {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (hc0 : ∀ m, constantCoeff (c m) = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c :=
  fun m => ⟨(hc.1 m).1, by rw [hc0, norm_zero]⟩

theorem supNorm_subst_of_isPolydiscAutomorphism {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (hc0 : ∀ m, constantCoeff (c m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm (subst c F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have hA := isAdmissibleSubst_zero_of_isPolydiscAutomorphism hc hc0
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc0]
  obtain ⟨G, hG, _, hGc⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hc.1 m).1) hc0
    (by rw [← ContractiveFiniteSums.constantCoeff_jacobian]; exact hc.2)
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hF)
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c F) = F := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hG hA le_rfl zero_lt_one hF]
    simp_rw [hGc]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F
  calc Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c F)) := by rw [e]
    _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hG le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hF)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

lemma norm_coeff_expansion_le {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m)
    (h : M) (I : Fin m →₀ ℕ) : ‖coeff I (H.ex h)‖ ≤ ‖η h‖ := by
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, H.const]
  by_cases hh : h = 0
  · subst hh
    simp
  exact (H.cls h hh I hI).le

lemma hasBoundedCoeffs_expansion {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m) (h : M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H.ex h) := ⟨_, norm_coeff_expansion_le H h⟩
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end PolydiscAutomorphismSupNorm

section SubfieldOrthonormalBasis

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

structure SubfieldOrthonormalBasis {r : ℕ} (h : Fin r → Y.S.M) where
  t' : ℕ
  ι : Fin t' → Fin r
  A : Matrix (Fin t') (Fin t') Y.Kj
  b : Fin t' → P
  hb : ∀ l, b l = ∑ l', (A l l' : P) * η (h (ι l'))
  orth : ContractiveFiniteSums.IsOrthonormal Y.Kj b
  B : Fin r → Fin t' → P
  hB : ∀ s l, B s l ∈ Y.Kj
  hBe : ∀ s, η (h s) = ∑ l, B s l * b l

variable {Y}

lemma SubfieldOrthonormalBasis.basis_mem_completedField (hT : TaylorExpansionProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : SubfieldOrthonormalBasis Y h) (l : Fin O.t') : O.b l ∈ Y.KKj := by
  rw [O.hb l]; exact Y.KKj.sum_mem fun l' _ => Y.KKj.mul_mem (Y.Kj_le (O.A l l').2) (hT.memK _)

lemma SubfieldOrthonormalBasis.fiberAtZero_basis (hT : TaylorExpansionProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : SubfieldOrthonormalBasis Y h) (l : Fin O.t') :
    fiberAtZero Y ⟨O.b l, O.basis_mem_completedField hT l⟩ = ∑ l', (O.A l l' : P) • restrictToFiberAt hj 0 (Y.S.Φ (h (O.ι l'))) := by
  have e : (⟨O.b l, O.basis_mem_completedField hT l⟩ : Y.KKj) = ∑ l', (⟨(O.A l l' : P), Y.Kj_le (O.A l l').2⟩ : Y.KKj) *
      ⟨η (h (O.ι l')), hT.memK _⟩ := by
    apply Subtype.ext; show O.b l = _; rw [O.hb l]; simp
  rw [e, fiberAtZero_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [fiberAtZero_mul_of_mem_coeffField Y hT _ _ (O.A l l').2, fiberAtZero_eq_fiberAt_seriesMap Y hT]

lemma SubfieldOrthonormalBasis.fiberAt_zero_seriesMap_eq_sum_coords_smul (hT : TaylorExpansionProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : SubfieldOrthonormalBasis Y h) (s : Fin r) :
    restrictToFiberAt hj 0 (Y.S.Φ (h s)) = ∑ l, O.B s l • fiberAtZero Y ⟨O.b l, O.basis_mem_completedField hT l⟩ := by
  rw [← fiberAtZero_eq_fiberAt_seriesMap Y hT]
  have e : (⟨η (h s), hT.memK _⟩ : Y.KKj) = ∑ l, (⟨O.B s l, Y.Kj_le (O.hB s l)⟩ : Y.KKj) *
      ⟨O.b l, O.basis_mem_completedField hT l⟩ := by
    apply Subtype.ext; show η (h s) = _; rw [O.hBe s]; simp
  rw [e, fiberAtZero_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fiberAtZero_mul_of_mem_coeffField Y hT _ _ (O.hB s l)]

lemma coeff_restrictToFiber (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFiber (j := j) F) = coeff (Finsupp.mapDomain Subtype.val I) F := rfl

variable [CompleteSpace P]

theorem SubfieldOrthonormalBasis.blockNorm_zero_eq_norm_sum_mul_coords (hT : TaylorExpansionProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : SubfieldOrthonormalBasis Y h) (x : Fin r → P) :
    blockNorm Y.S hj 0 x h = ‖fun l => ∑ s, x s * O.B s l‖ := by
  set E : Fin O.t' → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := fun l => fiberAtZero Y ⟨O.b l, O.basis_mem_completedField hT l⟩ with hEdef
  set y : Fin O.t' → P := fun l => ∑ s, x s * O.B s l with hy
  have hsum : ∑ s, x s • restrictToFiberAt hj 0 (Y.S.Φ (h s)) = ∑ l, y l • E l := by
    simp_rw [O.fiberAt_zero_seriesMap_eq_sum_coords_smul hT, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [hy, Finset.sum_smul]
    rfl
  unfold blockNorm
  rw [hsum]
  set H := ∑ l, y l • E l with hH
  have hE : ∀ l I, ‖coeff I (E l)‖ ≤ 1 := fun l I => (norm_coeff_fiberAtZero_le Y _ I).trans (O.orth.1 l)
  have hcoeffH : ∀ I, coeff I H = ∑ l, y l * coeff I (E l) := fun I => by
    rw [hH, map_sum]; simp [MvPowerSeries.coeff_smul]
  have hup : ∀ I, ‖coeff I H‖ ≤ ‖y‖ := fun I => by
    rw [hcoeffH]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun l _ => ?_
    rw [norm_mul]
    calc ‖y l‖ * ‖coeff I (E l)‖ ≤ ‖y l‖ * 1 := mul_le_mul_of_nonneg_left (hE l I) (norm_nonneg _)
      _ ≤ ‖y‖ := by rw [mul_one]; exact norm_le_pi_norm y l
  have hHbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H := ⟨_, hup⟩
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hup)
  refine (pi_norm_le_iff_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun l₀ => ?_
  obtain ⟨e, Ψ, ⟨c, hc, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  have hcart := Y.hull_matrix_compatible O.t' (fun l => h (O.ι l)) O.A (fun yy a => by
      have := O.orth.2 (fun l => (yy l : P)) (fun l => (yy l).2) a
      simp only [O.hb] at this
      exact this) y l₀
  set G := ∑ b, y b • ∑ l, (O.A b l : P) • Y.Hj.ex (h (O.ι l)) with hG
  have hGbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_expansion _ _))
  have hsub : subst c G = ∑ b, y b • ∑ l, (O.A b l : P) • Ψ (h (O.ι l)) := by
    rw [hG, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hc0)]
    simp only [map_sum, map_smul]
    simp only [coe_substAlgHom, hcΨ]
  have hco : ∀ I, coeff I (∑ b, y b • ∑ l, (O.A b l : P) • Ψ (h (O.ι l))) =
      coeff (Finsupp.mapDomain e I) H := fun I => by
    rw [hcoeffH]
    simp only [map_sum, MvPowerSeries.coeff_smul, hΨ, hEdef, O.fiberAtZero_basis hT, smul_eq_mul, coeff_restrictToFiber, coeff_fiberAt_zero]
  have hGH : Desingularization.NonarchimedeanAnalysis.supNorm (subst c G) = Desingularization.NonarchimedeanAnalysis.supNorm H := by
    rw [hsub]
    unfold Desingularization.NonarchimedeanAnalysis.supNorm
    simp_rw [hco]
    have := (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun J => ‖coeff J H‖)
    simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain] using this
  calc ‖y l₀‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := hcart
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst c G) := (supNorm_subst_of_isPolydiscAutomorphism hc hc0 hGbd).symm
    _ = Desingularization.NonarchimedeanAnalysis.supNorm H := hGH
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end SubfieldOrthonormalBasis

section OrthonormalSnoc

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma exists_mem_coeffField_norm_eq (r : ℝ) (hr : 0 ≤ r) : ∃ x ∈ Y.Kj, ‖x‖ = r := by
  obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
  refine ⟨x, ?_, hxr⟩
  rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) (Y.T.le₁ hx)

lemma isOrthonormal_snoc {F : Subfield P} {t' : ℕ} {b : Fin t' → P} (hb : ContractiveFiniteSums.IsOrthonormal F b) {y : P}
    {c : Fin t' → P} (hc : ∀ l, c l ∈ F)
    (hmin : ∀ c' : Fin t' → P, (∀ l, c' l ∈ F) → ‖y - ∑ l, c l * b l‖ ≤ ‖y - ∑ l, c' l * b l‖)
    {lam : P} (hlamK : lam ∈ F) (hlam : ‖y - ∑ l, c l * b l‖ = ‖lam‖) (hd0 : y - ∑ l, c l * b l ≠ 0) :
    ContractiveFiniteSums.IsOrthonormal F (Fin.snoc (α := fun _ => P) b (lam⁻¹ * (y - ∑ l, c l * b l))) := by
  set d := y - ∑ l, c l * b l with hd
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam)
  set bn := lam⁻¹ * d with hbn
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, ← hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨fun l => ?_, fun c' hc' l => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last, hbn1]
    · rw [Fin.snoc_castSucc]; exact hb.1 i
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set s := ∑ i : Fin t', c' (Fin.castSucc i) * b i
  set γ := c' (Fin.last t')
  have hγK : γ ∈ F := hc' _
  have hγ : ‖γ‖ ≤ ‖s + γ * bn‖ := by
    by_cases hγ0 : γ = 0
    · rw [hγ0, norm_zero]; exact norm_nonneg _
    have e : s + γ * bn = (γ * lam⁻¹) * (y - ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l) := by
      have : ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l =
          ∑ l, c l * b l - lam * γ⁻¹ * s := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hbn]
      field_simp
      rw [hd]; ring
    have hmin' := hmin (fun l => c l - lam * γ⁻¹ * c' (Fin.castSucc l))
      (fun l => F.sub_mem (hc l) (F.mul_mem (F.mul_mem hlamK (F.inv_mem hγK)) (hc' _)))
    rw [e, norm_mul, norm_mul, norm_inv, ← hlam]
    calc ‖γ‖ = ‖γ‖ * ‖d‖⁻¹ * ‖d‖ := by field_simp [norm_ne_zero_iff.2 hd0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (by positivity)
  have hs : ‖s‖ ≤ ‖s + γ * bn‖ := by
    have : ‖s‖ = ‖(s + γ * bn) + -(γ * bn)‖ := by congr 1; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_mul, hbn1, mul_one]; exact hγ
  refine Fin.lastCases ?_ (fun i => ?_) l
  · exact hγ
  · exact (hb.2 (fun i => c' (Fin.castSucc i)) (fun i => hc' _) i).trans hs
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end OrthonormalSnoc

section SubfieldOrthonormalBasisExistence

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

theorem nonempty_subfieldOrthonormalBasis : ∀ (r : ℕ) (h : Fin r → Y.S.M), Nonempty (SubfieldOrthonormalBasis Y h) := by
  intro r
  induction r with
  | zero =>
    intro h
    exact ⟨⟨0, Fin.elim0, fun a => a.elim0, Fin.elim0, fun l => l.elim0,
      ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩⟩
  | succ r ih =>
    intro h
    obtain ⟨O'⟩ := ih (fun i => h i.castSucc)
    set y := η (h (Fin.last r)) with hy
    obtain ⟨c, hc, hmin⟩ := ContractiveFiniteSums.exists_best_approximation Y.Kj_sph O'.b y
    set d := y - ∑ l, c l * O'.b l with hd
    by_cases hd0 : d = 0
    · refine ⟨⟨O'.t', fun l => (O'.ι l).castSucc, O'.A, O'.b, O'.hb, O'.orth,
        Fin.snoc (α := fun _ => Fin O'.t' → P) (fun i => O'.B i) c, fun s l => ?_, fun s => ?_⟩⟩
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · rw [Fin.snoc_last]; exact hc l
        · rw [Fin.snoc_castSucc]; exact O'.hB i l
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · rw [Fin.snoc_last]; exact sub_eq_zero.1 hd0
        · rw [Fin.snoc_castSucc]; exact O'.hBe i
    obtain ⟨lam, hlamK, hlam⟩ := exists_mem_coeffField_norm_eq Y ‖d‖ (norm_nonneg _)
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hlam
      exact hd0 (norm_eq_zero.1 hlam.symm)
    let cK : Fin O'.t' → Y.Kj := fun l => ⟨c l, hc l⟩
    let lamK : Y.Kj := ⟨lam, hlamK⟩
    let A : Matrix (Fin (O'.t' + 1)) (Fin (O'.t' + 1)) Y.Kj :=
      Fin.snoc (α := fun _ => Fin (O'.t' + 1) → Y.Kj)
        (fun l => Fin.snoc (α := fun _ => Y.Kj) (fun m => O'.A l m) 0)
        (Fin.snoc (α := fun _ => Y.Kj) (fun m => -(lamK⁻¹ * ∑ l, cK l * O'.A l m)) lamK⁻¹)
    refine ⟨⟨O'.t' + 1, Fin.snoc (α := fun _ => Fin (r + 1)) (fun l => (O'.ι l).castSucc) (Fin.last r),
      A, Fin.snoc (α := fun _ => P) O'.b (lam⁻¹ * d), fun l => ?_,
      isOrthonormal_snoc O'.orth hc hmin hlamK hlam.symm hd0,
      Fin.snoc (α := fun _ => Fin (O'.t' + 1) → P) (fun i => Fin.snoc (α := fun _ => P) (O'.B i) 0)
        (Fin.snoc (α := fun _ => P) c lam), fun s l => ?_, fun s => ?_⟩⟩
    · refine Fin.lastCases ?_ (fun l₀ => ?_) l
      · rw [Fin.snoc_last, Fin.sum_univ_castSucc]
        simp only [A, Fin.snoc_last, Fin.snoc_castSucc]
        have e1 : ∀ x, ((-(lamK⁻¹ * ∑ l, cK l * O'.A l x) : Y.Kj) : P) =
            -(lam⁻¹ * ∑ l, c l * (O'.A l x : P)) :=
          fun x => by simp [cK, lamK]
        have e2 : ((lamK⁻¹ : Y.Kj) : P) = lam⁻¹ := by simp [lamK]
        simp only [e1, e2]
        rw [hd]
        have key : ∑ l, c l * O'.b l =
            ∑ x, (∑ l, c l * (O'.A l x : P)) * η (h (O'.ι x).castSucc) := by
          simp only [O'.hb, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring
        rw [key, mul_sub, Finset.mul_sum]
        simp only [neg_mul, Finset.sum_neg_distrib]
        have e3 : ∀ x, lam⁻¹ * ((∑ l, c l * (O'.A l x : P)) * η (h (O'.ι x).castSucc)) =
            lam⁻¹ * (∑ l, c l * (O'.A l x : P)) * η (h (O'.ι x).castSucc) := fun x => by ring
        simp only [e3]
        ring
      · rw [Fin.snoc_castSucc, Fin.sum_univ_castSucc]
        simp only [A, Fin.snoc_last, Fin.snoc_castSucc, Subfield.coe_zero, zero_mul, add_zero]
        exact O'.hb l₀
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · rw [Fin.snoc_last]
        refine Fin.lastCases ?_ (fun m => ?_) l
        · rw [Fin.snoc_last]; exact hlamK
        · rw [Fin.snoc_castSucc]; exact hc m
      · rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun m => ?_) l
        · rw [Fin.snoc_last]; exact Y.Kj.zero_mem
        · rw [Fin.snoc_castSucc]; exact O'.hB i m
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · rw [Fin.snoc_last, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hd]
        ring
      · rw [Fin.snoc_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, zero_mul, add_zero]
        exact O'.hBe i
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end SubfieldOrthonormalBasisExistence

section IsometricDeckExtensionNorm

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} {Y : DescentLevel p η t j hj .top}

lemma norm_sum_apply_mul_of_isIsometricExtensionOfDeck {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) {ι : Type*} [Fintype ι]
    (c : ι → Y.Kj) (h : ι → Y.S.M) :
    ‖∑ i, (d (c i) : P) * η (h i)‖ = ‖∑ i, (c i : P) * η (h i)‖ := by
  let e := Fintype.equivFin ι
  have := hd.2.2 (Fintype.card ι) (fun s => c (e.symm s)) (fun s => h (e.symm s))
  rwa [e.symm.sum_comp (fun i => (d (c i) : P) * η (h i)), e.symm.sum_comp (fun i => (c i : P) * η (h i))] at this

lemma norm_apply_of_isIsometricExtensionOfDeck {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) (x : Y.Kj) :
    ‖(d x : P)‖ = ‖(x : P)‖ := norm_eq_of_norm_sub_le_mul hdisp (hd.2.1 x)

noncomputable def SubfieldOrthonormalBasis.map {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj}
    (hd : IsIsometricExtensionOfDeck Y δ₀ d) {r : ℕ} {h : Fin r → Y.S.M} (O : SubfieldOrthonormalBasis Y h) : SubfieldOrthonormalBasis Y h where
  t' := O.t'
  ι := O.ι
  A := fun l l' => d (O.A l l')
  b := fun l => ∑ l', (d (O.A l l') : P) * η (h (O.ι l'))
  hb := fun _ => rfl
  orth := by
    refine ⟨fun l => ?_, fun c hc l => ?_⟩
    · rw [norm_sum_apply_mul_of_isIsometricExtensionOfDeck hd (fun l' => O.A l l') (fun l' => h (O.ι l')), ← O.hb l]; exact O.orth.1 l
    · let c' : Fin O.t' → Y.Kj := fun l => d.symm ⟨c l, hc l⟩
      have hcc : ∀ l, (d (c' l) : P) = c l := fun l => by simp [c']
      have e1 : ∑ l, c l * ∑ l', (d (O.A l l') : P) * η (h (O.ι l')) =
          ∑ q : Fin O.t' × Fin O.t', (d (c' q.1 * O.A q.1 q.2) : P) * η (h (O.ι q.2)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [map_mul, Subfield.coe_mul, hcc]; ring
      have e2 : ∑ q : Fin O.t' × Fin O.t', ((c' q.1 * O.A q.1 q.2 : Y.Kj) : P) * η (h (O.ι q.2)) =
          ∑ l, (c' l : P) * O.b l := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [O.hb l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Subfield.coe_mul]; ring
      rw [e1, norm_sum_apply_mul_of_isIsometricExtensionOfDeck hd (fun q : Fin O.t' × Fin O.t' => c' q.1 * O.A q.1 q.2)
        (fun q : Fin O.t' × Fin O.t' => h (O.ι q.2)), e2]
      calc ‖c l‖ = ‖(c' l : P)‖ := by rw [← hcc l, norm_apply_of_isIsometricExtensionOfDeck hdisp hd]
        _ ≤ _ := O.orth.2 (fun l => (c' l : P)) (fun l => (c' l).2) l
  B := fun s l => d ⟨O.B s l, O.hB s l⟩
  hB := fun s l => (d ⟨O.B s l, O.hB s l⟩).2
  hBe := fun s => by
    have hsplit : ∀ (f : Fin O.t' → P) (g : Fin O.t' → Fin O.t' → P),
        ∑ q : Fin O.t' × Fin O.t', -(f q.1 * g q.1 q.2) * η (h (O.ι q.2)) =
          -∑ l, f l * ∑ l', g l l' * η (h (O.ι l')) := fun f g => by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l' _ => by ring
    let c : Option (Fin O.t' × Fin O.t') → Y.Kj := fun o => Option.elim o 1
      (fun q => -(⟨O.B s q.1, O.hB s q.1⟩ * O.A q.1 q.2))
    let hh : Option (Fin O.t' × Fin O.t') → Y.S.M := fun o => Option.elim o (h s) (fun q => h (O.ι q.2))
    have h0 : ∑ o, (c o : P) * η (hh o) = 0 := by
      rw [Fintype.sum_option]
      simp only [c, hh, Option.elim, Subfield.coe_one, one_mul, Subfield.coe_neg, Subfield.coe_mul]
      rw [hsplit (fun l => O.B s l) (fun l l' => (O.A l l' : P))]
      simp only [← O.hb]
      rw [← O.hBe s, add_neg_cancel]
    have h1 := norm_sum_apply_mul_of_isIsometricExtensionOfDeck hd c hh
    rw [h0, norm_zero, norm_eq_zero, Fintype.sum_option] at h1
    simp only [c, hh, Option.elim, map_one, Subfield.coe_one, one_mul, map_neg, map_mul, Subfield.coe_neg,
      Subfield.coe_mul] at h1
    rw [hsplit (fun l => (d ⟨O.B s l, O.hB s l⟩ : P)) (fun l l' => (d (O.A l l') : P)), ← sub_eq_add_neg,
      sub_eq_zero] at h1
    exact h1
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end IsometricDeckExtensionNorm

section SmallDisplacementSameBlock

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma pi_norm_eq_of_norm_eq {ι : Type*} [Fintype ι] {P : Type u} [NormedField P] {u w : ι → P}
    (h : ∀ i, ‖u i‖ = ‖w i‖) : ‖u‖ = ‖w‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (h i).le.trans (norm_le_pi_norm w i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (h i).ge.trans (norm_le_pi_norm u i)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma hasBoundedCoeffs_baseState_seriesMap (h : Y.S₀.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h) := ⟨_, Y.S₀.vc.contr h⟩

lemma exists_mem_coeffField_apply_eq_of_isDeckTransformation {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : IsDeckTransformation Y.S₀ hj δ₀) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d)
    (m : Fin j) : ∃ hm : η (t (Fin.castLE hj m)) ∈ Y.Kj, (d ⟨_, hm⟩ : P) = η (t (Fin.castLE hj m)) := by
  let tm0 : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hup0 : Y.S₀.Φ tm0 = baseToAll hj (baseMap Y.S₀ hj m) :=
    eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S₀.base ⟨Fin.castLE hj m, m.2⟩)
  let f := ofBounded Y (hasBoundedCoeffs_baseState_seriesMap Y tm0)
  have hξ : Y.ξ f = η (t (Fin.castLE hj m)) := Y.ξ_L tm0 f rfl
  have hm : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
    rw [Y.Kj_eq]
    exact (le_sup_right : Subfield.closure _ ≤ _)
      (Subfield.subset_closure ⟨f, baseMap Y.S₀ hj m, hup0, hξ.symm⟩)
  refine ⟨hm, ?_⟩
  rw [hd.1 f f (baseMap Y.S₀ hj m) ⟨_, hm⟩ hup0 (by rw [hδ.2.1 m]; exact hup0) hξ.symm, hξ]

variable [CompleteSpace P] [CharP P p]

theorem sameBlock_zero_of_displacement_lt_one (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hT : TaylorExpansionProperties Y) (hFiberPreserving : IsometriesPermuteFibers Y.S hj)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj}
    (hd : IsIsometricExtensionOfDeck Y δ₀ d) {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a) : SameBlock Y.S hj 0 a := by
  set ρ := displacement δ₀
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have haρ := norm_le_displacement_of_isDeckDisplacementValue Y hδ.1 hval
  have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => (haρ m).trans_lt hdisp
  obtain ⟨g, hgiso, hgK⟩ := exists_isometric_algEquiv_eq_evalTaylorAtBasePoint Y hUE hT ha hρ0 hdisp haρ
  have hgd : ∀ x : Y.Kj, g x = d x := fun x => by
    have := hgK (Subfield.inclusion Y.Kj_le x)
    rw [evalTaylorAtBasePoint_eq_of_isIsometricExtensionOfDeck Y hUU hδ.1 hdisp hval hd ha x] at this; exact this
  have hA : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (extendByZero hj a) := fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp
  have hgη : ∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero hj a) (Y.S.Φ h) := fun h => by
    have := hgK ⟨η h, hT.memK h⟩; rw [evalTaylorAtBasePoint_apply, hT.taylor_eq_seriesMap h _ rfl] at this; exact this
  have hconst : ∀ h : Y.S.M, Desingularization.NonarchimedeanAnalysis.evalTsum 0 (Y.S.Φ h) = η h := fun h => by
    rw [evalTsum_zero]; exact Y.S.vc.const h
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin n → P) := fun i => by simp
  have hP := (hFiberPreserving.1 g (extendByZero hj a) hgiso hA hgη).2 0 (extendByZero hj a) 0 (extendByZero hj a) h0D hA h0D hA
    (fun h => by rw [hconst, hgη]) (fun h => by rw [hconst, hgη])
  have hpa : (fun m => extendByZero hj a (Fin.castLE hj m)) = a := funext (extendByZero_castLE hj a)
  have hblk : ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → Y.S.M),
      blockNorm Y.S hj a (fun s => g (x s)) h = blockNorm Y.S hj 0 x h := fun r x h => by
    have := hP.2 r x h; rw [hpa] at this; exact this
  refine ⟨⟨fun m => by simp, ha, fun m => ?_⟩, fun r x h => ?_⟩
  · let tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hup : Y.S.Φ tm = baseToAll hj (baseMap Y.S hj m) :=
      eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S.base ⟨Fin.castLE hj m, m.2⟩)
    obtain ⟨hm, hdm⟩ := exists_mem_coeffField_apply_eq_of_isDeckTransformation Y hδ hd m
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum a (baseMap Y.S hj m) = g (η tm) := by
      rw [hgη, hup, evalTsum_baseToAll, hpa]
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap Y.S hj m) = η tm := by
      rw [evalTsum_zero, ← constantCoeff_baseToAll hj, ← hup, ← evalTsum_zero, hconst]
    rw [e1, e2]
    have : g (η tm) = d ⟨_, hm⟩ := hgd ⟨_, hm⟩
    rw [this, hdm]
  · obtain ⟨O⟩ := nonempty_subfieldOrthonormalBasis Y r h
    have e := hblk r (fun s => g.symm (x s)) h
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, O.blockNorm_zero_eq_norm_sum_mul_coords hT (fun s => g.symm (x s)), (O.map hdisp hd).blockNorm_zero_eq_norm_sum_mul_coords hT x]
    show ‖(fun l : Fin O.t' => ∑ s, x s * (d ⟨O.B s l, O.hB s l⟩ : P))‖ =
      ‖(fun l : Fin O.t' => ∑ s, g.symm (x s) * O.B s l)‖
    refine (pi_norm_eq_of_norm_eq fun l => ?_).symm
    calc ‖∑ s, g.symm (x s) * O.B s l‖ = ‖g (∑ s, g.symm (x s) * O.B s l)‖ := (hgiso _).symm
      _ = _ := by
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, AlgEquiv.apply_symm_apply]
        congr 1
        exact hgd ⟨O.B s l, O.hB s l⟩
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end SmallDisplacementSameBlock
