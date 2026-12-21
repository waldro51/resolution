module

public import Desingularization.LogResolution.AdditivePolynomials.EvaluationRingHom

@[expose] public section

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
