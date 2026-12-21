import Desingularization.LogResolution.AdditivePolynomials.AdmissibleAutomorphism

section SubfieldCoordinates

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma isOrthonormalPBasis_congr {P : Type u} [NormedField P] {p j : ℕ} {A B : Subfield P} (h : A = B) (u : Fin j → A)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (⟨u i, h ▸ (u i).2⟩ : B)) := by
  subst h
  exact hu

lemma X_castLE_eq_baseToAll_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (X m) := by
  unfold baseToAll
  rw [subst_X (hasSubst_X_castLE hj)]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

def restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : U.K' →+* U.K' where
  toFun x := ⟨δ ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩, (h.stab _).1 x.2⟩
  map_one' := Subtype.ext (by
    have : (⟨((1 : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (1 : U.K').2⟩ : U.AA) = 1 := rfl
    simp only [this, map_one]; rfl)
  map_mul' x y := Subtype.ext (by
    have : (⟨((x * y : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (x * y).2⟩ : U.AA) =
      ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ * ⟨y, mem_adjoinRangeClosure_of_mem_coeffField U y.2⟩ := rfl
    simp only [this, map_mul]; rfl)
  map_zero' := Subtype.ext (by
    have : (⟨((0 : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (0 : U.K').2⟩ : U.AA) = 0 := rfl
    simp only [this, map_zero]; rfl)
  map_add' x y := Subtype.ext (by
    have : (⟨((x + y : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (x + y).2⟩ : U.AA) =
      ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ + ⟨y, mem_adjoinRangeClosure_of_mem_coeffField U y.2⟩ := rfl
    simp only [this, map_add]; rfl)

lemma coe_restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (x : U.K') :
    ((restrictSubfield h x : U.K') : P) = δ ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ := rfl

lemma exists_lt_one_norm_restrictSubfield_sub_le {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    ∃ c : ℝ, c < 1 ∧ ∀ x : U.K', ‖restrictSubfield h x - x‖ ≤ c * ‖x‖ := by
  obtain ⟨c, hc1, hc⟩ := h.near
  exact ⟨c, hc1, fun x => hc ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ x.2⟩

lemma norm_restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (x : U.K') : ‖restrictSubfield h x‖ = ‖x‖ :=
  h.iso ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩

def coordInSubfield (hK : Y.Kj = U.K') (i : Fin j) : U.K' := ⟨Y.uj i, hK ▸ (Y.uj i).2⟩

lemma isOrthonormalPBasis_coordInSubfield (hK : Y.Kj = U.K') : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (coordInSubfield (Y := Y) (U := U) hK) :=
  isOrthonormalPBasis_congr hK _ Y.opbj

lemma apply_coeffCoords_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    (δ ⟨Y.uj i, mem_adjoinRangeClosure_of_mem_coeffField U (coordInSubfield hK i).2⟩ : P) = Y.ξ (ofBoundedBaseSeries Y (hδ₀.1.1 i).1.hasBoundedCoeffs) := by
  refine hi _ (ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)) _ (X i) rfl ?_ ?_
  · rw [coe_ofBoundedBaseSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  · exact Y.uj_eq i _ (by rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X])

lemma coeffCoords_eq_boundedEval_X (i : Fin j) : (Y.uj i : P) = Y.ξ (ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) :=
  Y.uj_eq i _ (by rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X])

lemma norm_apply_coeffCoords_sub_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    ‖(δ ⟨Y.uj i, mem_adjoinRangeClosure_of_mem_coeffField U (coordInSubfield hK i).2⟩ : P) - Y.uj i‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ i - X i) := by
  rw [apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi, coeffCoords_eq_boundedEval_X, ← map_sub, Y.ξ_iso]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ i) := (hδ₀.1.1 i).1.hasBoundedCoeffs
  show Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj (δ₀ i) - baseToAll hj (X i)) = _
  rw [← baseToAll_sub, supNorm_baseToAll hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i))]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end SubfieldCoordinates

section AutomorphismDisplacement

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

def coordInClosure (U : FramedSeriesSetting k p η j) (i : Fin j) : U.AA := ⟨U.u i, mem_adjoinRangeClosure_of_mem_coeffField U (U.u i).2⟩

noncomputable def displacement (U : FramedSeriesSetting k p η j) (δ : U.AA ≃+* U.AA) : ℝ := ⨆ i, ‖(δ (coordInClosure U i) : P) - U.u i‖

lemma displacement_nonneg (δ : U.AA ≃+* U.AA) : 0 ≤ displacement U δ := Real.iSup_nonneg fun _ => norm_nonneg _

lemma displacement_eq_iSup_restrictSubfield_baseCoords {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (U.u i) - U.u i‖ := rfl

lemma displacement_lt_one {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : displacement U δ < 1 := by
  obtain ⟨c, hc1, hc⟩ := h.near
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  refine lt_of_le_of_lt (Real.iSup_le (fun i => (hc _ (U.u i).2).trans ?_) hc0) (max_lt hc1 (by norm_num))
  have := norm_le_one_of_isOrthonormalPBasis U.opb i
  calc c * ‖((coordInClosure U i : U.AA) : P)‖ ≤ max c 0 * ‖((coordInClosure U i : U.AA) : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left this hc0
    _ = max c 0 := mul_one _

variable (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p)
include hU hT

lemma norm_apply_sub_le_displacement_mul {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (y : U.AA) (hy : (y : P) ∈ U.K') :
    ‖(δ y : P) - y‖ ≤ displacement U δ * ‖(y : P)‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have := norm_sub_le_iSup_mul_norm hU hT U.u U.opb (restrictSubfield h) hc1 hc ⟨y, hy⟩
  rw [← displacement_eq_iSup_restrictSubfield_baseCoords] at this
  exact this

lemma displacement_eq_iSup_restrictSubfield_coordInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (coordInSubfield hK i) - coordInSubfield hK i‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  rw [displacement_eq_iSup_restrictSubfield_baseCoords h]
  exact le_antisymm (iSup_displacement_le_of_isOrthonormalPBasis hU hT (coordInSubfield hK) U.u (isOrthonormalPBasis_coordInSubfield hK) U.opb (restrictSubfield h) hc1 hc)
    (iSup_displacement_le_of_isOrthonormalPBasis hU hT U.u (coordInSubfield hK) U.opb (isOrthonormalPBasis_coordInSubfield hK) (restrictSubfield h) hc1 hc)

lemma displacement_eq_displacement_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) : displacement U δ = Desingularization.LogResolution.DeckTransformations.displacement δ₀ := by
  rw [displacement_eq_iSup_restrictSubfield_coordInSubfield hU hT hK h, Desingularization.LogResolution.DeckTransformations.displacement]
  congr 1; ext i
  exact norm_apply_coeffCoords_sub_of_isInducedByDeck hK hδ₀ hi i

lemma isAdmissibleAut_eq_of_isInducedByDeck (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA) {δ δ' : U.AA ≃+* U.AA}
    (h : IsAdmissibleAut Y U δ) (h' : IsAdmissibleAut Y U δ') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hi : IsInducedByDeck Y U δ₀ δ) (hi' : IsInducedByDeck Y U δ₀ δ') : δ = δ' := by
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  obtain ⟨c', hc1', hc'⟩ := exists_lt_one_norm_restrictSubfield_sub_le h'
  have hres : restrictSubfield h = restrictSubfield h' := by
    refine (hU U.K' (Fin j) (coordInSubfield hK) (isOrthonormalPBasis_coordInSubfield hK) U.K' (restrictSubfield h') (fun x => (norm_restrictSubfield h' x).le)).1
      (restrictSubfield h) (max c c') (max_lt hc1 hc1') (fun x => ?_) (fun i => ?_)
    · have e : restrictSubfield h x - restrictSubfield h' x = (restrictSubfield h x - x) - (restrictSubfield h' x - x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le
        ((hc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hc' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · apply Subtype.ext
      rw [coe_restrictSubfield, coe_restrictSubfield]
      exact (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi i).trans (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi' i).symm
  have hAA : (U.AA : Set P) = closure (combinationSubring U.K' (rangeSubring η) : Set P) := by rw [← hA]; rfl
  have := ringHom_ext_of_isometry U.AA hAA δ.toRingHom δ'.toRingHom h.iso h'.iso (fun y hy => ?_) (fun y hy => ?_)
  · exact RingEquiv.ext fun y => congrArg (fun φ : U.AA →+* U.AA => φ y) this
  · have := congrArg (fun φ : U.K' →+* U.K' => ((φ ⟨y, hy⟩ : U.K') : P)) hres
    exact Subtype.ext this
  · obtain ⟨g, hg⟩ := hy
    have : y = ⟨η g, U.hL g⟩ := Subtype.ext hg.symm
    rw [this]; show δ _ = δ' _; rw [h.fixes_range, h'.fixes_range]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end AutomorphismDisplacement

section EvaluationDifferenceNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {ε : ℝ}

lemma norm_mul_sub_mul_le {x x' y y' : P} (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h1 : ‖x - x'‖ ≤ ε)
    (h2 : ‖y - y'‖ ≤ ε) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul h1 hy (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (by simp)
  · exact (mul_le_mul hx' h2 (norm_nonneg _) zero_le_one).trans (by simp)

lemma norm_pow_sub_pow_le {x x' : P} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hε : 0 ≤ ε) (h : ‖x - x'‖ ≤ ε) :
    ∀ e : ℕ, ‖x ^ e - x' ^ e‖ ≤ ε
  | 0 => by simpa using hε
  | e + 1 => by
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx') hx
      (norm_pow_sub_pow_le hx hx' hε h e) h

lemma norm_monomialEval_sub_le {z b : Fin j → P} (hε : 0 ≤ ε) (hz : ∀ m, ‖z m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) (I : Fin j →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ ε := by
  classical
  have hp : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I = ∏ m, a m ^ I m := fun a =>
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  rw [hp, hp]
  have hle : ∀ (a : Fin j → P), (∀ m, ‖a m‖ ≤ 1) → ∀ s : Finset (Fin j), ‖∏ m ∈ s, a m ^ I m‖ ≤ 1 :=
    fun a ha s => by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha m)
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb a)) (hle z hz s)
      (norm_pow_sub_pow_le (hz a) (hb a) hε (hzb a) _) ih

lemma norm_evalTsum_sub_evalTsum_le [CompleteSpace P] {z b : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (hε : 0 ≤ ε)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - Desingularization.NonarchimedeanAnalysis.evalTsum b f‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz hf).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb hf)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  exact mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (norm_monomialEval_sub_le hε (fun m => (hz m).le) (fun m => (hb m).le) hzb I)
    (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end EvaluationDifferenceNorm

section TaylorBase

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j}

noncomputable def taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fiberCoeff hj (Y.tayj x) 0

lemma coeff_taylorBase (x : Y.KKj) (J : Fin j →₀ ℕ) :
    coeff J (taylorBase Y x) = coeff (Finsupp.mapDomain (Fin.castLE hj) J) (Y.tayj x) := by
  rw [taylorBase, coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero]

lemma constantCoeff_taylorBase (x : Y.KKj) : constantCoeff (taylorBase Y x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorBase, Finsupp.mapDomain_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]

lemma norm_coeff_taylorBase_le (x : Y.KKj) (J : Fin j →₀ ℕ) : ‖coeff J (taylorBase Y x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_taylorBase]
  exact Y.tayj_le x _

lemma hasBoundedCoeffs_taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorBase Y x) := ⟨_, norm_coeff_taylorBase_le Y x⟩

lemma supNorm_taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.supNorm (taylorBase Y x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorBase_le Y x))
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_taylorBase Y x) 0
  rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorBase] at h

lemma taylorBase_add (x y : Y.KKj) : taylorBase Y (x + y) = taylorBase Y x + taylorBase Y y := by
  rw [taylorBase, map_add, fiberCoeff_add]
  rfl

lemma taylorBase_one : taylorBase Y 1 = 1 := by
  rw [taylorBase, map_one, ← map_one (C (σ := Fin n) (R := P)), fiberCoeff_C_zero, map_one]

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hSt

lemma baseToAll_taylorBase (x : Y.KKj) (hx : (x : P) ∈ Y.Kj) : baseToAll hj (taylorBase Y x) = Y.tayj x :=
  baseToAll_fiberCoeff_zero_of_varsSubset hj (hSt x hx)

lemma taylorBase_mul (x y : Y.KKj) (hx : (x : P) ∈ Y.Kj) (hy : (y : P) ∈ Y.Kj) :
    taylorBase Y (x * y) = taylorBase Y x * taylorBase Y y := by
  apply eq_of_baseToAll_eq hj
  rw [baseToAll_mul, baseToAll_taylorBase Y hSt _ (Y.Kj.mul_mem hx hy), baseToAll_taylorBase Y hSt _ hx, baseToAll_taylorBase Y hSt _ hy, map_mul]

variable {Y}

omit hSt in
lemma coe_mem_coeffField (hK : Y.Kj = U.K') (x : U.K') : (x : P) ∈ Y.Kj := by
  rw [hK]
  exact x.2

noncomputable def taylorSubfieldHom (hK : Y.Kj = U.K') : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := taylorBase Y ⟨x, Y.Kj_le (coe_mem_coeffField hK x)⟩
  map_one' := taylorBase_one Y
  map_mul' x y := taylorBase_mul Y hSt ⟨x, _⟩ ⟨y, _⟩ (coe_mem_coeffField hK x) (coe_mem_coeffField hK y)
  map_zero' := by
    have := taylorBase_add Y 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  map_add' x y := taylorBase_add Y ⟨x, _⟩ ⟨y, _⟩

lemma taylorSubfieldHom_apply (hK : Y.Kj = U.K') (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    taylorSubfieldHom hSt hK x = taylorBase Y x' := by
  have h : x' = ⟨x, Y.Kj_le (coe_mem_coeffField hK x)⟩ := Subtype.ext hx
  rw [h]
  rfl

lemma taylorBase_coeffCoords (i : Fin j) : taylorBase Y ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ = C (Y.uj i : P) + X i := by
  have h1 : (⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj i) := by
    apply Subtype.ext
    have hf : ((ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) =
        X (Fin.castLE hj i) := by
      rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X]
    rw [Y.εj_eq _ _ hf]
    exact Y.uj_eq i _ hf
  have hv : ((Y.εj (Fin.castLE hj i) : Y.KKj) : P) = Y.uj i := (congrArg Subtype.val h1).symm
  rw [h1, taylorBase, Y.tayj_ε, fiberCoeff_add, fiberCoeff_C_zero, fiberCoeff_X_castLE_zero, hv]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end TaylorBase

section DeckSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma hasBoundedCoeffs_sub_X_of_isDeckTransformation {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ₀.1.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

noncomputable def deckShiftSubfield (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    U.K' := ⟨Y.ξ (ofBoundedBaseSeries Y (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)), by rw [← hK]; exact boundedEval_mem_coeffField_of_eq_baseToAll Y _ _ (coe_ofBoundedBaseSeries Y _)⟩

lemma norm_deckShiftSubfield (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckShiftSubfield hK hδ₀ m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  show ‖Y.ξ _‖ = _
  rw [Y.ξ_iso, coe_ofBoundedBaseSeries, supNorm_baseToAll hj (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)]

lemma norm_deckShiftSubfield_le (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckShiftSubfield hK hδ₀ m‖ ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := by
  rw [norm_deckShiftSubfield]
  exact (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Finite.bddAbove_range _) m).trans
    (le_max_left _ _)

lemma restrictSubfield_coordInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    restrictSubfield h (coordInSubfield hK i) = coordInSubfield hK i + deckShiftSubfield hK hδ₀ i := by
  apply Subtype.ext
  rw [coe_restrictSubfield]
  show (δ ⟨Y.uj i, _⟩ : P) = Y.uj i + Y.ξ _
  rw [apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi, coeffCoords_eq_boundedEval_X, ← map_add]
  congr 1
  apply Subtype.ext
  show baseToAll hj (δ₀ i) = baseToAll hj (X i) + baseToAll hj (δ₀ i - X i)
  rw [← baseToAll_add]
  congr 1
  ring

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def deckSubstitution (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) :
    Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)

lemma norm_coeff_taylorSubfieldHom_le (hK : Y.Kj = U.K') (x : U.K') (J : Fin j →₀ ℕ) :
    ‖coeff J (taylorSubfieldHom hSt hK x)‖ ≤ ‖x‖ :=
  norm_coeff_taylorBase_le Y _ J

lemma hasBoundedCoeffs_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubfieldHom hSt hK x) :=
  ⟨_, norm_coeff_taylorSubfieldHom_le hSt hK x⟩

lemma supNorm_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (taylorSubfieldHom hSt hK x) = ‖x‖ := supNorm_taylorBase Y _

lemma constantCoeff_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : constantCoeff (taylorSubfieldHom hSt hK x) = x := constantCoeff_taylorBase Y _

lemma isAdmissibleSubst_deckSubstitution (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) (deckSubstitution hSt hK hδ₀) := by
  intro m
  have ha := norm_deckShiftSubfield_le hK hδ₀ m
  have h1 : max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 ≤ 1 := (max_lt hd (by norm_num)).le
  refine ⟨fun I => ?_, ?_⟩
  · rw [deckSubstitution, map_add]
    refine (norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_taylorSubfieldHom_le hSt hK _ I).trans (ha.trans h1)))
    rw [coeff_X]
    split_ifs <;> simp
  · rw [deckSubstitution, map_add, constantCoeff_X, zero_add, constantCoeff_taylorSubfieldHom]
    exact ha

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end DeckSubstitution

section TaylorEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}
  (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def evalTaylorHom [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    U.K' →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSubfieldHom hSt hK x)
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
  map_mul' x y := by simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hasBoundedCoeffs_taylorSubfieldHom hSt hK _) (hasBoundedCoeffs_taylorSubfieldHom hSt hK _)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
  map_add' x y := by simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hasBoundedCoeffs_taylorSubfieldHom hSt hK _) (hasBoundedCoeffs_taylorSubfieldHom hSt hK _)

lemma evalTaylorHom_apply [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (x : U.K') :
    evalTaylorHom hSt hK z hz x = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSubfieldHom hSt hK x) := rfl

theorem comp_deckSubstitution_taylorSubfieldHom (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    (x : U.K') : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x) = taylorSubfieldHom hSt hK (restrictSubfield h x) := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hra0 : 0 ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := le_max_right _ _
  have hra1 : max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 < 1 := max_lt hd (by norm_num)
  have hadm := isAdmissibleSubst_deckSubstitution hSt hK hδ₀ hd
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have hbT : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubfieldHom hSt hK y) := hasBoundedCoeffs_taylorSubfieldHom hSt hK
  have key : ∀ b : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b →
      Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x)) = Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h x)) := by
    intro b hb
    obtain ⟨ρb, hρb0, hρb1, hρb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρb (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0)) (deckSubstitution hSt hK hδ₀) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_right _ _)
    have hτb : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) = b m + Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)) :=
      fun m => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum b (X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)) = _
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (hbT _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hτb_le : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) - b m‖ ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := fun m => by
      rw [hτb, add_sub_cancel_left]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans
        (by rw [supNorm_taylorSubfieldHom]; exact norm_deckShiftSubfield_le hK hδ₀ m)
    have hτbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) := fun m => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)‖ < 1
      have e : Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) = (Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) - b m) + b m := by ring
      rw [e]
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ((hτb_le m).trans_lt hra1) (hb m))
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm' (le_max_of_le_left hρb0) (max_lt hρb1 hra1)
      (fun m => (hρb m).trans (le_max_left _ _)) (hbT x)]
    have hφn : ∀ y, ‖((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) y‖ ≤ ‖y‖ := fun y => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))‖ ≤ _
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans (by rw [supNorm_taylorSubfieldHom, norm_restrictSubfield])
    have hclose : ∀ y, ‖evalTaylorHom hSt hK _ hτbD y - ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) y‖ ≤
        max (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) c * ‖y‖ := fun y => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) -
        Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))‖ ≤ _
      have e : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) -
          Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y)) =
          (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) - Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK y)) +
          (Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK y) - Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))) := by ring
      rw [e]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (norm_evalTsum_sub_evalTsum_le hτbD hb hra0 hτb_le (hbT y)).trans ?_
        rw [supNorm_taylorSubfieldHom]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbT _) (hbT _), ← map_sub]
        refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans ?_
        rw [supNorm_taylorSubfieldHom, norm_sub_rev]
        exact (hc y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hagree : ∀ i, evalTaylorHom hSt hK _ hτbD (coordInSubfield hK i) =
        ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) (coordInSubfield hK i) := by
      intro i
      show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK (coordInSubfield hK i)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h (coordInSubfield hK i)))
      have hT : taylorSubfieldHom hSt hK (coordInSubfield hK i) = C (Y.uj i : P) + X i := by
        rw [taylorSubfieldHom_apply hSt hK _ ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ rfl, taylorBase_coeffCoords hSt i]
      rw [restrictSubfield_coordInSubfield hK h hδ₀ hi, map_add, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hτbD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)) (hbT _),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, hτb]
      ring
    have := (hU U.K' (Fin j) (coordInSubfield hK) (isOrthonormalPBasis_coordInSubfield hK) P ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) hφn).1
      (evalTaylorHom hSt hK _ hτbD) _ (max_lt hra1 hc1) hclose hagree
    exact congrArg (fun φ : U.K' →+* P => φ x) this
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hra0 hra1.le (hbT x)
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField Y.T.big (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 (hbT _)) fun b hb => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hb1 (hbT _), key b hb, sub_self])

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end TaylorEvaluation
