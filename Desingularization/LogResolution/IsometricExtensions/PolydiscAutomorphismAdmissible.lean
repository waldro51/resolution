module

public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange

@[expose] public section

section RescaledNonconstantPart

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

noncomputable def rescaledNonconstPart (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : P) (x : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.rescale l (β x - C (constantCoeff (β x)))

lemma isRestricted_rescaledNonconstPart {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {l : P} (hl1 : ‖l‖ < 1) (x : Fin j) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (rescaledNonconstPart β l x) := by
  classical
  obtain ⟨B, hB⟩ := hb x
  intro ε hε
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_le_norm_of_norm_le_geometric (C := B) (norm_nonneg l) hl1 (fun I => ?_) ε hε
  rw [rescaledNonconstPart, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.coeff_rescale, norm_mul, norm_pow, mul_comm, map_sub]
  refine mul_le_mul_of_nonneg_right ((Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_sub_le_max _ _).trans (max_le (hB I) ?_)) (by positivity)
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hB 0
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hB 0)

lemma evalTsum_map_rescaledNonconstPart (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (l : P) {z : Fin j → Q} (hz : ∀ m, ‖i l * z m‖ < 1) (x : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (rescaledNonconstPart β l x)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i l * z m) (map i (β x)) - i (constantCoeff (β x)) := by
  rw [rescaledNonconstPart, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.map_rescale, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_rescale, map_sub, map_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_map i hi (hb x)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma formalPartialDeriv_rescaledNonconstPart (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : P) (x m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x) = C l * Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.rescale l (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β x)) := by
  rw [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.formalPartialDeriv_eq_pderiv, rescaledNonconstPart, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.pderiv_rescale, map_sub, MvPowerSeries.pderiv_C, sub_zero,
    ← Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.formalPartialDeriv_eq_pderiv]

lemma evalTsum_map_formalPartialDeriv_rescaledNonconstPart (i : P →+* Q) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : P) (z : Fin j → Q) (x m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x))) = i l * Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i l * z m) (map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β x))) := by
  rw [formalPartialDeriv_rescaledNonconstPart, map_mul, map_C, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_C_mul, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.map_rescale, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_rescale]

theorem finite_zeros_and_isSeparable_rescaledNonconstPart (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {l : P} (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    {z : Fin j → Q | (∀ m, ‖z m‖ ≤ 1) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (rescaledNonconstPart β l x)) = 0}.Finite ∧
    ∀ z : Fin j → Q, (∀ m, ‖z m‖ ≤ 1) → (∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (rescaledNonconstPart β l x)) = 0) →
      ∀ m, @IsSeparable P Q _ _ i.toAlgebra (z m) := by
  letI : Algebra P Q := i.toAlgebra
  letI : NormedAlgebra P Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]
        exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hi]) }
  have hmap : (algebraMap P Q) = i := rfl
  have hc : 0 < ‖l‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := by
    have := norm_pos_iff.2 hj.1
    have := norm_pos_iff.2 hl0
    positivity
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ‖l‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun x m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x))))‖ := by
    intro a ha
    rw [hmap]
    have hz : ∀ m, ‖i l * a m‖ < 1 := fun m => by
      rw [norm_mul, hi]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha m)).trans_lt hl1
    have e1 : (Matrix.of fun x m => Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x)))) =
        i l • Matrix.of fun x m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i l * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i (β x))) := by
      ext x m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [evalTsum_map_formalPartialDeriv_rescaledNonconstPart, formalPartialDeriv_map]
    rw [e1, Matrix.det_smul, ← evalTsum_jacobian (fun x => map i (β x))
      (fun x => hasBoundedCoeffs_map i hi (hb x)) hz, jacobian_map,
      Fintype.card_fin, norm_mul, norm_pow, hi, norm_evalTsum_of_hasConstantNorm (hasConstantNorm_map i hi hj) hz,
      constantCoeff_map, hi]
  have := hFZ P Q j (rescaledNonconstPart β l) _ hc (fun x => isRestricted_rescaledNonconstPart hb hl1 x) hjac
  rw [hmap] at this
  exact this

lemma exists_eq_of_isSeparable_of_isAlgClosed [IsAlgClosed P] (i : P →+* Q) {y : Q}
    (hy : @IsSeparable P Q _ _ i.toAlgebra y) : ∃ c, i c = y := by
  letI : Algebra P Q := i.toAlgebra
  have hint := hy.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible P (minpoly.irreducible hint)
  have h2 : (minpoly P y).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h2
  exact ⟨c, hc⟩

theorem finite_zeros_norm_le_and_mem_range [IsAlgClosed P] (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {l : P} (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    {a : Fin j → Q | (∀ m, ‖a m‖ ≤ ‖l‖) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x))}.Finite ∧
    ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ ‖l‖) → (∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x))) →
      ∃ c : Fin j → P, ∀ m, i (c m) = a m := by
  obtain ⟨hfin, hsep⟩ := finite_zeros_and_isSeparable_rescaledNonconstPart hFZ hb hj i hi hl0 hl1
  have hil : i l ≠ 0 := (map_ne_zero i).2 hl0
  have hnl : ‖i l‖ = ‖l‖ := hi l
  have key : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ ‖l‖) →
      (∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x))) →
      (∀ m, ‖a m / i l‖ ≤ 1) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a m / i l) (map i (rescaledNonconstPart β l x)) = 0 := by
    intro a ha hz
    have hn : ∀ m, ‖a m / i l‖ ≤ 1 := fun m => by
      rw [norm_div, hnl]
      exact div_le_one_of_le₀ (ha m) (norm_nonneg _)
    have he : (fun m => i l * (a m / i l)) = a := by
      funext m
      field_simp
    refine ⟨hn, fun x => ?_⟩
    have hz' : ∀ m, ‖i l * (a m / i l)‖ < 1 := fun m => by
      rw [mul_div_cancel₀ _ hil]
      exact (ha m).trans_lt hl1
    rw [evalTsum_map_rescaledNonconstPart i hi hb l hz' x, he, hz x, sub_self]
  refine ⟨(hfin.image fun z m => i l * z m).subset fun a ha => ?_, fun a ha hz => ?_⟩
  · obtain ⟨h1, h2⟩ := key a ha.1 ha.2
    exact ⟨fun m => a m / i l, ⟨h1, h2⟩, by funext m; field_simp⟩
  · obtain ⟨h1, h2⟩ := key a ha hz
    have hc := fun m => exists_eq_of_isSeparable_of_isAlgClosed i (hsep _ h1 h2 m)
    choose c hc using hc
    refine ⟨fun m => l * c m, fun m => ?_⟩
    rw [map_mul, hc]
    field_simp

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end RescaledNonconstantPart

section FiberThroughOriginFinite

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma exists_ne_zero_le_norm_lt_one (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {ρ : ℝ} (hρ : ρ < 1) : ∃ l : P, l ≠ 0 ∧ ρ ≤ ‖l‖ ∧ ‖l‖ < 1 := by
  obtain ⟨l, hl⟩ := hP.onto (max ρ (1 / 2)) (le_max_of_le_right (by norm_num))
  refine ⟨l, fun h => ?_, by rw [hl]; exact le_max_left _ _, by rw [hl]; exact max_lt hρ (by norm_num)⟩
  rw [h, norm_zero] at hl
  have := le_max_right ρ (1 / 2 : ℝ)
  rw [← hl] at this
  norm_num at this

lemma completeSpace_of_isLargeValuedField (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph

theorem fiberThroughOrigin_map (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m)) = (fun a m => i (a m)) '' Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β := by
  haveI := completeSpace_of_isLargeValuedField hP
  haveI := hP.ac
  ext a
  constructor
  · rintro ⟨ha, hz⟩
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    obtain ⟨l, hl0, hρl, hl1⟩ := exists_ne_zero_le_norm_lt_one hP hρ1
    have hz' : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x)) := fun x => by
      rw [hz x, constantCoeff_map]
    obtain ⟨c, hc⟩ := (finite_zeros_norm_le_and_mem_range hFZ hb hj i hi hl0 hl1).2 a (fun m => (hρ m).trans hρl) hz'
    have hcn : ∀ m, ‖c m‖ < 1 := fun m => by rw [← hi, hc]; exact ha m
    refine ⟨c, ⟨hcn, fun x => i.injective ?_⟩, by funext m; exact hc m⟩
    rw [← evalTsum_map i hi hcn (hb x)]
    have : (fun m => i (c m)) = a := funext hc
    rw [this, hz']
  · rintro ⟨c, ⟨hc, hz⟩, rfl⟩
    refine ⟨fun m => by rw [hi]; exact hc m, fun x => ?_⟩
    rw [evalTsum_map i hi hc (hb x), hz x, constantCoeff_map]

theorem finite_fiberThroughOrigin_norm_le (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {ρ : ℝ} (hρ : ρ < 1) : {a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β | ‖a‖ ≤ ρ}.Finite := by
  haveI := completeSpace_of_isLargeValuedField hP
  haveI := hP.ac
  obtain ⟨l, hl0, hρl, hl1⟩ := exists_ne_zero_le_norm_lt_one hP hρ
  refine ((finite_zeros_norm_le_and_mem_range hFZ hb hj (RingHom.id P) (fun x => rfl) hl0 hl1).1).subset fun a ha => ?_
  refine ⟨fun m => ((norm_le_pi_norm a m).trans ha.2).trans hρl, fun x => ?_⟩
  have := ha.1.2 x
  simpa using this

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end FiberThroughOriginFinite

section IntegralPointLifting

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  {H : Type u} [NormedField H] [IsUltrametricDist H]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] {j : ℕ}

theorem exists_evalTsum_map_eq_of_isIntegral (T : E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) (ξ : E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    (z : Fin j → H) (hz : ∀ m, @IsIntegral E H _ _ T.toAlgebra (z m)) :
    ∃ z' : Fin j → Q, (∀ m, ‖z' m‖ = ‖z m‖) ∧ ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (c : E),
      HasSum (fun I => T (coeff I f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I) (T c) → Desingularization.NonarchimedeanAnalysis.evalTsum z' (map ξ f) = ξ c := by
  letI : Algebra E H := T.toAlgebra
  letI : Algebra E Q := ξ.toAlgebra
  set K := IntermediateField.adjoin E (Set.range z)
  haveI : Algebra.IsAlgebraic E K :=
    IntermediateField.isAlgebraic_adjoin (fun x ⟨m, hm⟩ => hm ▸ hz m)
  let κ : K →ₐ[E] Q := IsAlgClosed.lift
  have hK : ∀ c : E, ‖algebraMap E K c‖ = ‖c‖ := fun c => hT c
  have hκ : ∀ y : K, ‖κ y‖ = ‖y‖ := fun y =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_eq_of_minpoly_eq hK hξ y (κ y) (Algebra.IsIntegral.isIntegral y)
      (minpoly.algHom_eq κ κ.injective y)
  let zK : Fin j → K := fun m => ⟨z m, IntermediateField.subset_adjoin E _ ⟨m, rfl⟩⟩
  refine ⟨fun m => κ (zK m), fun m => hκ (zK m), fun f c hs => ?_⟩
  have hind : Topology.IsInducing K.val :=
    (AddMonoidHomClass.isometry_of_norm K.val (fun _ => rfl)).isEmbedding.isInducing
  have h1 : HasSum (fun I => algebraMap E K (coeff I f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval zK I) (algebraMap E K c) := by
    rw [← hind.hasSum_iff]
    convert hs using 1
    · funext I
      simp only [Function.comp_apply, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]
      rfl
    · rfl
  have hc : Continuous κ := (AddMonoidHomClass.isometry_of_norm κ hκ).continuous
  have h2 := h1.map κ hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  have e3 : κ (algebraMap E K c) = ξ c := κ.commutes c
  rw [← e3]
  refine Eq.trans ?_ h2.tsum_eq
  congr 1; funext I
  simp only [Function.comp_apply, map_mul, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]
  rw [κ.commutes]; rfl

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end IntegralPointLifting

section PolydiscAutomorphismAdmissible

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def ExistsInverseOfIsAutFixingZero : Prop :=
  ∀ (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ → (∀ m, constantCoeff (τ m) = 0) →
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧ (∀ m, constantCoeff (σ m) = 0) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma monomialEval_zero (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
    (by simp [zero_pow (show I m ≠ 0 by simpa using hm)])

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero I hI, mul_zero]), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma isAdmissibleSubst_of_isPolydiscAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [h0 m, norm_zero]; exact hρ⟩

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma constantCoeff_comp_of_constantCoeff_eq_zero {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = constantCoeff f := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (isAdmissibleSubst_of_isPolydiscAutomorphism hτ h0 le_rfl) le_rfl zero_lt_one (a := 0) (fun m => by simp) hf
  rw [evalTsum_zero] at h
  rw [h]
  have hz : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (τ m)) = 0 := by
    funext m
    rw [evalTsum_zero, h0 m]
    rfl
  rw [hz, evalTsum_zero]

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end PolydiscAutomorphismAdmissible
