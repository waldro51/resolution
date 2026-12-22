module

public import Desingularization.LogResolution.ContractionFlows.VisibleFlows
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Desingularization.CompleteValuedFields.AmalgamationDefs

@[expose] public section

section BoundedFractionField

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]

def boundedSeries : Subring (PowerSeries Ω) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
  one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  neg_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg

noncomputable def supNormValuation : Valuation (boundedSeries Ω) ℝ≥0 where
  toFun f := (⟨Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _⟩ : ℝ≥0)
  map_zero' := NNReal.eq (by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((0 : boundedSeries Ω) : PowerSeries Ω) = 0; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero])
  map_one' := NNReal.eq (by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((1 : boundedSeries Ω) : PowerSeries Ω) = 1; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one])
  map_mul' f g := NNReal.eq (by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((f * g : boundedSeries Ω) : PowerSeries Ω) =
      Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω) * Desingularization.NonarchimedeanAnalysis.supNorm (g : PowerSeries Ω)
    simp only [Subring.coe_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_max, NNReal.coe_mk, Subring.coe_add]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le f.2 g.2

lemma coe_supNormValuation_apply (f : boundedSeries Ω) : (supNormValuation Ω f : ℝ) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω) := rfl

lemma nonZeroDivisors_le_supp_primeCompl : nonZeroDivisors (boundedSeries Ω) ≤ (supNormValuation Ω).supp.primeCompl := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  show s ∉ (supNormValuation Ω).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hs0
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (s : PowerSeries Ω) = 0 := by
    rw [← coe_supNormValuation_apply, h]; rfl
  exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero s.2 h2)

abbrev BoundedFractionField := FractionRing (boundedSeries Ω)

noncomputable def fractionValuation : Valuation (BoundedFractionField Ω) ℝ≥0 := (supNormValuation Ω).extendToLocalization (nonZeroDivisors_le_supp_primeCompl Ω) (BoundedFractionField Ω)

noncomputable def absBoundedFraction : AbsoluteValue (BoundedFractionField Ω) ℝ where
  toFun x := (fractionValuation Ω x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr ((fractionValuation Ω).map_add x y)).trans (by
    rw [NNReal.coe_max]; exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

abbrev NormedBoundedFractionField := WithAbs (absBoundedFraction Ω)

lemma norm_eq_fractionValuation (x : NormedBoundedFractionField Ω) : ‖x‖ = (fractionValuation Ω (WithAbs.ofAbs x) : ℝ) := rfl

instance instIsUltrametricDistNormedBoundedFractionField : IsUltrametricDist (NormedBoundedFractionField Ω) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_eq_fractionValuation, norm_eq_fractionValuation, norm_eq_fractionValuation, WithAbs.ofAbs_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionValuation Ω).map_add _ _

noncomputable def toNormedFractionField : boundedSeries Ω →+* NormedBoundedFractionField Ω :=
  (WithAbs.equiv (absBoundedFraction Ω)).symm.toRingHom.comp (algebraMap (boundedSeries Ω) (BoundedFractionField Ω))

lemma norm_toNormedFractionField (f : boundedSeries Ω) : ‖toNormedFractionField Ω f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω) := by
  rw [norm_eq_fractionValuation]
  show (fractionValuation Ω (algebraMap _ _ f) : ℝ) = _
  rw [fractionValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

lemma exists_eq_toNormedFractionField_div (x : NormedBoundedFractionField Ω) : ∃ a b : boundedSeries Ω, x = toNormedFractionField Ω a / toNormedFractionField Ω b := by
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := boundedSeries Ω) (WithAbs.ofAbs x)
  refine ⟨a, b, ?_⟩
  rw [← WithAbs.toAbs_ofAbs (absBoundedFraction Ω) x, ← hab]; rfl

noncomputable def boundedConst : Ω →+* boundedSeries Ω :=
  (PowerSeries.C : Ω →+* PowerSeries Ω).codRestrict (boundedSeries Ω) (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a)

lemma norm_toNormedFractionField_boundedConst (a : Ω) : ‖toNormedFractionField Ω (boundedConst Ω a)‖ = ‖a‖ := by
  rw [norm_toNormedFractionField]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

end

section

lemma mk_closure_le_mk_pow_alephZero {X : Type u} [MetricSpace X] (s : Set X) :
    Cardinal.mk (closure s) ≤ Cardinal.mk s ^ Cardinal.aleph0 := by
  have h : ∀ x : closure s, ∃ u : ℕ → s,
      Filter.Tendsto (fun n => (u n : X)) Filter.atTop (nhds (x : X)) :=
    fun x => by
      obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 x.2
      exact ⟨fun n => ⟨u n, hu n⟩, ht⟩
  choose u hu using h
  have hinj : Function.Injective u := fun x y hxy => by
    apply Subtype.ext
    have := hu y
    rw [← hxy] at this
    exact tendsto_nhds_unique (hu x) this
  calc Cardinal.mk (closure s) ≤ Cardinal.mk (ℕ → s) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk s ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end BoundedFractionField

section BoundedSeriesFieldAmalgamation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma supNorm_map {σ : Type} {A B : Type u} [NormedField A] [NormedField B] (φ : A →+* B)
    (h : ∀ x, ‖φ x‖ = ‖x‖) (f : MvPowerSeries σ A) : Desingularization.NonarchimedeanAnalysis.supNorm (map φ f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I; rw [coeff_map, h]

lemma hasBoundedCoeffs_map {σ : Type} {A B : Type u} [NormedField A] [NormedField B] (φ : A →+* B)
    (h : ∀ x, ‖φ x‖ = ‖x‖) {f : MvPowerSeries σ A} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, h]; exact hC I⟩

noncomputable def equivMap {P Q : Type u} [Field P] [Field Q] (f : P →+* Q) (N₀ : Subfield P) :
    N₀ ≃+* N₀.map f :=
  RingEquiv.ofBijective ((f.comp N₀.subtype).codRestrict (N₀.map f)
    (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)) ⟨fun x y hxy => by
      apply Subtype.ext
      have := congrArg Subtype.val hxy
      exact f.injective this, fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

lemma equivMap_apply {P Q : Type u} [Field P] [Field Q] (f : P →+* Q) (N₀ : Subfield P) (x : N₀) :
    ((equivMap f N₀ x : N₀.map f) : Q) = f x := rfl

theorem existsBoundedSeriesField_of_amalgamationProperty {k : Type u} [Field k] (hA : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hB : FiberSystems.ExistsBigIsometricExtension k) : ExistsBoundedSeriesField k := by
  intro P _ _ _ N₀ hbig _hcl
  let g₁ : N₀ →+* NormedBoundedFractionField N₀ := (toNormedFractionField N₀).comp (boundedConst N₀)
  let g₂ : N₀ →+* P := N₀.subtype
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hc⟩ :=
    hA N₀ (NormedBoundedFractionField N₀) P g₁ g₂ (fun x => ⟨norm_toNormedFractionField_boundedConst N₀ x, rfl⟩)
  letI : Algebra k S := (f₂.comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, _, _, _, i, hbQ, hiso, hcard⟩ := hB S (fun c hc0 => by
      show ‖f₂ (algebraMap k P c)‖ = 1
      rw [hf₂]; exact hbig.triv c hc0)
    ((max Cardinal.aleph0 (Cardinal.mk (NormedBoundedFractionField N₀))) ^ Cardinal.aleph0)
  let f₂' : P →ₐ[k] S := { f₂ with commutes' := fun c => rfl }
  have hEi : ∀ x, ‖(i.comp f₂') x‖ = ‖x‖ := fun x => by
    show ‖i (f₂ x)‖ = ‖x‖
    rw [hiso, hf₂]
  let E : DeckTransformations.BigIsometricExtension k P := { Q := Q, big := hbQ, i := i.comp f₂', iso := hEi }
  let j : NormedBoundedFractionField N₀ →+* Q := (i : S →+* Q).comp f₁
  have hj : ∀ x, ‖j x‖ = ‖x‖ := fun x => by
    show ‖i (f₁ x)‖ = ‖x‖
    rw [hiso, hf₁]
  let N : Subfield Q := j.fieldRange.topologicalClosure
  let eN := equivMap (E.i : P →+* E.Q) N₀
  have heN : ∀ x, ‖eN.symm x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← eN.apply_symm_apply x]
    exact (E.iso _).symm
  let e : N₀.map (E.i : P →+* E.Q) →+* N₀ := eN.symm.toRingHom
  have he : ∀ x, ‖e x‖ = ‖x‖ := heN
  let ζ : {f : PowerSeries (N₀.map (E.i : P →+* E.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → Q :=
    fun f => j (toNormedFractionField N₀ ⟨map e f.1, hasBoundedCoeffs_map e he f.2⟩)
  refine ⟨E, N, ⟨BoundedSeriesField.mk ζ ?_ ?_ ?_ ?_ ?_ ?_ (Subfield.isClosed_topologicalClosure _)⟩, ?_⟩
  · intro f
    exact Subfield.le_topologicalClosure _ ⟨_, rfl⟩
  · intro f g h hh
    show j (toNormedFractionField N₀ _) = j (toNormedFractionField N₀ _) + j (toNormedFractionField N₀ _)
    rw [← map_add, ← map_add]
    congr 2
    apply Subtype.ext
    simp only [Subring.coe_add]
    rw [hh, map_add]
  · intro f g h hh
    show j (toNormedFractionField N₀ _) = j (toNormedFractionField N₀ _) * j (toNormedFractionField N₀ _)
    rw [← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subring.coe_mul]
    rw [hh, map_mul]
  · intro f
    show ‖j (toNormedFractionField N₀ _)‖ = _
    rw [hj, norm_toNormedFractionField]
    exact supNorm_map e he f.1
  · intro c f hf
    have h1 : (⟨map e f.1, hasBoundedCoeffs_map e he f.2⟩ : boundedSeries N₀) = boundedConst N₀ (e c) := by
      apply Subtype.ext
      show map e f.1 = PowerSeries.C (e c)
      rw [hf]
      exact map_C e c
    show j (toNormedFractionField N₀ _) = _
    rw [h1]
    have h2 : f₁ (g₁ (e c)) = f₂ (g₂ (e c)) := RingHom.congr_fun hc (e c)
    show i (f₁ (g₁ (e c))) = _
    rw [h2]
    show i (f₂ ((e c : N₀) : P)) = (c : Q)
    have h3 : ((eN (e c) : N₀.map (E.i : P →+* E.Q)) : Q) = (E.i : P →+* E.Q) ((e c : N₀) : P) :=
      equivMap_apply _ _ _
    have h4 : eN (e c) = c := eN.apply_symm_apply c
    rw [h4] at h3
    rw [h3]; rfl
  · intro x hx ε hε
    have hx' : x ∈ closure (j.fieldRange : Set Q) := hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ε hε
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨a, b, rfl⟩ := exists_eq_toNormedFractionField_div N₀ z
    have hback : ∀ c : boundedSeries N₀, map e (map eN.toRingHom (c : PowerSeries N₀)) = c := fun c => by
      rw [map_map]
      have : e.comp eN.toRingHom = RingHom.id _ := by
        exact RingHom.ext fun x => eN.symm_apply_apply x
      rw [this, map_id]; rfl
    refine ⟨⟨map eN.toRingHom a.1, hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) a.2⟩,
      ⟨map eN.toRingHom b.1, hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) b.2⟩, ?_⟩
    have ea : (⟨map e (map eN.toRingHom a.1), hasBoundedCoeffs_map e he (hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) a.2)⟩ : boundedSeries N₀) = a := Subtype.ext (hback a)
    have eb : (⟨map e (map eN.toRingHom b.1), hasBoundedCoeffs_map e he (hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) b.2)⟩ : boundedSeries N₀) = b := Subtype.ext (hback b)
    show ‖x - j (toNormedFractionField N₀ _) / j (toNormedFractionField N₀ _)‖ < ε
    rw [ea, eb, ← map_div₀, ← dist_eq_norm]
    exact hxy
  · have hN : Cardinal.mk (N : Set Q) ≤ (max Cardinal.aleph0 (Cardinal.mk (NormedBoundedFractionField N₀))) ^ Cardinal.aleph0 := by
      have h1 : (N : Set Q) = closure (Set.range j) := by
        show closure (j.fieldRange : Set Q) = _
        rw [RingHom.coe_fieldRange]
      rw [h1]
      refine (mk_closure_le_mk_pow_alephZero _).trans (Cardinal.power_le_power_right ?_)
      exact Cardinal.mk_range_le.trans (le_max_right _ _)
    refine ⟨lt_of_le_of_lt hN hcard, lt_of_le_of_lt ?_ hcard⟩
    exact (le_max_left _ _).trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0)

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end BoundedSeriesFieldAmalgamation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {F S : Type u} [Field F] [NormedField S] [IsUltrametricDist S] {p : ℕ} [hp : Fact p.Prime]
  [CharP S p] {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ]

lemma hasOrderAtLeast_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ S) {n : ℕ}
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (f i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro J _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

instance instCharPMvPowerSeries : CharP (MvPowerSeries τ S) p :=
  charP_of_injective_ringHom (f := (C : S →+* MvPowerSeries τ S)) MvPowerSeries.C_injective p

theorem ringHom_ext_of_constantCoeff_eq (u : σ → F)
    (hspan : ∀ x : F, ∃ a : (σ → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (T1 T2 : F →+* MvPowerSeries τ S) (hc : ∀ x, constantCoeff (T1 x) = constantCoeff (T2 x))
    (hu : ∀ m, T1 (u m) = T2 (u m)) : T1 = T2 := by
  have key : ∀ N x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (T1 x - T2 x) := by
    intro N
    induction N with
    | zero =>
      intro x J hJ
      have hJ0 : J = 0 := by
        rw [pow_zero] at hJ
        exact (Finsupp.degree_eq_zero_iff J).1 (by omega)
      subst hJ0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hspan x
      rw [ha]
      have hm : ∀ I : σ → Fin p, T1 (∏ m, u m ^ (I m : ℕ)) = T2 (∏ m, u m ^ (I m : ℕ)) := fun I => by
        simp only [map_prod, map_pow, hu]
      have : T1 (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - T2 (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
          ∑ I, T2 (∏ m, u m ^ (I m : ℕ)) * (T1 (a I) - T2 (a I)) ^ p := by
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hm, map_pow, map_pow, sub_pow_char, mul_sub]
      rw [this]
      refine hasOrderAtLeast_sum _ _ fun I _ => ?_
      have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.pow (ih (a I)) p
      rw [← pow_succ] at h2
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left h2 _
  apply RingHom.ext
  intro x
  rw [← sub_eq_zero]
  ext J
  rw [map_zero]
  apply key (J.degree + 1) x J
  calc J.degree < J.degree + 1 := Nat.lt_succ_self _
    _ ≤ p ^ (J.degree + 1) := (Nat.lt_pow_self hp.out.one_lt).le
end

section
variable {p : ℕ} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem isOrthonormalPBasis_comp_equiv {E : Type u} [NormedField E] (e : τ ≃ σ) {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun t => u (e t)) := by
  let A : (τ → Fin p) ≃ (σ → Fin p) := Equiv.arrowCongr e (Equiv.refl _)
  have hA : ∀ I : τ → Fin p, ∀ s, A I s = I (e.symm s) := fun I s => rfl
  have hmon : ∀ I : τ → Fin p, (∏ t, u (e t) ^ (I t : ℕ)) = ∏ s, u s ^ (A I s : ℕ) := fun I => by
    refine Fintype.prod_equiv e _ _ fun t => ?_
    rw [hA, e.symm_apply_apply]
  have hsum : ∀ b : (σ → Fin p) → E, ∑ I : τ → Fin p, (∏ t, u (e t) ^ (I t : ℕ)) * b (A I) ^ p =
      ∑ J : σ → Fin p, (∏ s, u s ^ (J s : ℕ)) * b J ^ p := fun b => by
    refine Fintype.sum_equiv A _ _ fun I => ?_
    rw [hmon]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun t => (h.2 (fun _ => 0) (A J)).2 (e t)⟩⟩
  · obtain ⟨a, ha⟩ := h.1 x
    exact ⟨fun I => a (A I), by rw [hsum, ha]⟩
  · have e1 : a = fun I => (fun K => a (A.symm K)) (A I) := by
      funext I; simp
    rw [e1, hsum]
    simpa using (h.2 (fun K => a (A.symm K)) (A J)).1
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
