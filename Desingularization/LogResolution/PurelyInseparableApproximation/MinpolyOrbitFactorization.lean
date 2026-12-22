module

public import Desingularization.LogResolution.PurelyInseparableApproximation.IsometricFixingEquiv
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

section MinpolyOrbitProduct

section MinpolyMap

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc Pc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H))
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

include hK'P hKc hPc in
lemma closure_adjoinVariables_le : Kc ≤ Pc := by
  intro x hx
  rw [← SetLike.mem_coe, hKc] at hx
  rw [← SetLike.mem_coe, hPc]
  exact closure_mono (fun z hz => (sup_le_sup_right hK'P _ : DeckTransformations.adjoinVariables K' w ≤ DeckTransformations.adjoinVariables P w) hz) hx

lemma monic_of_mem_normalizedFactors {f q : Pc[X]} (h : q ∈ normalizedFactors f) : q.Monic := by
  classical
  exact (normalize_eq_self_iff_monic (ne_zero_of_mem_normalizedFactors h)).1
    (normalize_normalized_factor q h)

lemma mem_normalizedFactors_of_dvd {f q : Pc[X]} (hf : f ≠ 0) (hq : q.Monic) (hirr : Irreducible q)
    (hdvd : q ∣ f) : q ∈ normalizedFactors f := by
  obtain ⟨q', hq', hassoc⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  rw [eq_of_monic_of_associated hq (monic_of_mem_normalizedFactors hq') hassoc]
  exact hq'

lemma prod_coeff_mem (S : Subring H) {ι : Type*} (s : Finset ι) (f : ι → Pc[X])
    (h : ∀ q ∈ s, ∀ i, (((f q).coeff i : Pc) : H) ∈ S) (i : ℕ) :
    (((∏ q ∈ s, f q).coeff i : Pc) : H) ∈ S := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul]
    push_cast
    exact S.sum_mem fun x _ => S.mul_mem (h a (Finset.mem_insert_self _ _) _)
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) _)

lemma multiset_prod_coeff_mem (S : Subring H) (s : Multiset Pc[X])
    (h : ∀ q ∈ s, ∀ i, ((q.coeff i : Pc) : H) ∈ S) (i : ℕ) :
    ((s.prod.coeff i : Pc) : H) ∈ S := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.prod_zero, coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | cons a s ih =>
    rw [Multiset.prod_cons, coeff_mul]
    push_cast
    exact S.sum_mem fun x _ => S.mul_mem (h a (Multiset.mem_cons_self _ _) _)
      (ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)) _)

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)))

noncomputable def minpolyMap : Pc[X] := (minpoly Kc y).map (Subfield.inclusion hle)

include hy in
lemma minpolyMap_monic : (minpolyMap hle y).Monic := (minpoly.monic hy).map _

lemma aeval_minpolyMap : aeval y (minpolyMap hle y) = 0 := by
  unfold minpolyMap
  rw [aeval_def, eval₂_map]
  have : (algebraMap Pc H).comp (Subfield.inclusion hle) = algebraMap Kc H := RingHom.ext fun _ => rfl
  rw [this, ← aeval_def, minpoly.aeval]

include hle hy in
lemma isIntegral_closure_adjoinVariables : IsIntegral Pc y := ⟨minpolyMap hle y, minpolyMap_monic hle y hy, aeval_minpolyMap hle y⟩

lemma minpoly_dvd_minpolyMap : minpoly Pc y ∣ minpolyMap hle y := minpoly.dvd Pc y (aeval_minpolyMap hle y)

include hK'P hKc in
lemma minpolyMap_map_closureExtensionEquiv (g : P ≃+* P) (hg : IsIsometricFixing P K' g) :
    (minpolyMap hle y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom = minpolyMap hle y := by
  unfold minpolyMap
  rw [Polynomial.map_map]
  congr 1
  ext a
  exact congrArg Subtype.val
    (closureExtension_eq_self_of_mem hG Pc hPc g hg.1 K' hK'P hg.2 Kc hKc (Subfield.inclusion hle a) a.2)

include hfc in
lemma minpoly_coeff_eq_evalTsum (i : ℕ) :
    (minpoly Pc y).coeff i = ⟨_, evalTsum_map_subtype_mem hG Pc hPc (fc i) (hfc i).1⟩ :=
  Subtype.ext (hfc i).2.2

include hfc in
lemma coeff_map_closureExtensionEquiv_minpoly (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (i : ℕ) :
    ((minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom).coeff i =
      ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1)⟩ := by
  rw [coeff_map]
  apply Subtype.ext
  show ((closureExtension hG Pc hPc g ((minpoly Pc y).coeff i) : Pc) : H) =
    Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (MvPowerSeries.map (g : P →+* P) (fc i)))
  rw [minpoly_coeff_eq_evalTsum hG hPc y fc hfc i, closureExtension_evalTsum hG Pc hPc g hg.1 (fc i) (hfc i).1]

noncomputable def minpolyOrbit : Finset Pc[X] :=
  (normalizedFactors (minpolyMap hle y)).toFinset.filter
    (fun q => ∃ g, ∃ hg : IsIsometricFixing P K' g, q = (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom)

include hK'P hKc hy in
lemma minpoly_map_mem_minpolyOrbit (g : P ≃+* P) (hg : IsIsometricFixing P K' g) :
    (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom ∈ minpolyOrbit hG hPc hle y (K' := K') := by
  have hyP := isIntegral_closure_adjoinVariables hle y hy
  refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (mem_normalizedFactors_of_dvd
    (minpolyMap_monic hle y hy).ne_zero ((minpoly.monic hyP).map _) ?_ ?_), g, hg, rfl⟩
  · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (closureExtensionEquiv hG Pc hPc g hg))).2
      (minpoly.irreducible hyP)
  · have := Polynomial.map_dvd (closureExtensionEquiv hG Pc hPc g hg).toRingHom (minpoly_dvd_minpolyMap hle y)
    rwa [minpolyMap_map_closureExtensionEquiv hG hK'P hKc hPc hle y g hg] at this

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end MinpolyMap

section MinpolyOrbitProduct

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

lemma mem_minpolyOrbit_iff {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc) (y : H) {q : Pc[X]} :
    q ∈ minpolyOrbit hG hPc hle y (K' := K') ↔ q ∈ (normalizedFactors (minpolyMap hle y)).toFinset ∧
      ∃ g, ∃ hg : IsIsometricFixing P K' g, q = (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom := by
  unfold minpolyOrbit
  exact Finset.mem_filter

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)))
include hK'P hKc hy hfc

lemma minpoly_map_closureExtensionEquiv_trans (g τ : P ≃+* P) (hg : IsIsometricFixing P K' g) (hτ : IsIsometricFixing P K' τ) :
    ((minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom).map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom =
      (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc (g.trans τ) (isIsometricFixing_trans hg hτ)).toRingHom := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_map, coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc, coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc]
  apply Subtype.ext
  show ((closureExtension hG Pc hPc τ ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1)⟩ :
    Pc) : H) = _
  rw [closureExtension_evalTsum hG Pc hPc τ hτ.1 _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1)]
  show Desingularization.NonarchimedeanAnalysis.evalTsum w _ = Desingularization.NonarchimedeanAnalysis.evalTsum w _
  congr 2

lemma map_mem_minpolyOrbit (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ) (q : Pc[X])
    (hq : q ∈ minpolyOrbit hG hPc hle y (K' := K')) :
    q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom ∈ minpolyOrbit hG hPc hle y (K' := K') := by
  obtain ⟨g, hg, hq'⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 hq).2
  rw [hq', minpoly_map_closureExtensionEquiv_trans hG hK'P hKc hPc y hy fc hfc g τ hg hτ]
  exact minpoly_map_mem_minpolyOrbit hG hK'P hKc hPc hle y hy (g.trans τ) (isIsometricFixing_trans hg hτ)

noncomputable def minpolyOrbitProd : Pc[X] := ∏ q ∈ minpolyOrbit hG hPc hle y (K' := K'), q

lemma minpolyOrbitProd_map_closureExtensionEquiv (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ) :
    (minpolyOrbitProd hG hPc hle y (K' := K')).map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom = minpolyOrbitProd hG hPc hle y (K' := K') := by
  unfold minpolyOrbitProd
  rw [Polynomial.map_prod]
  set O := minpolyOrbit hG hPc hle y (K' := K')
  have hinj : ∀ a ∈ O, ∀ b ∈ O, a.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom =
      b.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom → a = b :=
    fun a _ b _ h => Polynomial.map_injective _ (closureExtensionEquiv hG Pc hPc τ hτ).injective h
  have himg : O.image (fun q => q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom) = O := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      exact map_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc τ hτ q0 hq0
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]
  calc ∏ q ∈ O, q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom
      = ∏ q ∈ O.image (fun q => q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom), q :=
        (Finset.prod_image (f := fun q => q) hinj).symm
    _ = ∏ q ∈ O, q := by rw [himg]

lemma closureExtensionEquiv_coeff_minpolyOrbitProd (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ) (i : ℕ) :
    closureExtensionEquiv hG Pc hPc τ hτ ((minpolyOrbitProd hG hPc hle y (K' := K')).coeff i) = (minpolyOrbitProd hG hPc hle y (K' := K')).coeff i := by
  have := congrArg (fun q : Pc[X] => q.coeff i) (minpolyOrbitProd_map_closureExtensionEquiv hG hK'P hKc hPc hle y hy fc hfc τ hτ)
  simpa [coeff_map] using this

lemma coeff_mem_integralTateSubring_of_mem_minpolyOrbit (q : Pc[X]) (hq : q ∈ minpolyOrbit hG hPc hle y (K' := K')) (i : ℕ) :
    ((q.coeff i : Pc) : H) ∈ integralTateSubring P w hG.1 := by
  obtain ⟨g, hg, hq'⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 hq).2
  subst hq'
  rw [coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc]
  refine memTateAlgebra_evalTsum_of_norm_coeff_le _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1) fun I => ?_
  rw [MvPowerSeries.coeff_map]
  exact (hg.1 _).le.trans ((hfc i).2.1 I)

lemma minpolyOrbitProd_coeff_mem_integralTateSubring (i : ℕ) :
    (((minpolyOrbitProd hG hPc hle y (K' := K')).coeff i : Pc) : H) ∈ integralTateSubring P w hG.1 :=
  prod_coeff_mem _ _ _ (fun q hq j => coeff_mem_integralTateSubring_of_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc q hq j) i

lemma minpoly_mem_minpolyOrbit : minpoly Pc y ∈ minpolyOrbit hG hPc hle y (K' := K') := by
  have h := minpoly_map_mem_minpolyOrbit hG hK'P hKc hPc hle y hy (RingEquiv.refl P) (isIsometricFixing_refl P K')
  have e : (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc (RingEquiv.refl P) (isIsometricFixing_refl P K')).toRingHom =
      minpoly Pc y := by
    refine Polynomial.ext fun i => ?_
    rw [coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc]
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (MvPowerSeries.map
      ((RingEquiv.refl P : P ≃+* P) : P →+* P) (fc i))) = (((minpoly Pc y).coeff i : Pc) : H)
    rw [(hfc i).2.2]
    congr 2
  rwa [e] at h

lemma minpolyOrbitProd_dvd_minpolyMap : minpolyOrbitProd hG hPc hle y (K' := K') ∣ minpolyMap hle y := by
  unfold minpolyOrbitProd minpolyOrbit
  refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
  refine dvd_trans ?_ (prod_normalizedFactors (minpolyMap_monic hle y hy).ne_zero).dvd
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
  exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)

lemma minpoly_dvd_minpolyOrbitProd : minpoly Pc y ∣ minpolyOrbitProd hG hPc hle y (K' := K') :=
  Finset.dvd_prod_of_mem _ (minpoly_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc)

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end MinpolyOrbitProduct

end MinpolyOrbitProduct

section PurelyInseparableApproximation

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

lemma charP_subfield {H : Type u} [Field H] (S : Subfield H) (p : ℕ) [CharP H p] : CharP S p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff H p n]
    constructor
    · intro h
      have := congrArg Subtype.val h
      simpa using this
    · intro h
      exact Subtype.ext (by simpa using h)⟩

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [Fact p.Prime] [CharP H p] {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H}
  (hU : FiberSystems.IsometryExtends.{u}) (hmaxi : FiberSystems.IsMaximalValuedField P) (hK'P : K' ≤ P) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K')
  (hcard1 : #K' < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hcard2 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hG : DeckTransformations.IsGaussVariables P w)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

include hG in
lemma coeff_apply_eq_of_closureExtensionEquiv_eq (z : Pc) (cz : MvPowerSeries (Fin m) P) (hcz : Desingularization.NonarchimedeanAnalysis.IsRestricted cz)
    (hz : Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype cz) = z) (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ)
    (hfix : closureExtensionEquiv hG Pc hPc τ hτ z = z) (I : Fin m →₀ ℕ) :
    τ (MvPowerSeries.coeff I cz) = MvPowerSeries.coeff I cz := by
  have e : z = ⟨_, evalTsum_map_subtype_mem hG Pc hPc cz hcz⟩ := Subtype.ext hz.symm
  rw [e, closureExtensionEquiv_evalTsum hG Pc hPc τ hτ cz hcz] at hfix
  have h1 := congrArg Subtype.val hfix
  have h2 := eq_of_evalTsum_eq P w hG (isRestricted_map_subtype _ (isRestricted_map_of_isometric τ hτ.1 cz hcz))
    (isRestricted_map_subtype cz hcz) (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _) h1
  have h3 := congrArg (MvPowerSeries.coeff I) h2
  simp only [MvPowerSeries.coeff_map] at h3
  exact Subtype.ext h3

include hU hmaxi hK'P hsph hcard1 hcard2 hG hKc in
lemma exists_mem_purelyInseparableClosure_dist_lt_of_forall_eq (z : Pc) (hzT : (z : H) ∈ integralTateSubring P w hG.1)
    (hfix : ∀ τ (hτ : IsIsometricFixing P K' τ), closureExtensionEquiv hG Pc hPc τ hτ z = z) :
    ∀ ε > (0 : ℝ), ∃ a ∈ purelyInseparableClosure p Kc, ‖(z : H) - a‖ < ε := by
  classical
  intro ε hε
  obtain ⟨cz, hcz, hcz1, hz⟩ := exists_isRestricted_of_memTateAlgebra hzT
  let _ : Algebra K' P := (Subfield.inclusion hK'P).toAlgebra
  have : CompleteSpace K' := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hsph
  have : CharP P p := charP_subfield P p
  have hfixI : ∀ I, ∀ g : P ≃+* P, FiberSystems.IsIsometric g →
      (∀ c : K', g (algebraMap K' P c) = algebraMap K' P c) →
      g (MvPowerSeries.coeff I cz) = MvPowerSeries.coeff I cz := by
    intro I g hg hgK
    have hΓ : IsIsometricFixing P K' g := ⟨fun c => hg c, fun c hc => by
      have := hgK ⟨c, hc⟩
      exact congrArg Subtype.val this⟩
    exact coeff_apply_eq_of_closureExtensionEquiv_eq hG hPc z cz hcz hz g hΓ (hfix g hΓ) I
  have happ : ∀ I, ∃ t ∈ purelyInseparableClosure p (algebraMap K' P).fieldRange,
      ‖MvPowerSeries.coeff I cz - t‖ ≤ ε / 2 := fun I =>
    exists_near_mem_purelyInseparableClosure_of_isIsometric_invariant hU hmaxi hcard1 hcard2 (fun c => rfl) _ (hfixI I) (ε / 2) (by positivity)
  choose t ht hte using happ
  have hε2 : 0 < ε / 2 := by positivity
  set S := (hcz (ε / 2) hε2).toFinset
  refine ⟨∑ I ∈ S, ((t I : P) : H) * monomialValue w I, ?_, ?_⟩
  · have hwKc : ∀ j, w j ∈ Kc := fun j => by
      rw [← SetLike.mem_coe, hKc]
      exact subset_closure (le_sup_right (a := K') (Subfield.subset_closure ⟨j, rfl⟩))
    have hK'Kc : K' ≤ Kc := fun c hc => by
      rw [← SetLike.mem_coe, hKc]
      exact subset_closure (le_sup_left (b := Subfield.closure _) hc)
    refine (purelyInseparableClosure p Kc).sum_mem fun I _ => (purelyInseparableClosure p Kc).mul_mem ?_ ?_
    · obtain ⟨e, k, hk⟩ := ht I
      refine ⟨e, ?_⟩
      have : ((t I : P) : H) ^ p ^ e = (k : H) := by
        rw [← SubmonoidClass.coe_pow]
        exact congrArg Subtype.val hk.symm
      rw [this]
      exact hK'Kc k.2
    · apply le_purelyInseparableClosure
      unfold monomialValue Finsupp.prod
      exact Kc.prod_mem fun j _ => Kc.pow_mem (hwKc j) _
  · have hw := hG.1
    have hs := summable_coeff_mul_monomialValue hw (isRestricted_map_subtype cz hcz)
    have htail : ‖(z : H) - ∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * monomialValue w I‖ ≤ ε / 2 := by
      rw [← hz, evalTsum_eq_tsum]
      have := norm_tsum_sub_sum_le hs S hε2.le (fun I hI => by
        rw [Set.Finite.mem_toFinset] at hI
        simp only [Set.mem_ofPred_eq, not_le] at hI
        rw [MvPowerSeries.coeff_map, norm_mul]
        calc ‖((MvPowerSeries.coeff I cz : P) : H)‖ * ‖monomialValue w I‖
            ≤ ‖((MvPowerSeries.coeff I cz : P) : H)‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_monomialValue_le_one hw I) (norm_nonneg _)
          _ ≤ ε / 2 := by rw [mul_one]; exact hI.le)
      simpa [MvPowerSeries.coeff_map] using this
    have hdiff : ‖∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * monomialValue w I -
        ∑ I ∈ S, ((t I : P) : H) * monomialValue w I‖ ≤ ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      apply norm_sum_le_of_forall_le _ _ hε2.le
      intro I _
      rw [← sub_mul, norm_mul]
      calc ‖((MvPowerSeries.coeff I cz : P) : H) - ((t I : P) : H)‖ * ‖monomialValue w I‖
          ≤ (ε / 2) * 1 := mul_le_mul (hte I) (norm_monomialValue_le_one hw I) (norm_nonneg _) hε2.le
        _ = ε / 2 := mul_one _
    have e : (z : H) - ∑ I ∈ S, ((t I : P) : H) * monomialValue w I =
        ((z : H) - ∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * monomialValue w I) +
        (∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * monomialValue w I -
          ∑ I ∈ S, ((t I : P) : H) * monomialValue w I) := by ring
    rw [e]
    calc _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ε / 2 := max_le htail hdiff
      _ < ε := by linarith

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end PurelyInseparableApproximation

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction UniqueFactorizationMonoid
open scoped Cardinal Classical

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

lemma aeval_map_inclusion {H : Type u} [Field H] {Kc Pc : Subfield H} (hle : Kc ≤ Pc) (y : H)
    (q : Kc[X]) : aeval y (q.map (Subfield.inclusion hle)) = aeval y q := by
  rw [aeval_def, eval₂_map]
  have : (algebraMap Pc H).comp (Subfield.inclusion hle) = algebraMap Kc H :=
    RingHom.ext fun _ => rfl
  rw [this, ← aeval_def]

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [Fact p.Prime] [CharP H p] {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H}
  (hU : FiberSystems.IsometryExtends.{u}) (hmaxi : FiberSystems.IsMaximalValuedField P) (hK'P : K' ≤ P) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K')
  (hcard1 : #K' < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hcard2 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hG : DeckTransformations.IsGaussVariables P w)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)))

lemma minpolyOrbitProd_monic : (minpolyOrbitProd hG hPc hle y (K' := K')).Monic :=
  monic_prod_of_monic _ _ fun q hq =>
    monic_of_mem_normalizedFactors (Multiset.mem_toFinset.1 ((mem_minpolyOrbit_iff hG hPc hle y).1 hq).1)

include hU hmaxi hK'P hsph hcard1 hcard2 hKc hy hfc in
lemma exists_minpolyOrbitProd_coeff_pow_mem (i : ℕ) :
    ∃ e : ℕ, (((minpolyOrbitProd hG hPc hle y (K' := K')).coeff i : Pc) : H) ^ p ^ e ∈ Kc := by
  set z := (minpolyOrbitProd hG hPc hle y (K' := K')).coeff i
  have happ := exists_mem_purelyInseparableClosure_dist_lt_of_forall_eq (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc z
    (minpolyOrbitProd_coeff_mem_integralTateSubring hG hK'P hKc hPc hle y hy fc hfc i)
    (fun τ hτ => closureExtensionEquiv_coeff_minpolyOrbitProd hG hK'P hKc hPc hle y hy fc hfc τ hτ i)
  let _ : Algebra Kc Pc := (Subfield.inclusion hle).toAlgebra
  have hint : IsIntegral Kc z :=
    isIntegral_coeff_of_dvd (minpoly Kc y) _ (minpoly.monic hy) (minpolyOrbitProd_monic hG hPc hle y)
      (minpolyOrbitProd_dvd_minpolyMap hG hK'P hKc hPc hle y hy fc hfc) i
  let f : Pc →ₐ[Kc] H := { Pc.subtype with commutes' := fun _ => rfl }
  have hintH : IsIntegral Kc (z : H) := hint.map f
  have hcl : IsClosed (Kc : Set H) := by rw [hKc]; exact isClosed_closure
  have : CompleteSpace Kc := hcl.completeSpace_coe
  have : CharP Kc p := charP_subfield Kc p
  obtain ⟨e, he⟩ := exists_pow_mem_range_of_isIntegral_of_approx (K := Kc) (H := H) (p := p) (fun c => rfl) (z : H) hintH
    (fun ε hε => by
      obtain ⟨a, ⟨e, hae⟩, ha⟩ := happ ε hε
      exact ⟨a, ⟨e, ⟨_, hae⟩, rfl⟩, ha⟩)
  obtain ⟨k, hk⟩ := he
  exact ⟨e, by rw [← hk]; exact k.2⟩

include hU hmaxi hK'P hsph hcard1 hcard2 hKc hy hfc in
lemma exists_forall_minpolyOrbitProd_coeff_pow_mem : ∃ E : ℕ, ∀ i, (((minpolyOrbitProd hG hPc hle y (K' := K')).coeff i : Pc) : H) ^ p ^ E ∈ Kc := by
  choose e he using exists_minpolyOrbitProd_coeff_pow_mem (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc
  set d := (minpolyOrbitProd hG hPc hle y (K' := K')).natDegree
  refine ⟨∑ i ∈ Finset.range (d + 1), e i, fun i => ?_⟩
  by_cases hi : i ≤ d
  · have hle' : e i ≤ ∑ j ∈ Finset.range (d + 1), e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← Nat.add_sub_cancel' hle', pow_add, pow_mul]
    exact Kc.pow_mem (he i) _
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), Kc.zero_mem]

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [hpf : Fact p.Prime] [hch : CharP H p] {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H}
  (hU : FiberSystems.IsometryExtends.{u}) (hmaxi : FiberSystems.IsMaximalValuedField P) (hK'P : K' ≤ P) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K')
  (hcard1 : #K' < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hcard2 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hG : DeckTransformations.IsGaussVariables P w)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)))
include hU hmaxi hK'P hsph hcard1 hcard2 hKc hy hfc hpf hch hPc

lemma exists_minpolyMap_dvd_minpolyOrbitProd_pow : ∃ E : ℕ, minpolyMap hle y ∣ (minpolyOrbitProd hG hPc hle y (K' := K')) ^ p ^ E := by
  obtain ⟨E, hE⟩ := exists_forall_minpolyOrbitProd_coeff_pow_mem (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc
  have : CharP Pc p := charP_subfield Pc p
  set ι := Subfield.inclusion hle
  set M := minpolyOrbitProd hG hPc hle y (K' := K')
  have hlift : M.map (iterateFrobenius Pc p E) ∈ Polynomial.lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hE n⟩, Subtype.ext rfl⟩
  obtain ⟨N, hN⟩ := (mem_lifts _).1 hlift
  have key : (expand Kc (p ^ E) N).map ι = M ^ p ^ E := by
    rw [map_expand, hN, ← map_iterateFrobenius_expand p M E, map_expand]
  have haev : aeval y (expand Kc (p ^ E) N) = 0 := by
    rw [← aeval_map_inclusion hle y, key, map_pow,
      aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_minpolyOrbitProd hG hK'P hKc hPc hle y hy fc hfc)
        (minpoly.aeval Pc y),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  refine ⟨E, ?_⟩
  rw [← key]
  exact Polynomial.map_dvd ι (minpoly.dvd Kc y haev)

lemma mem_minpolyOrbit_of_mem_normalizedFactors (q : Pc[X]) (hq : q ∈ normalizedFactors (minpolyMap hle y)) :
    q ∈ minpolyOrbit hG hPc hle y (K' := K') := by
  obtain ⟨E, hE⟩ := exists_minpolyMap_dvd_minpolyOrbitProd_pow (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc
  have hqp := prime_of_normalized_factor q hq
  have h1 : q ∣ minpolyOrbitProd hG hPc hle y (K' := K') :=
    hqp.dvd_of_dvd_pow ((dvd_of_mem_normalizedFactors hq).trans hE)
  unfold minpolyOrbitProd at h1
  obtain ⟨o, ho, hqo⟩ := (hqp.dvd_finsetProd_iff _).1 h1
  have ho' := Multiset.mem_toFinset.1 ((mem_minpolyOrbit_iff hG hPc hle y).1 ho).1
  have hassoc := hqp.irreducible.associated_of_dvd (irreducible_of_normalized_factor o ho') hqo
  rw [eq_of_monic_of_associated (monic_of_mem_normalizedFactors hq) (monic_of_mem_normalizedFactors ho') hassoc]
  exact ho

omit hU hmaxi hK'P hsph hcard1 hcard2 hKc hfc hpf hch hPc in
lemma minpolyMap_eq_prod_normalizedFactors : minpolyMap hle y = (normalizedFactors (minpolyMap hle y)).prod := by
  have hm : ((normalizedFactors (minpolyMap hle y)).prod).Monic := by
    have := monic_multiset_prod_of_monic (normalizedFactors (minpolyMap hle y)) (fun q => q)
      (fun q hq => monic_of_mem_normalizedFactors hq)
    simpa using this
  exact (eq_of_monic_of_associated hm (minpolyMap_monic hle y hy)
    (prod_normalizedFactors (minpolyMap_monic hle y hy).ne_zero)).symm

lemma minpolyMap_coeff_mem_integralTateSubring (i : ℕ) : (((minpolyMap hle y).coeff i : Pc) : H) ∈ integralTateSubring P w hG.1 := by
  rw [minpolyMap_eq_prod_normalizedFactors hle y hy]
  exact multiset_prod_coeff_mem _ _ (fun q hq j => coeff_mem_integralTateSubring_of_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc q
    (mem_minpolyOrbit_of_mem_normalizedFactors (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc q hq) j) i

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
