module

public import Desingularization.LogResolution.PurelyInseparableApproximation.IsometricFixingEquiv

@[expose] public section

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
  ext i : 1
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
    ext i : 1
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
