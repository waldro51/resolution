module

public import Desingularization.LogResolution.OrthonormalFrames.BoundedSeriesHom
public import Desingularization.LogResolution.OrthonormalFrames.BaseChangeSpanImage
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section TateAlgebraHom

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E H : Type u} [NormedField E] [NormedField H] {m : ℕ}

lemma exists_map_eq_of_coeff_mem_range (j : E →+* H) (c : MvPowerSeries (Fin m) H) (hc : ∀ I, coeff I c ∈ Set.range j) :
    ∃ c₀ : MvPowerSeries (Fin m) E, map j c₀ = c := by
  choose f hf using hc
  let c₀ : MvPowerSeries (Fin m) E := fun I => f I
  refine ⟨c₀, ?_⟩
  ext I
  rw [coeff_map]
  exact hf I

end

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))

noncomputable def tateAlgebraHom : TateAlgebra m Q →+* H :=
  ζ.comp
    { toFun := fun f => ⟨(f : MvPowerSeries (Fin m) Q), (hO _).2 (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs f.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

lemma tateAlgebraHom_apply (f : TateAlgebra m Q) : tateAlgebraHom hO ζ f = boundedSeriesHom hO ζ (f : MvPowerSeries (Fin m) Q)
    (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs f.2) := rfl

include hζ in
lemma norm_tateAlgebraHom (f : TateAlgebra m Q) : ‖tateAlgebraHom hO ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q) := hζ _

include hζ in
lemma eq_of_tateAlgebraHom_eq {f g : TateAlgebra m Q} (h : tateAlgebraHom hO ζ f = tateAlgebraHom hO ζ g) : f = g :=
  Subtype.ext (eq_of_boundedSeriesHom_eq hO ζ hζ (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs f.2) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs g.2) h)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))

include hζ hτ in
lemma tateAlgebraHom_compHom (c : TateAlgebra m Q) : tateAlgebraHom hO ζ (compHom τ hτ hτR c) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) (c : MvPowerSeries (Fin m) Q)) :=
  boundedSeriesHom_comp hO ζ hζ hτ hτR c.2

include hζ hτ in
lemma isGaussVariables_basisSeriesImage (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G)) :
    IsGaussVariables (carrierEmbedding hO ζ).fieldRange (basisSeriesImage hO ζ hτR) := by
  refine ⟨norm_basisSeriesImage_le_one hO ζ hζ hτ hτR, fun G hG I => ?_⟩
  have hmem : G ∈ Set.range (MvPolynomial.map (σ := Fin m) (carrierEmbedding hO ζ)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hG J)
    exact ⟨a, ha⟩
  obtain ⟨G₀, rfl⟩ := hmem
  rw [MvPolynomial.coeff_map, norm_carrierEmbedding hO ζ hζ, MvPolynomial.eval_map, ← boundedSeriesHom_aeval, norm_boundedSeriesHom hO ζ hζ]
  exact hgE G₀ I

end

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField H] [IsUltrametricDist H]
  (ι : Q →+* H) (hι : ∀ x, ‖ι x‖ = ‖x‖)
include hι

lemma isMaximalValuedField_fieldRange (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) : FiberSystems.IsMaximalValuedField ι.fieldRange where
  ac := IsAlgClosed.of_ringEquiv Q _ ι.rangeRestrictFieldEquiv
  sph := CoefficientMaps.sphericallyComplete_fieldRange ι hι hsph
  onto r hr := by
    obtain ⟨a, ha⟩ := honto r hr
    exact ⟨ι.rangeRestrictField a, by rw [← ha, ← hι a]; rfl⟩

lemma completeSpace_fieldRange_of_sphericallyComplete (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) : CompleteSpace ι.fieldRange :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete (CoefficientMaps.sphericallyComplete_fieldRange ι hι hsph)

lemma isClosed_fieldRange_of_sphericallyComplete (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) : IsClosed (ι.fieldRange : Set H) := by
  have := completeSpace_fieldRange_of_sphericallyComplete ι hι hsph
  exact (completeSpace_coe_iff_isComplete.1 this).isClosed

lemma norm_rangeRestrictField (x : Q) : ‖ι.rangeRestrictField x‖ = ‖x‖ := hι x

end

section
variable {H : Type u} [Field H]

lemma isAlgebraic_of_mem_span (Kc : Subfield H) (S : Subring H) {s : ℕ} (e : Fin s → H)
    (hS : ∀ x ∈ S, x ∈ Submodule.span Kc (Set.range e)) {y : H} (hy : y ∈ S) : IsAlgebraic Kc y := by
  set W := Submodule.span Kc (Set.range e)
  have : Module.Finite Kc W := Module.Finite.span_of_finite Kc (Set.finite_range e)
  have hW : IsNoetherian Kc W := isNoetherian_of_isNoetherianRing_of_finite Kc W
  set Sa := Algebra.adjoin Kc (S : Set H)
  have hSa : Subalgebra.toSubmodule Sa = Submodule.span Kc (S : Set H) := by
    apply Algebra.adjoin_eq_span_of_subset
    intro x hx
    exact Submodule.subset_span ((Submonoid.closure_le (S := S.toSubmonoid)).2 le_rfl hx)
  have hle : Subalgebra.toSubmodule Sa ≤ W := by
    rw [hSa, Submodule.span_le]
    exact fun x hx => hS x hx
  have hN : IsNoetherian Kc (Subalgebra.toSubmodule Sa) := isNoetherian_of_le hle
  exact (isIntegral_of_submodule_noetherian Sa hN y (Algebra.subset_adjoin hy)).isAlgebraic

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end TateAlgebraHom

section RestrictedTaylorEvaluation

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))
  {K' : Subfield P} {A : Subring P} (hKA : ∀ x ∈ K', x ∈ A)
  (ψ : A →+* TateAlgebra m Q) (hψ : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm ((ψ x : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = ‖(x : P)‖)
  (hψK : ∀ x (hx : x ∈ K'), ψ ⟨x, hKA x hx⟩ = algebraMap Q (TateAlgebra m Q) (i x))
  {w : Fin m → P} (hwA : ∀ l, w l ∈ A)

noncomputable def evalMapRestrictTaylorHom : A →+* H := (tateAlgebraHom hO ζ).comp ψ

noncomputable def coeffFieldImage : Subfield H := ((carrierEmbedding hO ζ).comp (i.comp K'.subtype)).fieldRange

noncomputable def basisSeries (l : Fin m) : MvPowerSeries (Fin m) Q := (ψ ⟨w l, hwA l⟩ : TateAlgebra m Q)

lemma isRestricted_basisSeries (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (basisSeries ψ hwA l) := (ψ ⟨w l, hwA l⟩).2

include hψ in
lemma coeffNormLeOne_basisSeries (hw : ∀ l, ‖w l‖ ≤ 1) (l : Fin m) : CoeffNormLeOne (basisSeries ψ hwA l) := fun I =>
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (isRestricted_basisSeries ψ hwA l)) I).trans ((hψ _).trans_le (hw l))

include hζ hψ in
lemma norm_evalMapRestrictTaylorHom (x : A) : ‖evalMapRestrictTaylorHom hO ζ ψ x‖ = ‖(x : P)‖ := by
  rw [evalMapRestrictTaylorHom, RingHom.comp_apply, norm_tateAlgebraHom hO ζ hζ, hψ]

include hψK in
lemma evalMapRestrictTaylorHom_of_mem_coeffField (x : P) (hx : x ∈ K') : evalMapRestrictTaylorHom hO ζ ψ ⟨x, hKA x hx⟩ = carrierEmbedding hO ζ (i x) := by
  rw [evalMapRestrictTaylorHom, RingHom.comp_apply, hψK x hx, tateAlgebraHom_apply]
  exact boundedSeriesHom_congr hO ζ _ (coe_algebraMap (i x))

include hψK hζ hψ in
lemma evalMapRestrictTaylorHom_evalTsum (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) {c : MvPowerSeries (Fin m) P}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K') :
    evalMapRestrictTaylorHom hO ζ ψ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, evalTsum_mem_of_isClosed hAc hw hwA hc (fun I => hKA _ (hcK I))⟩ =
      Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) c) := by
  rw [map_evalTsum_of_mem_subring hAc (evalMapRestrictTaylorHom hO ζ ψ) (fun x => (norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ x).le) hw hwA hc]
  congr 1
  ext I
  rw [coeff_mapSubringCoeffs, coeff_map, RingHom.comp_apply, ← evalMapRestrictTaylorHom_of_mem_coeffField i hO ζ hKA ψ hψK _ (hcK I)]

noncomputable def coeffFieldAdjoinClosure : Subfield H := (adjoinVariables (coeffFieldImage i hO ζ (K' := K')) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA))).topologicalClosure

include hζ hi in
lemma memTateAlgebra_coeffFieldImage_evalTsum {c : MvPowerSeries (Fin m) P} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hcK : ∀ I, coeff I c ∈ K') {ρ : ℝ} (hρ : ∀ I, ‖coeff I c‖ ≤ ρ) :
    MemTateAlgebra (coeffFieldImage i hO ζ (K' := K')) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) ρ
      (Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) c)) := by
  have hj : ∀ x, ‖((carrierEmbedding hO ζ).comp i) x‖ = ‖x‖ := fun x => by
    rw [RingHom.comp_apply, norm_carrierEmbedding hO ζ hζ, hi]
  refine ⟨_, isRestricted_map _ hj hc, fun I => ⟨?_, ?_⟩, rfl⟩
  · rw [coeff_map]
    exact ⟨⟨coeff I c, hcK I⟩, rfl⟩
  · rw [coeff_map, hj]; exact hρ I

include hψK hζ hψ hi in
lemma isAlgebraic_evalMapRestrictTaylorHom (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) {s : ℕ} (b : Fin s → P)
    (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (y : A) : IsAlgebraic (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y) := by
  have hw' := norm_basisSeriesImage_le_one hO ζ hζ (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA)
  refine isAlgebraic_of_mem_span _ (evalMapRestrictTaylorHom hO ζ ψ).range (fun j => evalMapRestrictTaylorHom hO ζ ψ ⟨b j, hbA j⟩) ?_ ⟨y, rfl⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hca⟩ := hspan a a.2
  choose cs hcsR hcsK hcse using hc
  have hcA : ∀ j, c j ∈ A := fun j => by
    rw [← hcse j]; exact evalTsum_mem_of_isClosed hAc hw hwA (hcsR j) (fun I => hKA _ (hcsK j I).1)
  have ha : a = ∑ j, (⟨c j, hcA j⟩ : A) * ⟨b j, hbA j⟩ := by
    apply Subtype.ext; rw [hca]; simp
  rw [ha, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hmem : evalMapRestrictTaylorHom hO ζ ψ ⟨c j, hcA j⟩ ∈ coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K') := by
    have e : (⟨c j, hcA j⟩ : A) = ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (cs j), evalTsum_mem_of_isClosed hAc hw hwA (hcsR j)
        (fun I => hKA _ (hcsK j I).1)⟩ := Subtype.ext (hcse j).symm
    rw [e, evalMapRestrictTaylorHom_evalTsum i hO ζ hζ hKA ψ hψ hψK hwA hAc hw (hcsR j) (fun I => (hcsK j I).1)]
    apply TateFractionField.tateAlgebra_subset_closure_adjoinVariables rfl
    exact TateFractionField.mem_tateAlgebra_of_memTateAlgebra hw' (memTateAlgebra_coeffFieldImage_evalTsum i hi hO ζ hζ ψ hwA (hcsR j)
      (fun I => (hcsK j I).1) (fun I => (hcsK j I).2))
  have : evalMapRestrictTaylorHom hO ζ ψ (⟨c j, hcA j⟩ * ⟨b j, hbA j⟩) =
      (⟨_, hmem⟩ : coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) • evalMapRestrictTaylorHom hO ζ ψ ⟨b j, hbA j⟩ := by
    rw [map_mul]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

noncomputable def carrierImage : Subfield H := (carrierEmbedding hO ζ).fieldRange

noncomputable def carrierAdjoinClosure : Subfield H := (adjoinVariables (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA))).topologicalClosure

include hζ hψ in
lemma memTateAlgebra_minpoly_coeff_carrierAdjoinClosure (hMT : MinpolyCoeffMemTate.{u}) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hw : ∀ l, ‖w l‖ ≤ 1)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G))
    {s : ℕ} (b : Fin s → TateAlgebra m Q) (hb : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : TateAlgebra m Q, ∃ c : Fin s → TateAlgebra m Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b j)
    (x : H) (hx : x ∈ (tateAlgebraHom hO ζ).range) (hx1 : ‖x‖ ≤ 1) (j : ℕ) :
    MemTateAlgebra (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) 1
      ((minpoly (carrierAdjoinClosure hO ζ ψ hwA) x).coeff j : carrierAdjoinClosure hO ζ ψ hwA) := by
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hι := norm_carrierEmbedding hO ζ hζ
  have hmemP : ∀ a, carrierEmbedding hO ζ a ∈ carrierImage hO ζ := fun a => ⟨a, rfl⟩
  have hA : ∀ y ρ, MemTateAlgebra (carrierImage hO ζ) (basisSeriesImage hO ζ hτR) ρ y → y ∈ (tateAlgebraHom hO ζ).range := by
    rintro _ ρ ⟨c, hcR, hcP, rfl⟩
    obtain ⟨c₀, rfl⟩ := exists_map_eq_of_coeff_mem_range (carrierEmbedding hO ζ) c (fun I => (hcP I).1)
    have hc₀ : Desingularization.NonarchimedeanAnalysis.IsRestricted c₀ := fun ε hε => by simpa only [coeff_map, hι] using hcR ε hε
    exact ⟨compHom (basisSeries ψ hwA) hτ hτR ⟨c₀, hc₀⟩, tateAlgebraHom_compHom hO ζ hζ hτ hτR _⟩
  refine hMT H (carrierImage hO ζ) (carrierAdjoinClosure hO ζ ψ hwA) (tateAlgebraHom hO ζ).range m s (basisSeriesImage hO ζ hτR) (fun j => tateAlgebraHom hO ζ (b j))
    (isClosed_fieldRange_of_sphericallyComplete _ hι hsph) (fun r hr => ?_) (isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE) rfl
    (fun j => ⟨⟨b j, rfl⟩, by rw [norm_tateAlgebraHom hO ζ hζ]; exact hb j⟩) hA ?_ x hx hx1 j
  · obtain ⟨a, ha⟩ := honto r hr; exact ⟨_, hmemP a, by rw [hι, ha]⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨c, hc, hfc⟩ := hspanE f
    refine ⟨fun j => tateAlgebraHom hO ζ (compHom (basisSeries ψ hwA) hτ hτR (c j)), fun j => ?_, ?_⟩
    · beta_reduce
      rw [tateAlgebraHom_compHom hO ζ hζ hτ hτR]
      refine ⟨_, isRestricted_map _ hι (c j).2, fun I => ⟨?_, ?_⟩, rfl⟩
      · rw [coeff_map]; exact hmemP _
      · rw [coeff_map, hι, norm_tateAlgebraHom hO ζ hζ]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (c j).2) I).trans (hc j)
    · conv_lhs => rw [hfc]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end RestrictedTaylorEvaluation

section MinpolyCoeffRestricted

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))
  {K' : Subfield P} {A : Subring P} (hKA : ∀ x ∈ K', x ∈ A)
  (ψ : A →+* TateAlgebra m Q) (hψ : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm ((ψ x : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = ‖(x : P)‖)
  (hψK : ∀ x (hx : x ∈ K'), ψ ⟨x, hKA x hx⟩ = algebraMap Q (TateAlgebra m Q) (i x))
  {w : Fin m → P} (hwA : ∀ l, w l ∈ A)

include hi hζ in
lemma cardinal_coeffFieldImage_lt_normResidueField (hcard : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hcard0 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    Cardinal.mk (coeffFieldImage i hO ζ (K' := K')) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (carrierImage hO ζ)) ∧
      Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (carrierImage hO ζ)) := by
  have h1 : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (carrierImage hO ζ)) :=
    (mk_normResidueField_le_of_isometry i hi).trans (mk_normResidueField_le_of_isometry (carrierEmbedding hO ζ).rangeRestrictField
      (norm_rangeRestrictField _ (norm_carrierEmbedding hO ζ hζ)))
  have h2 : Cardinal.mk (coeffFieldImage i hO ζ (K' := K')) = Cardinal.mk K' :=
    Cardinal.mk_congr ((carrierEmbedding hO ζ).comp (i.comp K'.subtype)).rangeRestrictFieldEquiv.toEquiv.symm
  exact ⟨h2 ▸ hcard.trans_le h1, hcard0.trans_le h1⟩

include hi hζ hψ hψK in
theorem exists_minpoly_coeff_eq_evalTsum_restricted {p : ℕ} [CharP Q p] (hMT : MinpolyCoeffMemTate.{u}) (hMI : MinpolyCoeffMemTateDescent.{u} p)
    (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hK'sph : Desingularization.AbsorbingWords.SphericallyComplete K')
    (hcard : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hcard0 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1)
    {s : ℕ} (b : Fin s → P) (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G))
    {s' : ℕ} (b' : Fin s' → TateAlgebra m Q) (hb' : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b' j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : TateAlgebra m Q, ∃ c : Fin s' → TateAlgebra m Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b' j)
    (y : A) (hy : ‖(y : P)‖ ≤ 1) :
    ∃ mk : ℕ → MvPowerSeries (Fin m) P,
      (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧
      ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) (mk j)) =
        ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).coeff j : H) := by
  have : CharP H p := charP_of_injective_ringHom (carrierEmbedding hO ζ).injective p
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hι := norm_carrierEmbedding hO ζ hζ
  have hG := isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE
  have hcP := cardinal_coeffFieldImage_lt_normResidueField i hi hO ζ hζ hcard hcard0
  have halg := isAlgebraic_evalMapRestrictTaylorHom i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw b hbA hspan y
  have hmt := memTateAlgebra_minpoly_coeff_carrierAdjoinClosure hO ζ hζ ψ hψ hwA hMT hsph honto hw hgE b' hb' hspanE (evalMapRestrictTaylorHom hO ζ ψ y)
    ⟨ψ y, rfl⟩ (by rw [norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ]; exact hy)
  set jK : K' →+* H := (carrierEmbedding hO ζ).comp (i.comp K'.subtype) with hjK
  have hj : ∀ x : K', ‖jK x‖ = ‖x‖ := fun x => by
    rw [hjK, RingHom.comp_apply, hι, RingHom.comp_apply, hi]; rfl
  have hle : coeffFieldImage i hO ζ (K' := K') ≤ carrierImage hO ζ := by
    rintro _ ⟨x, rfl⟩; exact ⟨i x, rfl⟩
  have hmi := hMI H (carrierImage hO ζ) (coeffFieldImage i hO ζ (K' := K')) (coeffFieldAdjoinClosure i hO ζ ψ hwA) (carrierAdjoinClosure hO ζ ψ hwA) m
    (basisSeriesImage hO ζ hτR) (evalMapRestrictTaylorHom hO ζ ψ y) (isMaximalValuedField_fieldRange _ hι hac hsph honto) hle
    (CoefficientMaps.sphericallyComplete_fieldRange jK hj hK'sph) hcP.1 hcP.2 hG rfl halg rfl hmt
  choose c hcR hcK hce using hmi
  have hpull : ∀ j, ∃ c0 : MvPowerSeries (Fin m) K', map jK c0 = c j := fun j =>
    exists_map_eq_of_coeff_mem_range jK (c j) (fun I => (hcK j I).1)
  choose c0 hc0 using hpull
  have hcoeff : ∀ j I, coeff I (c j) = (carrierEmbedding hO ζ).comp i (coeff I (map K'.subtype (c0 j))) := by
    intro j I; rw [← hc0 j, coeff_map, coeff_map]; rfl
  have hnorm : ∀ j I, ‖coeff I (c j)‖ = ‖coeff I (map K'.subtype (c0 j))‖ := by
    intro j I; rw [hcoeff, RingHom.comp_apply, hι, hi]
  refine ⟨fun j => map K'.subtype (c0 j), fun j => ⟨fun ε hε => ?_, fun I => ⟨?_, ?_⟩⟩, fun j => ?_⟩
  · simpa only [hnorm] using hcR j ε hε
  · rw [coeff_map]; exact (coeff I (c0 j)).2
  · rw [← hnorm]; exact (hcK j I).2
  · have : map ((carrierEmbedding hO ζ).comp i) (map K'.subtype (c0 j)) = c j := by
      ext I; rw [coeff_map, ← hcoeff]
    rw [this, hce j]

include hζ hψ in
lemma eq_of_evalMapRestrictTaylorHom_eq {x y : A} (h : evalMapRestrictTaylorHom hO ζ ψ x = evalMapRestrictTaylorHom hO ζ ψ y) : x = y := by
  have h0 : evalMapRestrictTaylorHom hO ζ ψ (x - y) = 0 := by rw [map_sub, h, sub_self]
  have := norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ (x - y)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (Subtype.ext (by simpa using (norm_eq_zero.1 this.symm)))

include hi hζ hψ hψK in
lemma sum_evalTsum_mul_pow_eq_zero (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) (y : A)
    (mk : ℕ → MvPowerSeries (Fin m) P)
    (hmk : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1)
    (hev : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) (mk j)) =
      ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).coeff j : H)) :
    ∑ j ∈ Finset.range ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).natDegree + 1),
      Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * (y : P) ^ j = 0 := by
  set μ := minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y) with hμ
  have hmem : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) ∈ A := fun j =>
    evalTsum_mem_of_isClosed hAc hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)
  have hLe : ∀ j, evalMapRestrictTaylorHom hO ζ ψ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmem j⟩ = (μ.coeff j : H) := fun j => by
    rw [evalMapRestrictTaylorHom_evalTsum i hO ζ hζ hKA ψ hψ hψK hwA hAc hw (hmk j).1 (fun I => ((hmk j).2 I).1), hev j]
  have hsum : (∑ j ∈ Finset.range (μ.natDegree + 1), (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmem j⟩ : A) * y ^ j) = 0 := by
    apply eq_of_evalMapRestrictTaylorHom_eq hO ζ hζ ψ hψ
    rw [map_sum, map_zero]
    have := minpoly.aeval (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)
    rw [← hμ, Polynomial.aeval_eq_sum_range] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hLe, Algebra.smul_def]; rfl
  have := congrArg (fun a : A => (a : P)) hsum
  simpa using this

include hζ in
lemma eq_one_of_evalTsum_map_eq_one {E : Type u} [NormedField E] (j : E →+* H) (hG : IsGaussVariables (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)))
    (hj : ∀ x, j x ∈ carrierImage hO ζ) (hjn : ∀ x, ‖j x‖ = ‖x‖)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (h1 : Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map j c) = 1) :
    c = 1 := by
  have h := RestrictedSeriesEvaluation.eq_of_evalTsum_eq (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) hG (isRestricted_map j hjn hc)
    (FiberSystems.TranslationComposition.isRestricted_one) (fun I => by rw [coeff_map]; exact hj _)
    (fun I => by rw [coeff_one]; split_ifs; exacts [(carrierImage hO ζ).one_mem, (carrierImage hO ζ).zero_mem])
    (by rw [h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one])
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, ← map_one (MvPowerSeries.map (σ := Fin m) j), coeff_map] at this
  exact j.injective this

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end MinpolyCoeffRestricted

section IntegralPointsOfRoots

open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {H : Type u} [Field H] (K : Subfield H) {x : H}

lemma pow_natDegree_add_sum_minpoly_coeff_eq_zero (hx : IsIntegral K x) :
    x ^ (minpoly K x).natDegree + ∑ j ∈ Finset.range (minpoly K x).natDegree,
      ((minpoly K x).coeff j : H) * x ^ j = 0 := by
  have := minpoly.aeval K x
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hx).coeff_natDegree,
    one_smul, add_comm] at this
  rw [← this]
  congr 1

open Polynomial in
lemma eq_zero_of_sum_mul_pow_lt_natDegree_eq_zero (hx : IsIntegral K x) (a : ℕ → H) (ha : ∀ j, a j ∈ K)
    (h : ∑ j ∈ Finset.range (minpoly K x).natDegree, a j * x ^ j = 0) :
    ∀ j < (minpoly K x).natDegree, a j = 0 := by
  classical
  set d := (minpoly K x).natDegree with hd
  set q : K[X] := ∑ j ∈ Finset.range d, Polynomial.C (⟨a j, ha j⟩ : K) * Polynomial.X ^ j with hq
  have hqx : aeval x q = 0 := by
    rw [hq, map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, aeval_C, aeval_X]; rfl
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero K x hne hqx
    have h2 : q.degree < d := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun j hj => ?_
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
    rw [degree_eq_natDegree (minpoly.ne_zero hx)] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  intro j hj
  have := congrArg (fun q : K[X] => q.coeff j) hq0
  simp only [hq, finset_sum_coeff, coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd (Finset.mem_range.2 hj) h'),
    if_pos rfl] at this
  exact congrArg Subtype.val this

end
section
variable {H : Type u} [NormedField H]

lemma isIntegral_of_isAlgebraic (K : Subfield H) {x : H} (h : IsAlgebraic K x) : IsIntegral K x := h.isIntegral

lemma isIntegral_of_le {K L : Subfield H} (hKL : K ≤ L) {x : H} (h : IsIntegral K x) : IsIntegral L x := by
  obtain ⟨f, hfm, hf⟩ := h
  exact ⟨f.map (Subfield.inclusion hKL), hfm.map _, by rw [Polynomial.eval₂_map]; exact hf⟩

lemma topologicalClosure_mono {K L : Subfield H} (h : K ≤ L) : K.topologicalClosure ≤ L.topologicalClosure :=
  fun _ hx => closure_mono h hx

lemma adjoinVariables_mono {K L : Subfield H} (h : K ≤ L) {m : ℕ} (w : Fin m → H) : adjoinVariables K w ≤ adjoinVariables L w :=
  sup_le_sup_right h _

end

section
variable {P Q H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))
  {K' : Subfield P} {A : Subring P} (hKA : ∀ x ∈ K', x ∈ A)
  (ψ : A →+* TateAlgebra m Q) (hψ : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm ((ψ x : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = ‖(x : P)‖)
  (hψK : ∀ x (hx : x ∈ K'), ψ ⟨x, hKA x hx⟩ = algebraMap Q (TateAlgebra m Q) (i x))
  {w : Fin m → P} (hwA : ∀ l, w l ∈ A)

include hi hζ hψ hψK in
theorem exists_ringEquiv_point_evalTsum_eq_of_isRoot {p : ℕ} [CharP Q p] (hMT : MinpolyCoeffMemTate.{u}) (hRootOfMinpolyConjugate : MinpolyRootConjugate.{u} p)
    (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hK'sph : Desingularization.AbsorbingWords.SphericallyComplete K')
    (hcard : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hcard0 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1)
    {s : ℕ} (b : Fin s → P) (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G))
    {s' : ℕ} (b' : Fin s' → TateAlgebra m Q) (hb' : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b' j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : TateAlgebra m Q, ∃ c : Fin s' → TateAlgebra m Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b' j)
    (y : A) (hy : ‖(y : P)‖ ≤ 1) (mk : ℕ → MvPowerSeries (Fin m) P)
    (hmk : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1)
    (hev : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) (mk j)) =
      ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).coeff j : H))
    (ω : Fin m → Q) (hω : ∀ l, ‖ω l‖ ≤ 1) (ρ : Q)
    (hroot : ∑ j ∈ Finset.range ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).natDegree + 1),
      Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk j)) * ρ ^ j = 0) :
    ∃ σ : Q ≃+* Q, (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ x ∈ K', σ (i x) = i x) ∧ ∃ z : Fin m → Q,
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisSeries ψ hwA l) = σ.symm (ω l)) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum z ((ψ y : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = σ.symm ρ := by
  classical
  have : CharP H p := charP_of_injective_ringHom (carrierEmbedding hO ζ).injective p
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hι := norm_carrierEmbedding hO ζ hζ
  have hG := isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE
  have hw' := norm_basisSeriesImage_le_one hO ζ hζ hτ hτR
  have hcP := cardinal_coeffFieldImage_lt_normResidueField i hi hO ζ hζ hcard hcard0
  have halg := isAlgebraic_evalMapRestrictTaylorHom i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw b hbA hspan y
  set y' := evalMapRestrictTaylorHom hO ζ ψ y with hy'
  have hmt := memTateAlgebra_minpoly_coeff_carrierAdjoinClosure hO ζ hζ ψ hψ hwA hMT hsph honto hw hgE b' hb' hspanE y' ⟨ψ y, rfl⟩
    (by rw [hy', norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ]; exact hy)
  set jK : K' →+* H := (carrierEmbedding hO ζ).comp (i.comp K'.subtype) with hjK
  have hj : ∀ x : K', ‖jK x‖ = ‖x‖ := fun x => by
    rw [hjK, RingHom.comp_apply, hι, RingHom.comp_apply, hi]; rfl
  have hle : coeffFieldImage i hO ζ (K' := K') ≤ carrierImage hO ζ := by
    rintro _ ⟨x, rfl⟩; exact ⟨i x, rfl⟩
  have hKcPc : coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K') ≤ carrierAdjoinClosure hO ζ ψ hwA :=
    topologicalClosure_mono (adjoinVariables_mono hle _)
  have hintK : IsIntegral (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) y' := isIntegral_of_isAlgebraic _ halg
  have hintP : IsIntegral (carrierAdjoinClosure hO ζ ψ hwA) y' := isIntegral_of_le hKcPc hintK
  have hcomp : CompleteSpace (carrierImage hO ζ) := completeSpace_fieldRange_of_sphericallyComplete _ hι hsph
  set eι : Q ≃+* carrierImage hO ζ := (carrierEmbedding hO ζ).rangeRestrictFieldEquiv with heι_def
  have heι : ∀ x, ((eι x : carrierImage hO ζ) : H) = carrierEmbedding hO ζ x := fun x => rfl
  have heιn : ∀ x, ‖eι x‖ = ‖x‖ := fun x => hι x
  have heιsn : ∀ x, ‖eι.symm x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← eι.apply_symm_apply x]
    rw [heιn]
  set mc : ℕ → MvPowerSeries (Fin m) (carrierImage hO ζ) := fun j => map ((eι : Q →+* carrierImage hO ζ).comp i) (mk j)
    with hmc_def
  have hmcmap : ∀ j, map (carrierImage hO ζ).subtype (mc j) = map ((carrierEmbedding hO ζ).comp i) (mk j) := by
    intro j; ext I; simp only [hmc_def, coeff_map]; try rfl
  have hmc : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mc j) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierImage hO ζ).subtype (mc j)) =
      ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) y').coeff j : H) := fun j =>
    ⟨isRestricted_map _ (fun x => (heιn (i x)).trans (hi x)) (hmk j).1, by rw [hmcmap, hev j]⟩
  choose g hgR hgP hge using hmt
  have hpull : ∀ j, ∃ f0 : MvPowerSeries (Fin m) (carrierImage hO ζ), map (carrierImage hO ζ).subtype f0 = g j :=
    fun j => exists_map_eq_of_coeff_mem_range (carrierImage hO ζ).subtype (g j) (fun I => ⟨⟨_, (hgP j I).1⟩, rfl⟩)
  choose fc hfc using hpull
  have hfcn : ∀ j I, ‖coeff I (fc j)‖ = ‖coeff I (g j)‖ := by
    intro j I; rw [← hfc j, coeff_map]; rfl
  have hfcR : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc j) := fun j ε hε => by simpa only [hfcn] using hgR j ε hε
  set ω' : Fin m → carrierImage hO ζ := fun l => eι (ω l) with hω'
  set ρ' : carrierImage hO ζ := eι ρ with hρ'
  have hrel' : ∑ j ∈ Finset.range ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) y').natDegree + 1),
      Desingularization.NonarchimedeanAnalysis.evalTsum ω' (mc j) * ρ' ^ j = 0 := by
    have := congrArg eι hroot
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := map_evalTsum (eι : Q →+* carrierImage hO ζ) (fun x => (heιn x).le) hω (isRestricted_map i hi (hmk j).1)
    simp only [RingEquiv.coe_toRingHom] at h1
    rw [map_mul, map_pow, h1]
    congr 2
  obtain ⟨σ', hσ'n, hσ'K, hσ'rel⟩ := hRootOfMinpolyConjugate H (carrierImage hO ζ) (coeffFieldImage i hO ζ (K' := K')) (coeffFieldAdjoinClosure i hO ζ ψ hwA)
    (carrierAdjoinClosure hO ζ ψ hwA) m (basisSeriesImage hO ζ hτR) y' (isMaximalValuedField_fieldRange _ hι hac hsph honto) hle
    (CoefficientMaps.sphericallyComplete_fieldRange jK hj hK'sph) hcP.1 hcP.2 hG rfl halg rfl mc fc hmc
    (fun j => ⟨hfcR j, fun I => (hfcn j I) ▸ (hgP j I).2, by rw [hfc j, hge j]⟩) ω' ρ'
    (fun l => by rw [hω', heιn]; exact hω l) hrel'
  set σ : Q ≃+* Q := (eι.trans σ').trans eι.symm with hσ_def
  have hσapp : ∀ x, σ x = eι.symm (σ' (eι x)) := fun x => rfl
  have hσn : ∀ x, ‖σ x‖ = ‖x‖ := fun x => by rw [hσapp, heιsn, hσ'n, heιn]
  have hσK : ∀ x ∈ K', σ (i x) = i x := by
    intro x hx
    rw [hσapp]
    have hmem : ((eι (i x) : carrierImage hO ζ) : H) ∈ coeffFieldImage i hO ζ (K' := K') := ⟨⟨x, hx⟩, rfl⟩
    rw [hσ'K _ hmem, RingEquiv.symm_apply_apply]
  set dP := (minpoly (carrierAdjoinClosure hO ζ ψ hwA) y').natDegree with hdP
  have hfciso : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (map (eι.symm : carrierImage hO ζ →+* Q) (fc j)) := fun j =>
    isRestricted_map _ heιsn (hfcR j)
  set F : ℕ → TateAlgebra m Q := fun j => ⟨map (eι.symm : carrierImage hO ζ →+* Q) (fc j), hfciso j⟩ with hF
  have hιF : ∀ j, map (carrierEmbedding hO ζ) ((F j : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = g j := by
    intro j; rw [← hfc j]; ext I
    simp only [hF, coeff_map]
    rw [← heι]; simp
  have hZF : ∀ j, tateAlgebraHom hO ζ (compHom (basisSeries ψ hwA) hτ hτR (F j)) =
      ((minpoly (carrierAdjoinClosure hO ζ ψ hwA) y').coeff j : H) := by
    intro j; rw [tateAlgebraHom_compHom hO ζ hζ hτ hτR, hιF, hge]
  have hZY : tateAlgebraHom hO ζ (ψ y) = y' := rfl
  have hrel : (ψ y) ^ dP + ∑ j ∈ Finset.range dP, compHom (basisSeries ψ hwA) hτ hτR (F j) * (ψ y) ^ j = 0 := by
    apply eq_of_tateAlgebraHom_eq hO ζ hζ
    rw [map_zero, map_add, map_pow, map_sum, hZY]
    simp only [map_mul, map_pow, hZF, hZY]
    exact pow_natDegree_add_sum_minpoly_coeff_eq_zero _ hintP
  have hker : ∀ g' : ℕ → TateAlgebra m Q, ∑ j ∈ Finset.range dP, compHom (basisSeries ψ hwA) hτ hτR (g' j) * (ψ y) ^ j = 0 →
      ∀ j < dP, g' j = 0 := by
    intro g' hg' j hj
    have h0 := congrArg (tateAlgebraHom hO ζ) hg'
    rw [map_sum, map_zero] at h0
    simp only [map_mul, map_pow, tateAlgebraHom_compHom hO ζ hζ hτ hτR, hZY] at h0
    have ha : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) ((g' j : TateAlgebra m Q) : MvPowerSeries (Fin m) Q)) ∈
        carrierAdjoinClosure hO ζ ψ hwA := by
      intro j
      apply TateFractionField.tateAlgebra_subset_closure_adjoinVariables rfl
      exact TateFractionField.mem_tateAlgebra_of_memTateAlgebra hw' ⟨_, isRestricted_map _ hι (g' j).2, fun I =>
        ⟨by rw [coeff_map]; exact ⟨_, rfl⟩, by
          rw [coeff_map, hι]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (g' j).2) I⟩, rfl⟩
    have hz := eq_zero_of_sum_mul_pow_lt_natDegree_eq_zero _ hintP _ ha h0 j hj
    have h1 := RestrictedSeriesEvaluation.eq_of_evalTsum_eq (carrierImage hO ζ) (basisSeriesImage hO ζ hτR) hG (isRestricted_map _ hι (g' j).2)
      FiberSystems.TranslationComposition.isRestricted_zero (fun I => by rw [coeff_map]; exact ⟨_, rfl⟩)
      (fun I => by rw [map_zero]; exact (carrierImage hO ζ).zero_mem) (by rw [hz, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero])
    apply Subtype.ext
    ext I
    have := congrArg (coeff I) h1
    rw [coeff_map, map_zero] at this
    simpa using this
  set ω₀ : Fin m → Q := fun l => σ.symm (ω l) with hω₀
  set ρ₀ : Q := σ.symm ρ with hρ₀
  have hω₀n : ∀ l, ‖ω₀ l‖ ≤ 1 := fun l => by
    rw [hω₀, ← hσn (σ.symm (ω l)), RingEquiv.apply_symm_apply]; exact hω l
  set θ : carrierImage hO ζ →+* Q := (eι.symm : carrierImage hO ζ →+* Q).comp (σ'.symm : carrierImage hO ζ →+* carrierImage hO ζ) with hθ
  have hθa : ∀ x, θ x = eι.symm (σ'.symm x) := fun x => rfl
  have hθn : ∀ x, ‖θ x‖ = ‖x‖ := fun x => by
    rw [hθa, heιsn]
    conv_rhs => rw [← σ'.apply_symm_apply x]
    rw [hσ'n]
  have hfc1 : fc dP = 1 := by
    refine eq_one_of_evalTsum_map_eq_one (hO := hO) (ζ := ζ) (hζ := hζ) (ψ := ψ) (hwA := hwA) (carrierImage hO ζ).subtype hG
      (fun x => x.2) (fun x => rfl) (hfcR dP) ?_
    rw [hfc dP, hge dP, hdP, (minpoly.monic hintP).coeff_natDegree]; rfl
  have hω'n : ∀ l, ‖ω' l‖ ≤ 1 := fun l => by rw [hω', heιn]; exact hω l
  have key : ∀ j, θ (Desingularization.NonarchimedeanAnalysis.evalTsum ω' (map (σ' : carrierImage hO ζ →+* carrierImage hO ζ) (fc j)) * ρ' ^ j) =
      Desingularization.NonarchimedeanAnalysis.evalTsum ω₀ ((F j : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) * ρ₀ ^ j := by
    intro j
    rw [map_mul, map_pow, map_evalTsum θ (fun x => (hθn x).le) hω'n
      (isRestricted_map _ hσ'n (hfcR j))]
    congr 2
    ext I
    simp only [hF, coeff_map, hθa, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  have hroot₀ : ρ₀ ^ dP + ∑ j ∈ Finset.range dP,
      Desingularization.NonarchimedeanAnalysis.evalTsum ω₀ ((F j : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) * ρ₀ ^ j = 0 := by
    have := congrArg θ hσ'rel
    rw [map_sum, map_zero, Finset.sum_range_succ, key] at this
    rw [← this, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => (key j).symm
    · have : ((F dP : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = 1 := by
        show map (eι.symm : carrierImage hO ζ →+* Q) (fc dP) = 1
        rw [hfc1, map_one]
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one, one_mul]
  have := hac
  obtain ⟨z, hz1, hzτ, hzY⟩ := exists_evalTsum_eq_of_root honto (basisSeries ψ hwA) hτ hτR b' hb' hspanE (ψ y) dP F hrel hker
    ω₀ hω₀n ρ₀ hroot₀
  exact ⟨σ, hσn, hσK, z, hz1, hzτ, hzY⟩

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

end IntegralPointsOfRoots
