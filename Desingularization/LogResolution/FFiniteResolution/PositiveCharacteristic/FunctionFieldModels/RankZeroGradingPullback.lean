import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RealValuationCenter

section ValuationCenterOnFrame

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_normalizedTube_support_eq_top_hasCenter {j : ℕ} (F : TorusVarietyWithBoundary k K j) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    (hdom : ∀ R ∈ W, ∃ R₀ ∈ F.X, Dominates R R₀) {R : Subalgebra k K} (hRW : R ∈ W)
    (hZ : (1 : K) ∉ pullback F.X F.π R) : ∃ w ∈ F.normalizedTube, w.R = ⊤ ∧ w.HasCenterOn R := by
  obtain ⟨R₀, hR₀, hd⟩ := hdom R hRW
  obtain ⟨S, hSf, hSR₀, ⟨f₀, hf₀S, hf₀⟩, hJ⟩ := exists_finite_spanIn_eq F.var F.idl hR₀
  have hSR : S ⊆ R := fun s hs => hd.1 (hSR₀ hs)
  have hSπ : ∀ s ∈ S, s ∈ F.π R₀ := fun s hs => by
    rw [hJ]
    exact Submodule.subset_span hs
  have hnu : ∀ s ∈ S, ¬ IsUnitIn R s := fun s hs hu => hZ (one_mem_spanIn_of_inv_mem
      (Submodule.subset_span ⟨R₀, hR₀, hd, hSπ s hs⟩) hu.2.1 hu.2.2)
  obtain ⟨A, hA, hRA, -⟩ := exists_isAffineChart_mem_spec hW hRW
  obtain ⟨v, hv, hvR⟩ := exists_isRealValuation_le_one ⟨A, hA, hRA⟩ ⟨hSR hf₀S, hnu f₀ hf₀S⟩ hf₀
  obtain ⟨s₀, hs₀, hmax⟩ := hSf.toFinset.exists_max_image v ⟨f₀, hSf.mem_toFinset.2 hf₀S⟩
  rw [Set.Finite.mem_toFinset] at hs₀
  have hM0 : 0 < v s₀ :=
    lt_of_lt_of_le ((hv.nonneg f₀).lt_of_ne fun e => hf₀ ((hv.zero f₀).1 e.symm))
      (hmax f₀ (hSf.mem_toFinset.2 hf₀S))
  have hM1 : v s₀ < 1 := ((hvR s₀ (hSR hs₀)).2).2 (hnu s₀ hs₀)
  have hlog : Real.log (v s₀) < 0 := Real.log_neg hM0 hM1
  have ht : 0 < -1 / Real.log (v s₀) := div_pos_of_neg_of_neg (by norm_num) hlog
  have hMt : v s₀ ^ (-1 / Real.log (v s₀)) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hM0]
    congr 1
    field_simp [hlog.ne]
  have hk : ∀ c : k, v (algebraMap k K c) ≤ 1 := fun c => (hvR _ (R.algebraMap_mem c)).1
  let w : SeminormPoint k K := pointOfRealValuationPow hv hk ht
  have hwR : w.R = ⊤ := rfl
  have hcR : w.HasCenterOn R := ⟨le_top, fun f hf => ⟨Real.rpow_le_one (hv.nonneg f) (hvR f hf).1 ht.le,
      (rpow_lt_one_iff_of_pos (hv.nonneg f) ht).trans (hvR f hf).2⟩⟩
  have hc₀ : w.HasCenterOn R₀ := hasCenter_of_dominates hcR hd
  have hXtop := top_mem_of_isNormalSeparatedVariety F.var
  have hone : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S', -, -, ⟨f', hf'S, hf'⟩, hJ'⟩ := exists_finite_spanIn_eq F.var F.idl hXtop
    rw [hJ']
    exact one_mem_spanIn_of_inv_mem (Submodule.subset_span hf'S) hf' trivial
  have hG : IsGreatest {t' | ∃ R' ∈ F.X, w.HasCenterOn R' ∧ ∃ f ∈ F.π R', t' = w.v f}
      (v s₀ ^ (-1 / Real.log (v s₀))) := by
    refine ⟨⟨R₀, hR₀, hc₀, s₀, hSπ s₀ hs₀, rfl⟩, ?_⟩
    rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    have e := eq_of_hasCenter_of_support_eq_top F.var hwR hR' hR₀ hc' hc₀
    subst e
    rw [hJ] at hf
    exact Real.rpow_le_rpow (hv.nonneg f) (apply_le_of_mem_spanIn hv (fun r hr => (hvR r (hd.1 hr)).1) hM0.le
      (fun s hs => hmax s (hSf.mem_toFinset.2 hs)) f hf) ht.le
  refine ⟨w, ⟨⟨hXtop, hone, R₀, hR₀, hc₀⟩, ?_⟩, hwR, hcR⟩
  unfold idealNorm
  rw [hG.csSup_eq, hMt]

theorem existsValuationCentredOfDominatesFrame (k : Type u) [Field k] : ExistsValuationCentredOfDominatesFrame k :=
  fun _ _ _ _ F _ hW hdom _ hR hZ =>
    let ⟨w, hw, _, hc⟩ := exists_mem_normalizedTube_support_eq_top_hasCenter F hW hdom hR hZ
    ⟨w, hw, hc⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u
theorem existsValuationCentredOfDominatesFrame (k : Type u) [Field k] : ExistsValuationCentredOfDominatesFrame k := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters.existsValuationCentredOfDominatesFrame k
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end ValuationCenterOnFrame

section RankZeroGradingPullback

open IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) : IsLocalRing R.toSubring :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hloc a a.2 with h | h
    · exact Or.inl (isUnit_of_inv_mem a.2 h.2.1 h.2.2)
    · exact Or.inr (isUnit_of_inv_mem (x := 1 - (a : K)) (sub_mem (one_mem _) a.2) h.2.1 h.2.2)

theorem exists_valuation_dominates {R : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, fun f ⟨hf, hu⟩ => ⟨hle hf, fun hu' => hu ?_⟩⟩⟩
  have h1 : IsUnit (Subring.inclusion hle ⟨f, hf⟩) := isUnit_of_inv_mem (S := B.toSubring) (hle hf) hu'.2.1 hu'.2.2
  have h2 := isUnit_of_map_unit (Subring.inclusion hle) _ h1
  exact ⟨hf, (ne_zero_and_inv_mem_of_isUnit _ h2).1, (ne_zero_and_inv_mem_of_isUnit _ h2).2⟩

theorem isLocalSubalgebra_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R :=
  let ⟨A, hA, hRA, _⟩ := exists_isAffineChart_mem_spec hW hR
  (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint ⟨A, hA, hRA⟩).1

theorem eq_of_dominates_of_dominates {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R R₁ R₂ : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (h1 : R₁ ∈ W)
    (h2 : R₂ ∈ W) (d1 : Dominates R R₁) (d2 : Dominates R R₂) : R₁ = R₂ :=
  let ⟨O, hO, hd⟩ := exists_valuation_dominates hR
  hW.2 R₁ h1 R₂ h2 O hO (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd d1) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd d2)

theorem pullback_eq_spanIn_of_dominates {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} {R R₀ : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R)
    (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) : pullback X J R = spanIn R (J R₀) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R', hR', hd', hf⟩
    rwa [eq_of_dominates_of_dominates hX hR hR' hR₀ hd' hd] at hf
  · intro hf
    exact ⟨R₀, hR₀, hd, hf⟩

theorem spanIn_idealSheaf_eq {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : spanIn R (J R) = J R := by
  obtain ⟨S, -, -, -, hS⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [hS]
  exact congrArg (fun N : Submodule R K => (N : Set K)) (Submodule.span_eq _)

theorem pullback_eq_of_mem {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) : pullback X J R = J R := by
  rw [pullback_eq_spanIn_of_dominates hX (isLocalSubalgebra_of_mem hX hR) hR (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl R), spanIn_idealSheaf_eq hX hJ hR]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem idealSheaf_subset_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨S, -, hSR, -, hS⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [hS]; exact spanIn_subset_of_subset hSR

theorem component_eq_top_of_rank_zero (G : TorusGrading k K 0) (l : Fin 0 → ℤ) : G.pc l = ⊤ := by
  have hl : l = 0 := Subsingleton.elim _ _
  subst hl
  rw [eq_top_iff]
  intro x _
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup _ 0)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using this

theorem isHomogeneousIdeal_of_rank_zero (G : TorusGrading k K 0) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : G.IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  exact ⟨S, hSA, fun f _ => ⟨0, by rw [component_eq_top_of_rank_zero]; trivial⟩, hS⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters

end RankZeroGradingPullback
