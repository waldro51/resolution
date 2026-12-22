module

public import Desingularization.LogResolution.AdditivePolynomials.DeckBaseChange
public import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
public import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality

@[expose] public section

section DeckConjugationInverse

section DeckConjugation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}
  {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
  (hbl : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockNorm S hj a₀ c h)
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)

omit [CompleteSpace P] in
lemma norm_symm_apply_eq (hg : ∀ x, ‖g x‖ = ‖x‖) (x : P) : ‖g.symm x‖ = ‖x‖ := by
  rw [← hg, g.apply_symm_apply]

include hg hτ hσ hτσ in
lemma evalTsum_transport {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (σ i)) = fun i => g (x i) := by
  funext i
  rw [show transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) from rfl,
    ← evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hσ.1 i).1.hasBoundedCoeffs, hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

include hg hτ hσ hστ in
lemma transport_symm_evalTsum_eq {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) : transport g τ (fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i))) = y := by
  funext m
  rw [show transport g τ (fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i))) =
      fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)))) (τ m) from rfl]
  simp only [g.apply_symm_apply]
  rw [← evalTsum_comp hσ hy (hτ.1 m).1.hasBoundedCoeffs, hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

include hg hσ in
lemma inOpenUnitPolydisc_symm_evalTsum {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)) := fun i => by
  rw [norm_symm_apply_eq hg]; exact inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hσ hy i

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto hg hτ hβ hbl hσ hτσ hστ

theorem isDeckTransformation_conjugate {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hD : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D) (hDβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (baseMap S hj m) = baseMap S hj m)
    (hDs : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) :
    IsDeckTransformation S hj (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m))) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m))) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m)) ∧
    ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m)))) =
      transport g τ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m) := by
  set gd : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => map (g : P →+* P) (D i) with hgd
  have hgdA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism gd := isPolydiscAutomorphism_map (g : P →+* P) hg hD
  set C : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp gd (τ m)) with hC
  have hCA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism C := isPolydiscAutomorphism_comp hσ (isPolydiscAutomorphism_comp hgdA hτ)
  have key : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (C m)) = transport g τ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m) := by
    intro x hx; funext m
    rw [hC]; simp only
    rw [evalTsum_comp hσ (inOpenUnitPolydisc_transport hg hτ hx) (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.hasBoundedCoeffs), evalTsum_transport hg hτ hσ hτσ hx,
      evalTsum_comp hgdA (inOpenUnitPolydisc_comp hg hx) (hτ.1 m).1.hasBoundedCoeffs]
    rw [show transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (Desingularization.NonarchimedeanAnalysis.evalTsum x (D i))) (τ m) from rfl]
    congr 1; funext i
    rw [hgd]; exact evalTsum_map_of_hasBoundedCoeffs hg hx (hD.1 i).1.hasBoundedCoeffs
  have hCβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp C (baseMap S hj m) = baseMap S hj m := by
    intro m
    rw [hC, ← comp_comp_of_hasBoundedCoeffs hσ (isPolydiscAutomorphism_comp hgdA hτ) (hasBoundedCoeffs_baseMap m), ← comp_comp_of_hasBoundedCoeffs hgdA hτ (hasBoundedCoeffs_baseMap m), hβ,
      hgd, comp_map (g : P →+* P) hg hD (hasBoundedCoeffs_baseMap m), hDβ, ← hβ, comp_comp_of_hasBoundedCoeffs hσ hτ (hasBoundedCoeffs_baseMap m),
      funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  have hCs : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → SameBlock S hj y fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (C m) := by
    intro y hy
    have hx := inOpenUnitPolydisc_symm_evalTsum hg hσ hy
    have e := key _ hx
    rw [transport_symm_evalTsum_eq hg hτ hσ hστ hy] at e
    have := (sameBlock_transport_iff hg hτ hβ hbl hx (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hD hx)).1 (hDs _ hx)
    rw [transport_symm_evalTsum_eq hg hτ hσ hστ hy] at this
    rw [e]; exact this
  refine ⟨isDeckTransformation_of_sameBlock honto hCA hCβ hCs, fun m => ?_, key⟩
  rw [comp_comp_of_hasBoundedCoeffs hτ hσ (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.hasBoundedCoeffs), funext hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckConjugation

section DeckConjugationInverse

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}
  {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
  (hbl : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockNorm S hj a₀ c h)
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)

omit [CompleteSpace P] [IsUltrametricDist P] in
lemma map_map_symm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp [coeff_map]

omit [CompleteSpace P] [IsUltrametricDist P] in
lemma map_symm_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp [coeff_map]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto hg hτ hβ hbl hσ hτσ hστ

theorem isDeckTransformation_conjugate_symm {E : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hE : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism E) (hEβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (baseMap S hj m) = baseMap S hj m)
    (hEs : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (E m)) :
    IsDeckTransformation S hj (fun m => map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ m)))) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ i))))) (τ m) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (E m)) ∧
    ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ m))))) =
      fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (E m) := by
  have hgs := norm_symm_apply_eq hg
  set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ m) with hG
  have hGA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism G := isPolydiscAutomorphism_comp hE hσ
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m) with hF
  have hFA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism F := isPolydiscAutomorphism_comp hτ hGA
  set D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => map (g.symm : P →+* P) (F m) with hD
  have hDA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D := isPolydiscAutomorphism_map (g.symm : P →+* P) hgs hFA
  have hFτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp F (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (E m) := by
    intro m
    rw [hF, ← comp_comp_of_hasBoundedCoeffs hτ hGA (hτ.1 m).1.hasBoundedCoeffs, hG, ← comp_comp_of_hasBoundedCoeffs hE hσ (hτ.1 m).1.hasBoundedCoeffs, hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  have hgD : (fun i => map (g : P →+* P) (D i)) = F := funext fun i => map_map_symm _
  have hval : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) =
      fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (E m)) (σ i)) := by
    intro x hx; funext i
    have e1 := evalTsum_map (g.symm : P →+* P) hgs (inOpenUnitPolydisc_comp hg hx) (hFA.1 i).1.hasBoundedCoeffs
    rw [hD]; simp only
    rw [show (fun m => (g.symm : P →+* P) (g (x m))) = x from funext fun m => by simp] at e1
    rw [e1]
    change g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (F i)) = g.symm _
    congr 1
    rw [hF]; simp only
    rw [evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hGA.1 i).1.hasBoundedCoeffs, hG]; simp only
    exact evalTsum_comp hE (inOpenUnitPolydisc_transport hg hτ hx) (hσ.1 i).1.hasBoundedCoeffs
  have hTransportEval : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (E m) := by
    intro x hx
    rw [hval x hx]; exact transport_symm_evalTsum_eq hg hτ hσ hστ (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hE (inOpenUnitPolydisc_transport hg hτ hx))
  have hDβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (baseMap S hj m) = baseMap S hj m := by
    intro m
    have e1 : baseMap S hj m = map (g.symm : P →+* P) (map (g : P →+* P) (baseMap S hj m)) := (map_symm_map _).symm
    conv_lhs => rw [e1]
    rw [hD, comp_map (g.symm : P →+* P) hgs hFA (hasBoundedCoeffs_map _ hg (hasBoundedCoeffs_baseMap m)), ← hβ,
      comp_comp_of_hasBoundedCoeffs hFA hτ (hasBoundedCoeffs_baseMap m), funext hFτ, ← comp_comp_of_hasBoundedCoeffs hτ hE (hasBoundedCoeffs_baseMap m), hEβ, hβ, map_symm_map]
  have hDs : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m) := by
    intro x hx
    rw [sameBlock_transport_iff hg hτ hβ hbl hx (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hDA hx), hTransportEval x hx]
    exact hEs _ (inOpenUnitPolydisc_transport hg hτ hx)
  refine ⟨isDeckTransformation_of_sameBlock honto hDA hDβ hDs, fun m => ?_, hTransportEval⟩
  rw [show (fun i => map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ i))))) = F from hgD]
  exact hFτ m

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckConjugationInverse

end DeckConjugationInverse

section DisplacementEstimate

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma norm_pow_sub_pow_le {u w : P} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (e : ℕ) : ‖u ^ e - w ^ e‖ ≤ ‖u - w‖ := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : u ^ (e + 1) - w ^ (e + 1) = u ^ e * (u - w) + (u ^ e - w ^ e) * w := by ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans ih

lemma norm_mul_sub_mul_le_max {a a' b b' : P} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := by
  have h1 : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [h1, max_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb'

lemma norm_monomialEval_sub_le {x y : Fin j → P} (hx : ∀ m, ‖x m‖ ≤ 1) (hy : ∀ m, ‖y m‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ ‖x - y‖ := by
  classical
  induction I using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  | single_add a b f ha hb ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    have hy1 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y f‖ ≤ 1 := by
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hy f
      rwa [one_pow] at this
    refine (norm_mul_sub_mul_le_max (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)) hy1).trans
      (max_le ?_ ih)
    refine (norm_pow_sub_pow_le (hx a) (hy a) b).trans ?_
    have := norm_le_pi_norm (x - y) a
    simpa using this

theorem norm_evalTsum_sub_le_of_hasIntegralCoeffs {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) {x y : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) - fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (τ m)‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => ?_
  simp only [Pi.sub_apply]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq,
    ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx (hτ m).hasBoundedCoeffs).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hy (hτ m).hasBoundedCoeffs)]
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _)
  intro I
  rw [← mul_sub, norm_mul]
  calc ‖coeff I (τ m)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ 1 * ‖x - y‖ :=
        mul_le_mul (hτ m I) (norm_monomialEval_sub_le (fun m => (hx m).le) (fun m => (hy m).le) I)
          (norm_nonneg _) zero_le_one
    _ = ‖x - y‖ := one_mul _

theorem norm_evalTsum_sub_le_displacement {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hD : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D) {w : Fin j → P} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w) :
    ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum w (D m)) - w‖ ≤ displacement D := by
  have h0 : 0 ≤ displacement D := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
  simp only [Pi.sub_apply]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hD.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum w (D m) - w m = Desingularization.NonarchimedeanAnalysis.evalTsum w (D m - X m) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hw (hD.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hw m).le) _ hb).trans ?_
  unfold displacement
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m)) (Set.finite_range _).bddAbove m

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DisplacementEstimate

section ConjugateDeckPair

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

lemma displacement_map {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    displacement (fun m => map i (δ m)) = displacement δ := by
  unfold displacement
  congr 1
  funext m
  rw [← map_X i m, ← map_sub, supNorm_map i hi]

lemma norm_map_sub_map_eq {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (u v : Fin j → P) :
    ‖(fun m => i (u m)) - fun m => i (v m)‖ = ‖u - v‖ := by
  have h : ((fun m => i (u m)) - fun m => i (v m)) = fun m => i ((u - v) m) :=
    funext fun m => by simp
  rw [h, norm_pi_map hi]

end

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
include hi hM hΦ honto hsph hontoQ

theorem exists_ringEquiv_isConjugatePair_decks (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) (hHom' : IsometriesTransitiveOnBlocks S' hj) (hG' : PolydiscPointsGeneric S') (ρ : ℝ) {a : Fin j → Q}
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map i (baseMap S hj m)) (fun m => map i (baseMap S hj m))
        ((fun δ m => map i (δ m)) '' {δ | IsDeckTransformation S hj δ ∧ displacement δ ≤ ρ})
        ((fun δ m => map i (δ m)) '' {δ | IsDeckTransformation S hj δ ∧ displacement δ ≤ ρ}) := by
  have hA' := hasPointwiseOrthonormalFrames_baseChange hi hM hΦ honto hsph hA
  have hbc := isDeckTransformation_map_iff_and_sameBlock_iff hi hM hΦ honto hsph hontoQ hA hE hac hFZ hJ hHom' hG'
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → Q) := fun m => by simp
  obtain ⟨at', hat⟩ : ∃ at' : Fin n → Q, ∀ i, at' i = if hi : (i : ℕ) < j then a ⟨i, hi⟩ else 0 :=
    ⟨_, fun i => rfl⟩
  have hat1 : ∀ i, ‖at' i‖ < 1 := fun i => by
    rw [hat i]
    split_ifs
    · exact ha _
    · simp
  obtain ⟨g, hgG, hgh⟩ := hG' at' hat1
  have hg : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hgG
  obtain ⟨τ, hτ, hτ0, hτβ, hbl⟩ := hHom' g at' hg hat1 hgh
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hβeq : ∀ m, baseMap S' hj m = map i (baseMap S hj m) := baseMap_eq_map hΦ
  have hmg : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map (g.toRingEquiv : Q →+* Q) f = map (g : Q →+* Q) f := fun f => by
    ext I
    simp [coeff_map]
  have hpreTr : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (σ i))) = x := fun x hx => by
    funext i
    have h := congr_fun (evalTsum_transport hg hτ hσ hτσ hx) i
    rw [h]
    simp
  refine ⟨g.toRingEquiv, τ, fun m => ?_, ⟨hg, hτ, fun m => ?_, ?_, ?_⟩⟩
  · rw [hτ0 m, hat, dif_pos (by simp)]
    rfl
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (baseMap S hj m)) = map (g.toRingEquiv : Q →+* Q) (map i (baseMap S hj m))
    rw [← hβeq, hτβ m, hmg]
  · rintro _ ⟨δ, ⟨hδ, hδρ⟩, rfl⟩
    have hD := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hδ
    have hDs := fun x (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) => sameBlock_of_isDeckTransformation hontoQ hA' hD hx
    obtain ⟨hC, hCeq, hCval⟩ := isDeckTransformation_conjugate hg hτ hτβ hbl hσ hτσ hστ hontoQ hD.1 hD.2.1 hDs
    obtain ⟨δ', hδ', hCδ'⟩ := (hbc.1 _).1 hC
    have hC' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i_1 => map (g : Q →+* Q) (map i (δ i_1))) (τ m)) = map i (δ' m) :=
      fun m => congr_fun hCδ' m
    refine ⟨fun m => map i (δ' m), ⟨δ', ⟨hδ', ?_⟩, rfl⟩, fun m => ?_⟩
    · set w : Fin j → Q := fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (σ i)) with hw
      have hwD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := inOpenUnitPolydisc_symm_evalTsum hg hσ h0D
      have hTw : transport g τ w = 0 := transport_symm_evalTsum_eq hg hτ hσ hστ h0D
      have hv := hCval w hwD
      rw [hTw] at hv
      simp only [hC'] at hv
      calc displacement δ' ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ' m)‖ := displacement_le_norm_evalTsum_zero honto hA hE hJ hδ'
        _ = ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map i (δ' m))‖ := by
            simp only [evalTsum_zero_map]
            exact (norm_pi_map hi _).symm
        _ = ‖transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum w (map i (δ m))) - transport g τ w‖ := by rw [hv, hTw, sub_zero]
        _ ≤ ‖(fun m => g (Desingularization.NonarchimedeanAnalysis.evalTsum w (map i (δ m)))) - fun m => g (w m)‖ :=
            norm_evalTsum_sub_le_of_hasIntegralCoeffs (fun m => (hτ.1 m).1) (inOpenUnitPolydisc_comp hg (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hD.1 hwD)) (inOpenUnitPolydisc_comp hg hwD)
        _ = ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum w (map i (δ m))) - w‖ := norm_map_sub_map_eq (i := (g : Q →+* Q)) hg _ _
        _ ≤ displacement (fun m => map i (δ m)) := norm_evalTsum_sub_le_displacement hD.1 hwD
        _ = displacement δ := displacement_map hi δ
        _ ≤ ρ := hδρ
    · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (δ' m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) (τ m)
      rw [← hC' m, hCeq m]
      congr 1
  · rintro _ ⟨δ', ⟨hδ', hδ'ρ⟩, rfl⟩
    have hE' := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hδ'
    have hEs := fun x (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) => sameBlock_of_isDeckTransformation hontoQ hA' hE' hx
    obtain ⟨hDd, hDeq, hDval⟩ := isDeckTransformation_conjugate_symm hg hτ hτβ hbl hσ hτσ hστ hontoQ hE'.1 hE'.2.1 hEs
    obtain ⟨δ, hδ, hDδ⟩ := (hbc.1 _).1 hDd
    have hD' : ∀ m, map (g.symm : Q →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ' m)) (σ m))) = map i (δ m) :=
      fun m => congr_fun hDδ m
    refine ⟨fun m => map i (δ m), ⟨δ, ⟨hδ, ?_⟩, rfl⟩, fun m => ?_⟩
    · set a0 := transport g τ 0 with ha0
      have ha0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a0 := inOpenUnitPolydisc_transport hg hτ h0D
      have hv := hDval 0 h0D
      simp only [hD'] at hv
      have hD0 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map i (δ m))) =
          fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) (σ i')) := by
        rw [← hv, hpreTr _ (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism (isPolydiscAutomorphism_map i hi hδ.1) h0D)]
      have h00 : (0 : Fin j → Q) = fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a0 (σ i')) := (hpreTr 0 h0D).symm
      calc displacement δ ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)‖ := displacement_le_norm_evalTsum_zero honto hA hE hJ hδ
        _ = ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map i (δ m))‖ := by
            simp only [evalTsum_zero_map]
            exact (norm_pi_map hi _).symm
        _ = ‖(fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) (σ i'))) -
              fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a0 (σ i'))‖ := by rw [hD0, ← h00, sub_zero]
        _ = ‖(fun i' => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) (σ i')) - fun i' => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (σ i')‖ :=
            norm_map_sub_map_eq (i := (g.symm : Q →+* Q)) (norm_symm_apply_eq hg) _ _
        _ ≤ ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) - a0‖ :=
            norm_evalTsum_sub_le_of_hasIntegralCoeffs (fun m => (hσ.1 m).1) (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hE'.1 ha0D) ha0D
        _ ≤ displacement (fun m => map i (δ' m)) := norm_evalTsum_sub_le_displacement hE'.1 ha0D
        _ = displacement δ' := displacement_map hi δ'
        _ ≤ ρ := hδ'ρ
    · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (δ' m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) (τ m)
      rw [show (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) = fun a => map (g : Q →+* Q)
          (map (g.symm : Q →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ' m)) (σ a)))) from funext fun a => by
        rw [hmg, hD' a]]
      exact (hDeq m).symm

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end ConjugateDeckPair

section TangentModelMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

theorem exists_tangentModelData_map {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] [NormedField Q] [IsUltrametricDist Q] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
    (S : TangentModelData p η t j) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    ∃ (A : Algebra k Q) (η' : @AlgHom k K Q _ _ _ _ A) (S' : @TangentModelData k K Q _ _ _ _ A p η' n t j),
      @IsLargeValuedField k Q _ _ A ∧ (∀ g, η' g = i (η g)) ∧ (∀ c : k, @algebraMap k Q _ _ A c = i (algebraMap k P c)) ∧
      S'.M = S.M ∧ ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h) := by
  classical
  let A : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have hA : ∀ c : k, algebraMap k Q c = i (algebraMap k P c) := fun c => rfl
  let iA : P →ₐ[k] Q := { i with commutes' := fun c => rfl }
  have hiA : ∀ x, iA x = i x := fun x => rfl
  let η' : K →ₐ[k] Q := iA.comp η
  have hcomm : ∀ c : k, MvPowerSeries.map i (algebraMap k (MvPowerSeries (Fin n) P) c) =
      algebraMap k (MvPowerSeries (Fin n) Q) c := by
    intro c
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
    rfl
  let Φ' : S.M →ₐ[k] MvPowerSeries (Fin n) Q :=
    { (MvPowerSeries.map i).comp S.Φ.toRingHom with
      commutes' := fun c => by
        show MvPowerSeries.map i (S.Φ (algebraMap k S.M c)) = _
        rw [S.Φ.commutes]
        exact hcomm c }
  have hΦ' : ∀ h, Φ' h = MvPowerSeries.map i (S.Φ h) := fun h => rfl
  have hinj : Function.Injective i := i.injective
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η'.comp S.M.val) Φ' := by
    refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
    · rw [hΦ', MvPowerSeries.constantCoeff_map, S.vc.const h]
      rfl
    · rw [hΦ', MvPowerSeries.coeff_map, hi]
      have := S.vc.contr h I
      simpa [η', hiA, hi] using this
    · obtain ⟨r, h, a, ha, hco⟩ := S.vc.gen N m c hc
      refine ⟨r, h, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
      · have := ha s
        simpa [η', hiA, hi] using this
      · have e1 := hco I hI
        have e2 : coeff I (∑ s, i (a s) • Φ' (h s)) = i (coeff I (∑ s, a s • S.Φ (h s))) := by
          simp [hΦ', map_sum, MvPowerSeries.coeff_map]
        rw [e2, e1, ← MvPowerSeries.map_X (f := i), MvPowerSeries.coeff_map]
  let S' : TangentModelData p η' t j :=
    { M := S.M, a := S.a, pow_mem := S.pow_mem, base_mem := S.base_mem, Φ := Φ', vc := hvc
      base := fun m I hI => by
        rw [hΦ', MvPowerSeries.coeff_map] at hI
        exact S.base m I (fun h0 => hI (by rw [h0, map_zero])) }
  refine ⟨A, η', S', ?_, fun g => rfl, hA, rfl, ?_⟩
  · refine ⟨hac, hsph, honto, fun c hc => ?_, ?_⟩
    · rw [hA, hi]; exact hP.triv c hc
    · obtain ⟨SP, hSP, hG⟩ := hP.unc
      refine ⟨i '' SP, fun hc => hSP (Set.countable_of_injective_of_countable_image hinj.injOn hc),
        fun G hG0 => ?_⟩
      let e : SP ≃ (i '' SP) := Equiv.Set.image i SP hinj
      set G' := MvPolynomial.rename e.symm G with hG'
      have hGG : G = MvPolynomial.rename e G' := by
        rw [hG', MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id_apply]
      have hG'0 : G' ≠ 0 := by
        intro h0; apply hG0; rw [hGG, h0, map_zero]
      have hval : ((Subtype.val : (i '' SP) → Q) ∘ e) = fun x : SP => iA (x : P) := by
        funext x; rfl
      rw [hGG, MvPolynomial.aeval_rename, hval, ← MvPolynomial.comp_aeval_apply, hiA, hi]
      exact hG G' hG'0
  · intro h h' hh
    have : h' = h := Subtype.ext hh
    subst this
    rfl

end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end TangentModelMap

open MvPowerSeries Set
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

theorem PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

theorem deckTransformProperties_of_existsDeckOfSameBlockGeneric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) (hAF : HasAnalyticFramesOfBaseChange k p) (hEx : ExistsDeckOfSameBlockGeneric k p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) : DeckTransformations.DeckTransformPropertiesAtAllLevels k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hsj Y hsF heF hkap
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hsep : IsSeparatingBasis k t := by
    unfold IsSeparatingBasis IsPBasis; rw [ringExpChar.eq K p]; exact hfr.sep
  have hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := IsometryResidueCardinal.cardLtResidueField_range Y
  have hPb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  haveI : CompleteSpace P := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete hPb.sph
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hPb
  have honto := hPb.onto
  obtain ⟨hHom, hJ, -, hG⟩ := hFiberNormHomogeneity K P v G η hfr.vff hfr.thick hv hsm n t j hj Y.S hPb hsep
  have hE : ExistsDeckAtOrigin Y.S hj := hEx K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap
  let E0 : BigIsometricExtension k P := { Q := P, big := hPb, i := AlgHom.id k P, iso := fun _ => rfl }
  have hA : HasAnalyticFrames Y.S hj := hAF K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap E0 Y.S ⟨rfl, fun h h' hh => by
    have : h' = h := Subtype.ext hh
    subst this; ext I; simp [coeff_map, E0]⟩
  have hsph := hPb.sph
  refine ⟨fun a a' hs => existsUnique_isDeckTransformation_of_sameBlock honto hHom hG hE hJ hs,
    fun δ hδ a ha => sameBlock_of_isDeckTransformation honto (hasPointwiseOrthonormalFrames_of_hasAnalyticFrames hA) hδ ha,
    fun δ δ' h1 h2 => isDeckTransformation_comp h1 h2,
    fun δ hδ => displacement_lt_one honto hA hE hJ hδ,
    fun ρ hρ => finite_isDeckTransformation_of_displacement_le honto hFZ hA hE hJ hρ, fun ρ => ?_, fun E S' hbc => ?_⟩
  · intro Q _ _ algQ i hQ hi a ha
    have hacQ := hQ.ac
    have hsphQ := hQ.sph
    have hontoQ := hQ.onto
    haveI : CompleteSpace Q := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete hsphQ
    haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hQ
    clear hQ
    obtain ⟨A, η', S'', hB'', hη', -, hM, hΦ⟩ := exists_tangentModelData_map Y.S hPb hacQ hsphQ hontoQ i hi
    clear algQ
    letI := A
    have hsQ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η') := by
      have h := IsometryResidueCardinal.cardLtResidueField_image_of_isometry i hi hsm
      have he : Set.range η' = i '' Set.range η := by
        ext y; simp only [Set.mem_range, Set.mem_image, hη']
        exact ⟨fun ⟨g, hg⟩ => ⟨η g, ⟨g, rfl⟩, hg⟩, fun ⟨_, ⟨g, rfl⟩, hg⟩ => ⟨g, hg⟩⟩
      rw [he]; exact h
    obtain ⟨hHom'', -, -, hG''⟩ := hFiberNormHomogeneity K Q v G η' hfr.vff hfr.thick (fun g => by rw [hη', hi, hv]) hsQ n t j hj S''
      hB'' hsep
    exact exists_ringEquiv_isConjugatePair_decks hi hM hΦ honto hsph hontoQ hA hE hPb.ac hFZ hJ hHom'' hG'' ρ ha
  · haveI : CompleteSpace E.Q := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete E.big.sph
    haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField E.big
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    obtain ⟨hHom', -, -, hG'⟩ := hFiberNormHomogeneity K E.Q v G (E.i.comp η) hfr.vff hfr.thick
      (fun g => by rw [AlgHom.comp_apply, E.iso, hv]) (IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η E.i E.iso hsm) n t j hj S' E.big hsep
    exact isDeckTransformation_map_iff_and_sameBlock_iff hi hbc.1 hbc.2 honto hsph E.big.onto hA hE hPb.ac hFZ hJ hHom' hG'

end Desingularization.LogResolution.AnalyticFrames
