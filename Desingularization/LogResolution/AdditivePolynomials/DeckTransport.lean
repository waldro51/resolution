module

public import Desingularization.LogResolution.AdditivePolynomials.BlockNormTensorNorm

@[expose] public section

section PointwiseOrthonormalFrame

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

structure IsPointwiseOrthonormalFrame (S : TangentModelData p ι t j) (hj : j ≤ n) {r : ℕ} (h : Fin r → S.M) {r' : ℕ}
    (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Prop where
  bA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)
  bB : ∀ l a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (B l a)
  id : ∀ l, S.Φ (h l) = ∑ a, baseToAll hj (B l a) * ∑ l', baseToAll hj (A a l') * S.Φ (h l')
  on : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (c : Fin r' → P) (ρ : ℝ), 0 ≤ ρ →
    (blockNorm S hj a₀ (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (A a l)) h ≤ ρ ↔ ∀ a, ‖c a‖ ≤ ρ)

lemma exists_isPointwiseOrthonormalFrame (hA : HasAnalyticFrames S hj) {r : ℕ} (h : Fin r → S.M) :
    ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      IsPointwiseOrthonormalFrame S hj h A B := by
  obtain ⟨r', A, B, hb, hid, hon⟩ := hA r h
  exact ⟨r', A, B, ⟨fun a l => (hb a l).1, fun l a => (hb a l).2, hid, hon⟩⟩

def HasPointwiseOrthonormalFrames (S : TangentModelData p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (r : ℕ) (h : Fin r → S.M), ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), IsPointwiseOrthonormalFrame S hj h A B

lemma hasPointwiseOrthonormalFrames_of_hasAnalyticFrames (hA : HasAnalyticFrames S hj) : HasPointwiseOrthonormalFrames S hj := fun _ h => exists_isPointwiseOrthonormalFrame hA h

noncomputable def tupleOfFrameCoords {r r' : ℕ} (g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun l => ∑ a, g a * A a l

lemma hasBoundedCoeffs_tupleOfFrameCoords {r r' : ℕ} {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) (hA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)) (l : Fin r) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (tupleOfFrameCoords g A l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg a) (hA a l)

lemma liftCombination_sub {r : ℕ} (f g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    liftCombination S hj (fun l => f l - g l) h = liftCombination S hj f h - liftCombination S hj g h := by
  simp only [liftCombination, baseToAll_sub, sub_mul, Finset.sum_sub_distrib]

lemma liftCombination_sum_mul {q r : ℕ} (u : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (R : Fin q → Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    liftCombination S hj (fun l => ∑ a, u a * R a l) h = ∑ a, baseToAll hj (u a) * liftCombination S hj (R a) h := by
  simp only [liftCombination, baseToAll_sum, baseToAll_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma sum_mul_tupleOfFrameCoords {q r r' : ℕ} (u : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T : Fin q → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    (fun l => ∑ a, u a * tupleOfFrameCoords (T a) A l) = tupleOfFrameCoords (fun b => ∑ a, u a * T a b) A := by
  funext l
  simp only [tupleOfFrameCoords, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma liftCombination_eq_tupleOfFrameCoords {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    liftCombination S hj f h = liftCombination S hj (tupleOfFrameCoords (fun a => ∑ l, f l * B l a) A) h := by
  have e1 : liftCombination S hj (tupleOfFrameCoords (fun a => ∑ l, f l * B l a) A) h =
      ∑ a, baseToAll hj (∑ l, f l * B l a) * liftCombination S hj (A a) h := liftCombination_sum_mul _ _ h
  have e2 : liftCombination S hj f h = ∑ l, baseToAll hj (f l) * ∑ a, baseToAll hj (B l a) * liftCombination S hj (A a) h :=
    Finset.sum_congr rfl fun l _ => by rw [hF.id l]; rfl
  rw [e1, e2]
  simp only [baseToAll_sum, baseToAll_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma blockNorm_tupleOfFrameCoords_le_iff {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    blockNorm S hj x (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords g A l)) h ≤ ρ ↔ ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (g a)‖ ≤ ρ := by
  have e : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords g A l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.evalTsum x (g a) * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l) := by
    funext l
    rw [tupleOfFrameCoords, evalTsum_sum hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg a) (hF.bA a l)]
    exact Finset.sum_congr rfl fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hg a) (hF.bA a l)
  rw [e]; exact hF.on x hx _ ρ hρ

lemma tensorNorm_tupleOfFrameCoords_le {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hgρ : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (g a) ≤ ρ) :
    tensorNorm S hj (tupleOfFrameCoords g A) h ≤ ρ :=
  tensorNorm_le_of_blockNorm_le honto (hasBoundedCoeffs_tupleOfFrameCoords hg hF.bA) h fun x hx =>
    (blockNorm_tupleOfFrameCoords_le_iff hF hg hx hρ).2 fun a => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hg a)).trans (hgρ a)

lemma supNorm_le_tensorNorm_tupleOfFrameCoords {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) (a : Fin r') : Desingularization.NonarchimedeanAnalysis.supNorm (g a) ≤ tensorNorm S hj (tupleOfFrameCoords g A) h := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨x, hx, hgt⟩ := exists_supNorm_sub_lt_norm_evalTsum honto (hg a) hε
  have h1 := (blockNorm_tupleOfFrameCoords_le_iff hF hg hx (blockNorm_nonneg x _ h)).1 le_rfl a
  have h2 := blockNorm_evalTsum_le_tensorNorm (S := S) (hj := hj) hx (hasBoundedCoeffs_tupleOfFrameCoords hg hF.bA) h
  linarith

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end PointwiseOrthonormalFrame

section DeckTransformationBlock

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

lemma hasBoundedCoeffs_baseMap (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap S _) 0

lemma exists_inverse_isDeckTransformation {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) :
    ∃ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsDeckTransformation S hj σ' ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (σ' m) = X m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (δ m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  refine ⟨σ', ⟨hσ, fun m => ?_, fun r c h hc => ?_⟩, h1, h2⟩
  · conv_lhs => rw [← hδ.2.1 m]
    rw [comp_comp_of_hasBoundedCoeffs hσ hδ.1 (hasBoundedCoeffs_baseMap m), funext h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  · have := hδ.2.2 r (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (c s)) h (fun s => hasBoundedCoeffs_comp hσ (hc s))
    rw [← this]; congr 1; funext s; rw [comp_comp_of_hasBoundedCoeffs hδ.1 hσ (hc s), funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

lemma liftCombination_comp_congr {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {f g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) (hg : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g l)) {h : Fin r → S.M} (hfg : liftCombination S hj f h = liftCombination S hj g h) :
    liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (f l)) h = liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g l)) h := by
  have h0 : liftCombination S hj (fun l => f l - g l) h = 0 := by rw [liftCombination_sub, hfg, sub_self]
  have hb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l - g l) := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hf l) (hg l)
  have w := hδ.2.2 r (fun l => f l - g l) h hb
  rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at w
  have hz := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_liftCombination (hj := hj) (fun l => hasBoundedCoeffs_comp hδ.1 (hb l)) h) w
  have e : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (f l - g l)) = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (f l) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g l) :=
    funext fun l => comp_sub_of_hasBoundedCoeffs hδ.1 (hf l) (hg l)
  rw [e, liftCombination_sub, sub_eq_zero] at hz
  exact hz

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

lemma blockNorm_le_of_isDeckTransformation (hA : HasPointwiseOrthonormalFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockNorm S hj x c h ≤ blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m)) c h := by
  obtain ⟨r', A, B, hF⟩ := hA r h
  set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ.1 hx
  set γ : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a => ∑ l, C (c l) * B l a with hγdef
  have hγ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (γ a) := fun a =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hF.bB l a)
  set T : Fin r' → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a b => ∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b with hTdef
  have hT : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T a b) := fun a b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  have hTle : ∀ a b, Desingularization.NonarchimedeanAnalysis.supNorm (T a b) ≤ 1 := by
    intro a b
    have h1 := supNorm_le_tensorNorm_tupleOfFrameCoords honto hF (g := T a) (fun b => hT a b) b
    have h2 : tensorNorm S hj (tupleOfFrameCoords (T a) A) h = tensorNorm S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h := by
      rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, ← liftCombination_eq_tupleOfFrameCoords hF]
    have h3 := hδ.2.2 r (A a) h (fun l => hF.bA a l)
    have h4 : tensorNorm S hj (A a) h ≤ 1 := by
      have e : A a = tupleOfFrameCoords (fun b => if b = a then 1 else 0) A := by
        funext l; simp [tupleOfFrameCoords]
      rw [e]
      refine tensorNorm_tupleOfFrameCoords_le honto hF (fun b => ?_) zero_le_one fun b => ?_
      · split_ifs
        · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
        · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
      · split_ifs
        · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
        · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_le_one
    rw [h2, h3] at h1; linarith
  set G : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun b => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a) * T a b with hGdef
  have hG : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G b) := fun b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b)
  have e1 : liftCombination S hj (fun l => C (c l)) h = liftCombination S hj (tupleOfFrameCoords γ A) h := liftCombination_eq_tupleOfFrameCoords hF _
  have key : liftCombination S hj (fun l => C (c l)) h = liftCombination S hj (tupleOfFrameCoords G A) h := by
    have e2 := liftCombination_comp_congr hδ (f := fun l => C (c l)) (g := tupleOfFrameCoords γ A) (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      (hasBoundedCoeffs_tupleOfFrameCoords hγ hF.bA) e1
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C] at e2
    rw [e2]
    have e3 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (tupleOfFrameCoords γ A l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) := by
      funext l
      rw [tupleOfFrameCoords, comp_sum_of_hasBoundedCoeffs hδ.1 _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hγ a) (hF.bA a l)]
      exact Finset.sum_congr rfl fun a _ => comp_mul_of_hasBoundedCoeffs hδ.1 (hγ a) (hF.bA a l)
    have e4 : ∀ a, liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h = liftCombination S hj (tupleOfFrameCoords (T a) A) h := fun a =>
      liftCombination_eq_tupleOfFrameCoords hF _
    rw [e3, liftCombination_sum_mul]
    calc ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a)) * liftCombination S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h
        = ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a)) * liftCombination S hj (tupleOfFrameCoords (T a) A) h :=
          Finset.sum_congr rfl fun a _ => by rw [e4 a]
      _ = liftCombination S hj (fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (γ a) * tupleOfFrameCoords (T a) A l) h := (liftCombination_sum_mul _ _ h).symm
      _ = liftCombination S hj (tupleOfFrameCoords G A) h := by rw [sum_mul_tupleOfFrameCoords]
  have hbx : blockNorm S hj x c h = blockNorm S hj x (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords G A l)) h := by
    rw [blockNorm_evalTsum_C, blockNorm_evalTsum_eq_supNorm_fiberAt hx (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), key,
      blockNorm_evalTsum_eq_supNorm_fiberAt hx (hasBoundedCoeffs_tupleOfFrameCoords hG hF.bA)]
  have hby : blockNorm S hj y c h = blockNorm S hj y (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum y (tupleOfFrameCoords γ A l)) h := by
    rw [blockNorm_evalTsum_C, blockNorm_evalTsum_eq_supNorm_fiberAt hyD (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), e1,
      blockNorm_evalTsum_eq_supNorm_fiberAt hyD (hasBoundedCoeffs_tupleOfFrameCoords hγ hF.bA)]
  have hρ := blockNorm_nonneg (S := S) (hj := hj) y c h
  have hγy : ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (γ a)‖ ≤ blockNorm S hj y c h := by
    rw [hby]; exact (blockNorm_tupleOfFrameCoords_le_iff hF hγ hyD (blockNorm_nonneg y _ h)).1 le_rfl
  rw [hbx]
  refine (blockNorm_tupleOfFrameCoords_le_iff hF hG hx hρ).2 fun b => ?_
  rw [hGdef, evalTsum_sum hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hasBoundedCoeffs_comp hδ.1 (hγ a)) (hT a b), evalTsum_comp hδ.1 hx (hγ a), norm_mul]
  have hTx : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (T a b)‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hT a b)).trans (hTle a b)
  calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (γ a)‖ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (T a b)‖ ≤ blockNorm S hj y c h * 1 :=
        mul_le_mul (hγy a) hTx (norm_nonneg _) hρ
    _ = _ := mul_one _

theorem sameBlock_of_isDeckTransformation (hA : HasPointwiseOrthonormalFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m) := by
  obtain ⟨σ', hσ, h1, h2⟩ := exists_inverse_isDeckTransformation hδ
  have hyD := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ.1 hx
  have hback : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ m)) (σ' m)) = x := by
    funext m; rw [← evalTsum_comp hδ.1 hx (hσ.1.1 m).1.hasBoundedCoeffs, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  refine ⟨⟨hx, hyD, fun m => ?_⟩, fun r c h => le_antisymm (blockNorm_le_of_isDeckTransformation honto hA hδ hx c h) ?_⟩
  · rw [← evalTsum_comp hδ.1 hx (hasBoundedCoeffs_baseMap m), hδ.2.1 m]
  · have := blockNorm_le_of_isDeckTransformation honto hA hσ hyD c h
    rwa [hback] at this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckTransformationBlock

section TranslationSubstitution

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [Field P] {j : ℕ}

lemma subst_injective_of_det_ne_zero (E : Fin j → MvPowerSeries (Fin j) P) (hE0 : ∀ m, constantCoeff (E m) = 0)
    (A : Matrix (Fin j) (Fin j) P) (hA : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hdet : A.det ≠ 0) {u u' : Fin j → MvPowerSeries (Fin j) P} (hu0 : ∀ m, constantCoeff (u m) = 0)
    (hu0' : ∀ m, constantCoeff (u' m) = 0) (heq : ∀ m, subst u (E m) = subst u' (E m)) : u = u' := by
  have hU : IsUnit A.det := Ne.isUnit hdet
  obtain ⟨G, hG0, hG1, hEG⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one E A A⁻¹ hE0 hA (Matrix.mul_nonsing_inv A hU)
  obtain ⟨H, hH0, -, hGH⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hU)
  have sE : HasSubst E := hasSubst_of_constantCoeff_zero hE0
  have sG : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have sH : HasSubst H := hasSubst_of_constantCoeff_zero hH0
  have su : HasSubst u := hasSubst_of_constantCoeff_zero hu0
  have su' : HasSubst u' := hasSubst_of_constantCoeff_zero hu0'
  have hEH : E = H := by
    funext m
    have e1 : E m = subst (fun i => subst H (G i)) (E m) := by
      rw [funext hGH]
      exact (congr_fun (subst_self (R := P)) (E m)).symm
    rw [e1, ← subst_comp_subst_apply (R := P) sG sH, hEG m, subst_X (R := P) sH]
  have hinv : ∀ l, subst E (G l) = X l := fun l => by
    rw [hEH]
    exact hGH l
  funext l
  rw [← subst_X (R := P) su l, ← subst_X (R := P) su' l, ← hinv l,
    subst_comp_subst_apply (R := P) sE su, subst_comp_subst_apply (R := P) sE su', funext heq]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma formalPartialDeriv_C (l : Fin j) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h
  have := congrArg (fun F => F l) h
  simp at this

lemma formalPartialDeriv_X (l c : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (X c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if l = c then 1 else 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_X]
  by_cases hlc : l = c
  · subst hlc
    rw [if_pos rfl, coeff_one]
    by_cases hK : K = 0
    · subst hK
      simp
    · rw [if_neg, if_neg hK, mul_zero]
      intro h
      apply hK
      simpa using h
  · rw [if_neg hlc, map_zero, if_neg, mul_zero]
    intro h
    have := congrArg (fun F => F l) h
    simp [Finsupp.single_apply, Ne.symm hlc] at this

lemma isPolydiscAutomorphism_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr) ?_
  have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    congr 1
    ext m l
    simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X, map_one, norm_one]

lemma constantCoeff_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  rw [← evalTsum_zero_eq_constantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha (fun m => by simp) hf]
  simp

lemma eq_of_constantCoeff_eq_of_comp_eq {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ')
    (hc : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m)) :
    δ = δ' := by
  set b : Fin j → P := fun m => constantCoeff (δ m) with hb
  have hbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := fun m => (hδ.1 m).2
  have hR := isPolydiscAutomorphism_translateSubst hbD
  set u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => δ m - C (b m) with hu
  set u' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => δ' m - C (b m) with hu'
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by simp [hu, hb]
  have hu0' : ∀ m, constantCoeff (u' m) = 0 := fun m => by simp [hu', hb, hc]
  have huA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism u := by
    refine ⟨fun m => ⟨fun I => ?_, by rw [hu0, norm_zero]; exact zero_lt_one⟩, ?_⟩
    · rw [hu, map_sub, coeff_C]
      split_ifs with hI
      · subst hI
        simp [hb]
      · rw [sub_zero]
        exact (hδ.1 m).1 I
    · have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian u = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := by
        unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
        congr 1
        ext m l
        simp only [Matrix.of_apply, hu, sub_eq_add_neg, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add]
        rw [← map_neg, formalPartialDeriv_C, add_zero]
      rw [this]
      exact hδ.2
  have huA' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism u' := by
    refine ⟨fun m => ⟨fun I => ?_, by rw [hu0', norm_zero]; exact zero_lt_one⟩, ?_⟩
    · rw [hu', map_sub, coeff_C]
      split_ifs with hI
      · subst hI
        simp [hb, hc]
      · rw [sub_zero]
        exact (hδ'.1 m).1 I
    · have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian u' = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ' := by
        unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
        congr 1
        ext m l
        simp only [Matrix.of_apply, hu', sub_eq_add_neg, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add]
        rw [← map_neg, formalPartialDeriv_C, add_zero]
      rw [this]
      exact hδ'.2
  have hδu : ∀ (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism v → (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b m) = C (b m) + v m) := by
    intro v hv m
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, comp_add_of_hasBoundedCoeffs hv (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  have e1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m)) := fun m => by
    rw [comp_comp_of_hasBoundedCoeffs huA hR (hβb m)]
    congr 1
    funext i
    rw [hδu u huA i, hu]
    ring
  have e1' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp u' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m)) := fun m => by
    rw [comp_comp_of_hasBoundedCoeffs huA' hR (hβb m)]
    congr 1
    funext i
    rw [hδu u' huA' i, hu']
    ring
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m) -
    C (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m))) with hF
  have hF0 : ∀ m, constantCoeff (F m) = 0 := fun m => by simp [hF]
  have hRb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m)) := fun m => hasBoundedCoeffs_comp hR (hβb m)
  have hsubst : ∀ m, subst u (F m) = subst u' (F m) := by
    intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0', hF,
      comp_sub_of_hasBoundedCoeffs huA (hRb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _),
      comp_sub_of_hasBoundedCoeffs huA' (hRb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← e1, ← e1', hβ]
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hbD
  have hRA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr
  set A : Matrix (Fin j) (Fin j) P := Matrix.of fun m l => Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m)) with hAdef
  have hlin : ∀ m l, coeff (Finsupp.single l 1) (F m) = A m l := by
    intro m l
    have e2 : coeff (Finsupp.single l 1) (F m) =
        constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m))) := by
      rw [hF, map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
        ← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
      simp
    rw [e2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hRA h0 h1 (hβb m) l]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add, formalPartialDeriv_X, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [constantCoeff_comp_translateSubst hbD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβb m) l)]
    rfl
  have hdet : A.det = Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
    let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
      Matrix.of fun m l => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβb m) l⟩
    have e3 : (((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) M.det) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
      rw [RingHom.map_det]
      rfl
    have e4 : ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom b hbD : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* P) M.det) = A.det := by
      rw [RingHom.map_det]
      rfl
    rw [← e4, ← e3]
    rfl
  have hne : A.det ≠ 0 := by
    rw [hdet]
    intro h0'
    have := norm_evalTsum_of_hasConstantNorm hJ hbD
    rw [h0', norm_zero] at this
    exact hJ.1 (norm_eq_zero.1 this.symm)
  have huu := subst_injective_of_det_ne_zero F hF0 A hlin hne hu0 hu0' hsubst
  funext m
  have := congr_fun huu m
  simp only [hu, hu'] at this
  exact sub_left_inj.1 this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end TranslationSubstitution

section SeriesMapIsometry

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P] [IsUltrametricDist Q]
  {j : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma continuous_isometry : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous

lemma hasBoundedCoeffs_map {σ : Type} {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩

lemma supNorm_map {σ : Type} (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  funext I
  rw [coeff_map, hi]

lemma hasIntegralCoeffs_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i f) := fun I => by
  rw [coeff_map, hi]
  exact hf I

omit hi in
lemma monomialEval_map {σ : Type} (x : σ → P) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => i (x m)) I = i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I) := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, map_finsuppProd, map_pow]

omit hi in
lemma monomialSubst_map (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (τ m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, map_finsuppProd, map_pow]

variable [CompleteSpace P]

lemma evalTsum_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (x m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum x f) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx hf).map_tsum i (continuous_isometry i hi)]
  congr 1
  funext I
  rw [coeff_map, monomialEval_map, map_mul]

lemma comp_map {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) = map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst h h0 h1 hf J).map_tsum i (continuous_isometry i hi)]
  congr 1
  funext I
  rw [coeff_map, monomialSubst_map, coeff_map, map_mul]

omit hi [CompleteSpace P] in
lemma formalPartialDeriv_map (m : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i f) = map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]

omit hi [CompleteSpace P] in
lemma jacobian_map (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => map i (τ a)) = map i (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [formalPartialDeriv_map]

omit [CompleteSpace P] in
lemma isPolydiscAutomorphism_map {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism fun m => map i (τ m) :=
  ⟨fun m => ⟨hasIntegralCoeffs_map i hi (hτ.1 m).1, by rw [constantCoeff_map, hi]; exact (hτ.1 m).2⟩,
    by rw [jacobian_map, constantCoeff_map, hi]; exact hτ.2⟩

omit [CompleteSpace P] in
lemma hasConstantNorm_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) :=
  ⟨by rw [constantCoeff_map]; exact fun h => hf.1 ((map_eq_zero_iff i i.injective).1 h),
    fun I => by rw [coeff_map, constantCoeff_map, hi, hi]; exact hf.2 I⟩

end

lemma norm_apply_of_trivialOnGraded {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have e : g x = x + (g x - x) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (hg x hx)),
      max_eq_left (hg x hx).le]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem eq_of_evalTsum_eq_of_comp_eq {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m))
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (heq : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m)) : δ = δ' := by
  have hR := isPolydiscAutomorphism_translateSubst ha
  have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ' m) := by
    apply eq_of_constantCoeff_eq_of_comp_eq hβb hJ (isPolydiscAutomorphism_comp hR hδ) (isPolydiscAutomorphism_comp hR hδ')
    · intro m
      rw [constantCoeff_comp_translateSubst ha (hδ.1 m).1.hasBoundedCoeffs, constantCoeff_comp_translateSubst ha (hδ'.1 m).1.hasBoundedCoeffs, heq]
    · intro m
      rw [← comp_comp_of_hasBoundedCoeffs hR hδ (hβb m), ← comp_comp_of_hasBoundedCoeffs hR hδ' (hβb m), hβ]
  funext m
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ.1 m).1.hasBoundedCoeffs, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ'.1 m).1.hasBoundedCoeffs]
  exact congrArg _ (congr_fun e m)

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end SeriesMapIsometry

section DeckTransport

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

noncomputable def transport (g : P ≃ₐ[k] P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : Fin j → P) : Fin j → P :=
  fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m)

variable {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
  (hbl : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockNorm S hj a₀ c h)
include hg

omit [CompleteSpace P] in
lemma inOpenUnitPolydisc_comp {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (x i) := by
  intro m
  rw [hg]
  exact hx m

include hτ in
lemma inOpenUnitPolydisc_transport {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (transport g τ x) :=
  inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ (inOpenUnitPolydisc_comp hg hx)

lemma evalTsum_map_of_hasBoundedCoeffs {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (map (g : P →+* P) f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum x f) :=
  evalTsum_map (g : P →+* P) hg hx hf

include hτ hβ in
lemma evalTsum_transport_baseMap {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (baseMap S hj m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum x (baseMap S hj m)) := by
  have e : transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) := rfl
  rw [e, ← evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hasBoundedCoeffs_baseMap m), hβ m,
    evalTsum_map_of_hasBoundedCoeffs hg hx (hasBoundedCoeffs_baseMap m)]

include hτ hβ hbl in
lemma sameBlock_transport_iff {x y : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    SameBlock S hj x y ↔ SameBlock S hj (transport g τ x) (transport g τ y) := by
  have hgs : ∀ c : P, g (g.symm c) = c := fun c => g.apply_symm_apply c
  constructor
  · rintro ⟨⟨-, -, hp⟩, hb⟩
    refine ⟨⟨inOpenUnitPolydisc_transport hg hτ hx, inOpenUnitPolydisc_transport hg hτ hy, fun m => ?_⟩, fun r c h => ?_⟩
    · rw [evalTsum_transport_baseMap hg hτ hβ hx, evalTsum_transport_baseMap hg hτ hβ hy, hp]
    · have e1 := hbl x hx r (fun s => g.symm (c s)) h
      have e2 := hbl y hy r (fun s => g.symm (c s)) h
      simp only [hgs] at e1 e2
      have ex : transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) := rfl
      have ey : transport g τ y = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (y i)) (τ m) := rfl
      rw [ex, ey, e1, e2, hb]
  · rintro ⟨⟨-, -, hp⟩, hb⟩
    refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
    · have := hp m
      rw [evalTsum_transport_baseMap hg hτ hβ hx, evalTsum_transport_baseMap hg hτ hβ hy] at this
      exact g.injective this
    · have e1 := hbl x hx r c h
      have e2 := hbl y hy r c h
      rw [← e1, ← e2]
      exact hb r _ h

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckTransport
