module

public import Desingularization.LogResolution.AdditivePolynomials.DeckTransport

@[expose] public section

section DeckTransformationExistence

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

def ExistsDeckAtOrigin (S : TangentModelData p ι t j) (hj : j ≤ n) : Prop :=
  ∀ z : Fin j → P, SameBlock S hj 0 z → ∃ δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀ ∧
    (∀ m, constantCoeff (δ₀ m) = z m ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) ≤ ‖z‖) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (baseMap S hj m) = baseMap S hj m) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ₀ m)

def PolydiscPointsGeneric (S : TangentModelData p ι t j) : Prop :=
  ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

theorem exists_isDeckTransformation_of_sameBlock (hHom : IsometriesTransitiveOnBlocks S hj) (hG : PolydiscPointsGeneric S) (hE : ExistsDeckAtOrigin S hj) {a a' : Fin j → P}
    (hsb : SameBlock S hj a a') : ∃ δ, IsDeckTransformation S hj δ ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) := by
  have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := hsb.1.1
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  obtain ⟨at', hat⟩ : ∃ at' : Fin n → P, ∀ i, at' i = if hi : (i : ℕ) < j then a ⟨i, hi⟩ else 0 :=
    ⟨_, fun i => rfl⟩
  have hat1 : ∀ i, ‖at' i‖ < 1 := fun i => by
    rw [hat i]; split_ifs
    · exact ha _
    · simp
  obtain ⟨g, hgG, hgh⟩ := hG at' hat1
  have hg : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hgG
  obtain ⟨τ, hτ, hτ0, hτβ, hbl⟩ := hHom g at' hg hat1 hgh
  have hTr : ∀ x, transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) := fun x => rfl
  have hT0 : transport g τ 0 = a := by
    funext m
    rw [hTr]; simp only [Pi.zero_apply, map_zero]
    rw [show (fun _ : Fin j => (0 : P)) = 0 from rfl, evalTsum_zero_eq_constantCoeff, hτ0, hat, dif_pos (by simp)]; rfl
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hσT : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (σ i)) = fun i => g (x i) := by
    intro x hx; funext i
    rw [hTr, ← evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hσ.1 i).1.hasBoundedCoeffs, hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  set pre : (Fin j → P) → Fin j → P := fun y i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)) with hpre
  have hpreD : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (pre y) := fun y hy i => by
    have h1 := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hσ hy i
    rw [hpre]; simp only
    have : ‖g (g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)))‖ = ‖g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i))‖ := hg _
    rw [g.apply_symm_apply] at this; rw [← this]; exact h1
  have hTpre : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → transport g τ (pre y) = y := by
    intro y hy; funext m
    rw [hTr]; simp only [hpre, g.apply_symm_apply]
    rw [← evalTsum_comp hσ hy (hτ.1 m).1.hasBoundedCoeffs, hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  set z := pre a' with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := hpreD a' ha'
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hsz : SameBlock S hj 0 z := by
    rw [sameBlock_transport_iff hg hτ hτβ hbl h0D hzD, hT0, hz, hTpre a' ha']; exact hsb
  obtain ⟨δ₀, hδ₀, hδ₀c, hδ₀β, hδ₀s⟩ := hE z hsz
  set gd : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => map (g : P →+* P) (δ₀ i) with hgd
  have hgdA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism gd := isPolydiscAutomorphism_map (g : P →+* P) hg hδ₀
  set δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp gd (τ m)) with hδ
  have hδA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ := isPolydiscAutomorphism_comp hσ (isPolydiscAutomorphism_comp hgdA hτ)
  have key : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (δ m)) = transport g τ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (δ₀ m) := by
    intro x hx; funext m
    rw [hδ]; simp only
    rw [evalTsum_comp hσ (inOpenUnitPolydisc_transport hg hτ hx) (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.hasBoundedCoeffs), hσT x hx,
      evalTsum_comp hgdA (inOpenUnitPolydisc_comp hg hx) (hτ.1 m).1.hasBoundedCoeffs, hTr]
    congr 1; funext i
    rw [hgd]; exact evalTsum_map_of_hasBoundedCoeffs hg hx (hδ₀.1 i).1.hasBoundedCoeffs
  have hδβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m := by
    intro m
    rw [hδ, ← comp_comp_of_hasBoundedCoeffs hσ (isPolydiscAutomorphism_comp hgdA hτ) (hasBoundedCoeffs_baseMap m), ← comp_comp_of_hasBoundedCoeffs hgdA hτ (hasBoundedCoeffs_baseMap m), hτβ,
      hgd, comp_map (g : P →+* P) hg hδ₀ (hasBoundedCoeffs_baseMap m), hδ₀β, ← hτβ, comp_comp_of_hasBoundedCoeffs hσ hτ (hasBoundedCoeffs_baseMap m),
      funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  have hδs : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → SameBlock S hj y fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (δ m) := by
    intro y hy
    have hx := hpreD y hy
    have e := key (pre y) hx
    rw [hTpre y hy] at e
    have := (sameBlock_transport_iff hg hτ hτβ hbl hx (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ₀ hx)).1 (hδ₀s _ hx)
    rw [hTpre y hy] at this
    rw [e]; exact this
  refine ⟨δ, isDeckTransformation_of_sameBlock honto hδA hδβ hδs, ?_⟩
  have e := key 0 h0D
  rw [hT0] at e
  rw [e]
  have : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ₀ m)) = z := funext fun m => by rw [evalTsum_zero_eq_constantCoeff, (hδ₀c m).1]
  rw [this, hz, hTpre a' ha']

theorem existsUnique_isDeckTransformation_of_sameBlock (hHom : IsometriesTransitiveOnBlocks S hj) (hG : PolydiscPointsGeneric S) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {a a' : Fin j → P} (hsb : SameBlock S hj a a') :
    ∃! δ, IsDeckTransformation S hj δ ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) := by
  obtain ⟨δ, hδ, he⟩ := exists_isDeckTransformation_of_sameBlock honto hHom hG hE hsb
  refine ⟨δ, ⟨hδ, he⟩, fun δ' ⟨hδ', he'⟩ => ?_⟩
  refine eq_of_evalTsum_eq_of_comp_eq (fun m => hasBoundedCoeffs_baseMap m) hJ hδ'.1 hδ.1 (fun m => by rw [hδ'.2.1, hδ.2.1]) hsb.1.1
    (fun m => ?_)
  have := congr_fun (he'.symm.trans he) m
  exact this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckTransformationExistence

section DeckDisplacementBound

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

lemma isDeckTransformation_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) (hδ' : IsDeckTransformation S hj δ') :
    IsDeckTransformation S hj fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m) := by
  refine ⟨isPolydiscAutomorphism_comp hδ.1 hδ'.1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [← comp_comp_of_hasBoundedCoeffs hδ.1 hδ'.1 (hasBoundedCoeffs_baseMap m), hδ'.2.1, hδ.2.1]
  · have e : (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m)) (c s)) = fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s)) :=
      funext fun s => (comp_comp_of_hasBoundedCoeffs hδ.1 hδ'.1 (hc s)).symm
    rw [e, hδ.2.2 r _ h fun s => hasBoundedCoeffs_comp hδ'.1 (hc s), hδ'.2.2 r c h hc]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

lemma supNorm_sub_X_le_norm_evalTsum_zero (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) :
    ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)‖ := by
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE _ (sameBlock_of_isDeckTransformation honto (hasPointwiseOrthonormalFrames_of_hasAnalyticFrames hA) hδ h0D)
  have hd₀ := isDeckTransformation_of_sameBlock honto hδ₀ hβ hs
  have e : δ₀ = δ := eq_of_evalTsum_eq_of_comp_eq (fun m => hasBoundedCoeffs_baseMap m) hJ hd₀.1 hδ.1 (fun m => by rw [hβ, hδ.2.1]) h0D
    (fun m => by rw [evalTsum_zero_eq_constantCoeff, (hc m).1])
  intro m
  have := (hc m).2
  rw [e] at this
  exact this

lemma displacement_le_norm_evalTsum_zero (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) : displacement δ ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)‖ :=
  Real.iSup_le (supNorm_sub_X_le_norm_evalTsum_zero honto hA hE hJ hδ) (norm_nonneg _)

lemma displacement_lt_one (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) : displacement δ < 1 := by
  refine (displacement_le_norm_evalTsum_zero honto hA hE hJ hδ).trans_lt ?_
  rw [pi_norm_lt_iff zero_lt_one]
  intro m
  rw [evalTsum_zero_eq_constantCoeff]
  exact (hδ.1.1 m).2

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma norm_constantCoeff_le_displacement {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    ‖constantCoeff (δ m)‖ ≤ displacement δ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have h1 : ‖constantCoeff (δ m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
    simpa using this
  unfold displacement
  exact h1.trans (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m)

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckDisplacementBound

section DeckFiniteness

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

noncomputable def rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I g * lam ^ I.degree

lemma coeff_rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (rescale lam g) = coeff I g * lam ^ I.degree := rfl

lemma evalTsum_rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (rescale lam g) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => lam * a m) g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1
  funext I
  rw [coeff_rescale, monomialEval_const_mul]
  ring

lemma formalPartialDeriv_rescale (lam : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescale lam g) = C lam * rescale lam (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g) := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_rescale, coeff_C_mul, coeff_rescale, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_add,
    Finsupp.degree_single, pow_succ]
  ring

lemma evalTsum_C_mul (a : Fin j → P) (c : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum a (C c * g) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_left]
  congr 1
  funext I
  rw [coeff_C_mul]
  ring

lemma formalPartialDeriv_sub_C (m : Fin j) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (g - C c) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_sub, coeff_C, if_neg, sub_zero]
  intro h
  have := congrArg (fun F => F m) h
  simp at this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma det_formalPartialDeriv_eq_evalTsum_jacobian {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i))).det = Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun i m => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβb i) m⟩
  have e3 : (((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) M.det) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
    rw [RingHom.map_det]; rfl
  have e4 : ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom y hy : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* P) M.det) =
      (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i))).det := by
    rw [RingHom.map_det]; rfl
  rw [← e4, ← e3]; rfl

theorem finite_isDeckTransformation_of_displacement_le (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {ρ : ℝ} (hρ : ρ < 1) : {δ | IsDeckTransformation S hj δ ∧ displacement δ ≤ ρ}.Finite := by
  set β := baseMap S hj with hβdef
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => hasBoundedCoeffs_baseMap m
  set r := max ρ (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hρ (by norm_num)
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; linarith
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => rescale lam (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) with hf
  have hbd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i))) :=
    fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hrestr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i) := by
    intro i ε hε
    set M := Desingularization.NonarchimedeanAnalysis.supNorm (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    have hM := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β i - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β i)))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_setOf_eq] at hI ⊢
    by_contra hdeg
    push_neg at hdeg
    have h1 : ‖coeff I (f i)‖ ≤ M * r ^ I.degree := by
      rw [hf, coeff_rescale, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbd i) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le) (pow_nonneg hr0.le _)
        (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have hc : 0 < r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hjac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun i m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i))))‖ := by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => lam * a m := fun m => by
      rw [norm_mul, hlam]; exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P P) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)))) =
        lam • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => lam * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply, hf, formalPartialDeriv_rescale, evalTsum_C_mul, evalTsum_rescale, formalPartialDeriv_sub_C]
    rw [e, Matrix.det_smul, det_formalPartialDeriv_eq_evalTsum_jacobian hβb hy, norm_mul, norm_pow, hlam, Fintype.card_fin,
      norm_evalTsum_of_hasConstantNorm hJ hy]
  have hZ := (hFZ P P j f _ hc hrestr hjac).1
  set F : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Fin j → P := fun δ m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m) / lam with hF
  refine Set.Finite.of_finite_image (f := F) (hZ.subset ?_) ?_
  · rintro _ ⟨δ, ⟨hδ, hδρ⟩, rfl⟩
    refine ⟨fun m => ?_, fun i => ?_⟩
    · rw [hF]
      simp only
      rw [norm_div, hlam, div_le_one hr0, evalTsum_zero_eq_constantCoeff]
      exact (norm_constantCoeff_le_displacement hδ.1 m).trans (hδρ.trans (le_max_left _ _))
    · simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply, hf, evalTsum_rescale]
      have e : (fun m => lam * F δ m) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m) := funext fun m => by
        rw [hF]; simp only; field_simp
      rw [e]
      have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
      have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m) := inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ.1 h0D
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hyD (hβb i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
        ← evalTsum_comp hδ.1 h0D (hβb i), hδ.2.1 i, sub_self]
  · intro δ hδ δ' hδ' he
    have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
    refine eq_of_evalTsum_eq_of_comp_eq hβb hJ hδ.1.1 hδ'.1.1 (fun m => by rw [hδ.1.2.1, hδ'.1.2.1]) h0D
      (fun m => ?_)
    have := congr_fun he m
    simp only [hF] at this
    exact (div_left_inj' hlam0).1 this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckFiniteness
