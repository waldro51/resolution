module

public import Desingularization.LogResolution.OrthonormalFrames.RestrictionToFiber
public import Desingularization.LogResolution.IsometricExtensions.BaseVerticalExponents

@[expose] public section

section SubstMapFiberNorms

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {k : Type u} [Field k] {L Q : Type u} [Field L] [Algebra k L] [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {n j : ℕ}

def HasNormDetectingFibers (Φ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (j : ℕ) : Prop :=
  ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q,
    (∀ l, y l ∈ Submodule.span Q (Set.range fun h : L => restrictToFiber (j := j) (Φ h)) ∧ CoeffNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

noncomputable def substMapRingHom (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q →+* MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero hρ)).toRingHom.comp (map (g : Q →+* Q))

lemma substMapRingHom_apply (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) :
    substMapRingHom g ρ hρ f = subst ρ (map (g : Q →+* Q) f) := by
  rw [substMapRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

lemma substMapRingHom_smul (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (c : Q) (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) :
    substMapRingHom g ρ hρ (c • f) = g c • substMapRingHom g ρ hρ f := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, substMapRingHom_apply g ρ hρ (C c), map_C, subst_C]
  rfl

lemma substMapRingHom_C (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (c : Q) :
    substMapRingHom g ρ hρ (C c) = C (g c) := by
  rw [substMapRingHom_apply, map_C, subst_C]
  rfl

theorem hasNormDetectingFibers_of_subst_map (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (g : Q ≃ₐ[k] Q) (hg : IsIsometric g)
    (ρ ρ₂ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) (hρ : ∀ l, CoeffNormLeOne (ρ l) ∧ constantCoeff (ρ l) = 0)
    (hρ₂ : ∀ l, CoeffNormLeOne (ρ₂ l) ∧ constantCoeff (ρ₂ l) = 0)
    (h1 : ∀ h, restrictToFiber (j := j) (Φ' h) = subst ρ (map (g : Q →+* Q) (restrictToFiber (j := j) (Φ h))))
    (hinv : ∀ f, subst ρ₂ (map (g.symm : Q →+* Q) (subst ρ (map (g : Q →+* Q) f))) = f) :
    HasNormDetectingFibers Φ j → HasNormDetectingFibers Φ' j := by
  rintro ⟨y, hy, hind⟩
  have hρ0 : ∀ l, constantCoeff (ρ l) = 0 := fun l => (hρ l).2
  set Lg := substMapRingHom g ρ hρ0 with hLg
  refine ⟨fun l => Lg (y l), fun l => ⟨?_, ?_⟩, fun G I => ?_⟩
  · have key : ∀ x ∈ Submodule.span Q (Set.range fun h : L => restrictToFiber (j := j) (Φ h)),
        Lg x ∈ Submodule.span Q (Set.range fun h : L => restrictToFiber (j := j) (Φ' h)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        rw [hLg, substMapRingHom_apply, ← h1]
        exact Submodule.subset_span ⟨h, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
      | smul c x _ hx => rw [hLg, substMapRingHom_smul]; exact Submodule.smul_mem _ _ hx
    exact key _ (hy l).1
  · intro I
    show ‖coeff I (Lg (y l))‖ ≤ 1
    rw [hLg, substMapRingHom_apply]
    exact Desingularization.FiniteGeneration.SubstitutionOrder.norm_coeff_subst_le ρ (fun l => (hρ l).1) hρ0 (coeffNormLeOne_map g hg (hy l).2) I
  · set G' := MvPolynomial.map (g.symm : Q →+* Q) G
    obtain ⟨I'', hI''⟩ := hind G' I
    have hLa : Lg (MvPolynomial.aeval y G') = MvPolynomial.aeval (fun l => Lg (y l)) G := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map,
        MvPolynomial.aeval_def]
      congr 1
      ext c : 1
      simp only [RingHom.comp_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [hLg, substMapRingHom_C]
      simp
    have hback : MvPolynomial.aeval y G' =
        subst ρ₂ (map (g.symm : Q →+* Q) (MvPolynomial.aeval (fun l => Lg (y l)) G)) := by
      rw [← hLa, hLg, substMapRingHom_apply, hinv]
    rw [hback] at hI''
    obtain ⟨I', hI'⟩ := Desingularization.FiniteGeneration.SubstitutionOrder.exists_norm_coeff_subst_le ρ₂ (fun l => (hρ₂ l).1) (fun l => (hρ₂ l).2)
      (map (g.symm : Q →+* Q) (MvPolynomial.aeval (fun l => Lg (y l)) G)) I''
    refine ⟨I', ?_⟩
    have e1 : ‖G'.coeff I‖ = ‖G.coeff I‖ := by
      rw [MvPolynomial.coeff_map]; exact isIsometric_symm g hg _
    have e2 : ‖coeff I' (map (g.symm : Q →+* Q) (MvPolynomial.aeval (fun l => Lg (y l)) G))‖ =
        ‖coeff I' (MvPolynomial.aeval (fun l => Lg (y l)) G)‖ := by
      rw [coeff_map]; exact isIsometric_symm g hg _
    rw [← e1, ← e2]
    exact hI''.trans hI'

lemma subst_map_symm_subst_map_eq_self (g : Q ≃ₐ[k] Q) (ρ ρ₂ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (hρ₂ : ∀ l, constantCoeff (ρ₂ l) = 0)
    (hc : (fun l => subst ρ₂ (map (g.symm : Q →+* Q) (ρ l))) = fun l => (X l : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q))
    (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) :
    subst ρ₂ (map (g.symm : Q →+* Q) (subst ρ (map (g : Q →+* Q) f))) = f := by
  rw [map_subst (hasSubst_of_constantCoeff_zero hρ), map_symm_map,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun l => constantCoeff_map_eq_zero g.symm (hρ l))
      (hasSubst_of_constantCoeff_zero hρ₂), hc, subst_self, id]

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end SubstMapFiberNorms

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.GenericTaylorMap

section
variable {Q : Type u} [NormedField Q] {n j : ℕ}

def gluePoint (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else b ⟨m, not_lt.1 h⟩

lemma gluePoint_castLE (hj : j ≤ n) (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) (m : Fin j) :
    gluePoint a b (Fin.castLE hj m) = a m := by
  simp only [gluePoint, Fin.coe_castLE, m.2, dif_pos]

lemma gluePoint_apply_val (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : gluePoint a b l.1 = b l := by
  simp only [gluePoint, dif_neg (not_lt.2 l.2)]

lemma eq_gluePoint_castLE (hj : j ≤ n) (x : Fin n → Q) :
    x = gluePoint (fun m => x (Fin.castLE hj m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => x l.1) := by
  funext m
  by_cases h : (m : ℕ) < j
  · simp only [gluePoint, dif_pos h]; rfl
  · simp only [gluePoint, dif_neg h]

lemma norm_gluePoint_lt_one {a : Fin j → Q} {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (ha : ∀ m, ‖a m‖ < 1) (hb : ∀ l, ‖b l‖ < 1) (m : Fin n) :
    ‖gluePoint a b m‖ < 1 := by
  unfold gluePoint; split_ifs <;> simp_all

lemma monomialEval_mapDomain {σ τ : Type} (f : σ → τ) (x : τ → Q) (J : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x (Finsupp.mapDomain f J) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => x (f m)) J := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomialEval_gluePoint_combineExponents (hj : j ≤ n) (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gluePoint a b) (combineExponents hj J I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a J * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I := by
  rw [combineExponents, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, monomialEval_mapDomain, monomialEval_mapDomain]
  congr 1
  · congr 1; funext m; exact gluePoint_castLE hj a b m
  · congr 1; funext l; exact gluePoint_apply_val a b l

noncomputable def exponentSplitEquiv (hj : j ≤ n) : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ) ≃ (Fin n →₀ ℕ) where
  toFun p := combineExponents hj p.2 p.1
  invFun K := (verticalExponent j K, baseExponent hj K)
  left_inv p := by simp [verticalExponent_combineExponents, baseExponent_combineExponents]
  right_inv K := combineExponents_baseExponent_verticalExponent hj K

variable [IsUltrametricDist Q] [CompleteSpace Q]

theorem evalTsum_fiberAt (hj : j ≤ n) {a : Fin j → Q} {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (ha : ∀ m, ‖a m‖ < 1)
    (hb : ∀ l, ‖b l‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (DeckTransformations.restrictToFiberAt hj a f) = Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) f := by
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (norm_gluePoint_lt_one ha hb) hf
  set t : (Fin n →₀ ℕ) → Q := fun K => coeff K f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gluePoint a b) K with ht
  have hs' : Summable (t ∘ exponentSplitEquiv hj) := (Equiv.summable_iff (exponentSplitEquiv hj)).2 hs
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq (gluePoint a b), ← Equiv.tsum_eq (exponentSplitEquiv hj)]
  rw [show (∑' c, coeff (exponentSplitEquiv hj c) f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gluePoint a b) (exponentSplitEquiv hj c)) = ∑' c, (t ∘ exponentSplitEquiv hj) c from rfl,
    hs'.tsum_prod' fun I => hs'.comp_injective (Prod.mk_right_injective I)]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [show coeff I (DeckTransformations.restrictToFiberAt hj a f) = Desingularization.NonarchimedeanAnalysis.evalTsum a (DeckTransformations.fiberCoeff hj f I) from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_right]
  congr 1; funext J
  simp only [Function.comp_apply, ht, exponentSplitEquiv, Equiv.coe_fn_mk, monomialEval_gluePoint_combineExponents]
  rw [show coeff J (DeckTransformations.fiberCoeff hj f I) = coeff (combineExponents hj J I) f from rfl]
  ring

lemma monomialEval_map {σ : Type} (i : Q →+* Q) (a : σ → Q) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => i (a m)) I = i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma evalTsum_map {σ : Type} [LinearOrder σ] [Finite σ] (i : Q →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {a : σ → Q} (ha : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (a m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum).map i.toAddMonoidHom hc
  have h2 : i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) = ∑' I, i (coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := h.tsum_eq.symm
  rw [h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [coeff_map, monomialEval_map, map_mul]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ}

lemma hasBoundedCoeffs_fiberCoeff (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.fiberCoeff hj f I) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun J => hC _⟩

lemma hasBoundedCoeffs_fiberAt (hj : j ≤ n) {a : Fin j → Q} (ha : ∀ m, ‖a m‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.restrictToFiberAt hj a f) := by
  refine ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun I => ?_⟩
  show ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (DeckTransformations.fiberCoeff hj f I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hasBoundedCoeffs_fiberCoeff hj hf I)).trans ?_
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma evalTsum_sum_smul {σ : Type} [LinearOrder σ] [Finite σ] {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {r : ℕ}
    (c : Fin r → Q) (G : Fin r → MvPowerSeries σ Q) (hG : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ s, c s • G s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum b (G s) := by
  have h := hasSum_sum (s := Finset.univ) fun s _ => ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb (hG s)).hasSum).mul_left (c s)
  have h2 : ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum b (G s) =
      ∑ s, c s * ∑' I, coeff I (G s) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I := rfl
  rw [h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← h.tsum_eq]
  congr 1; funext I
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_smul, smul_eq_mul, mul_assoc]

lemma evalTsum_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) f := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, hx2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (hx2 m).trans (le_max_right _ _)) hf

lemma inOpenUnitPolydisc_evalTsum {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m) := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, hx2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  intro m
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun m => (hx2 m).trans (le_max_right _ _)) m).trans_lt (max_lt h11 h21)

lemma evalTsum_evalTsum_eq_self_of_comp_eq_X {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ')
    (hc : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (τ m) = X m) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m' => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ' m')) (τ m)) = x := by
  funext m
  rw [← evalTsum_comp hτ' hx ((hτ.1 m).1.hasBoundedCoeffs), hc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalTsum_gluePoint_baseToAll (hj : j ≤ n) {a : Fin j → Q} {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (ha : ∀ m, ‖a m‖ < 1)
    (hb : ∀ l, ‖b l‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (DeckTransformations.baseToAll hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  have hup : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseToAll hj f) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨max C 0, fun K => ?_⟩
    rw [ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename]
    by_cases hK : ∃ x, Finsupp.embDomain (ArtinSchreierFlows.BaseChangeConjugation.baseEmbedding hj) x = K
    · obtain ⟨x, rfl⟩ := hK
      rw [coeff_embDomain_rename]; exact (hC x).trans (le_max_left _ _)
    · rw [coeff_rename_eq_zero, norm_zero]; exact le_max_right _ _
      rintro ⟨x, hx⟩; exact hK ⟨x, by rw [Finsupp.embDomain_eq_mapDomain]; exact hx⟩
  rw [← evalTsum_fiberAt hj ha hb hup]
  have : DeckTransformations.restrictToFiberAt hj a (DeckTransformations.baseToAll hj f) = C (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
    ext I
    rw [coeff_C]
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (DeckTransformations.fiberCoeff hj (DeckTransformations.baseToAll hj f) I) = _
    split_ifs with hI
    · subst hI
      rw [ArtinSchreierFlows.BaseChangeConjugation.fiberCoeff_zero, ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, killCompl_rename_app]
    · have : DeckTransformations.fiberCoeff hj (DeckTransformations.baseToAll hj f) I = 0 := by
        ext J
        show coeff (combineExponents hj J I) (DeckTransformations.baseToAll hj f) = 0
        rw [ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, coeff_rename_eq_zero]
        rintro ⟨x, hx⟩
        obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
          by_contra h; push Not at h; exact hI (Finsupp.ext h)
        have h1 := congrArg (fun K : Fin n →₀ ℕ => K l.1) hx
        simp only [combineExponents_apply_frameIndex] at h1
        rw [Finsupp.mapDomain_of_notMem_range] at h1
        · exact hl h1.symm
        · rintro ⟨y, hy⟩
          have := l.2; rw [← hy] at this; exact absurd y.2 (not_lt.2 this)
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
