module

public import Desingularization.LogResolution.IsometricExtensions.PPowerBasisExpansion
public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerMap

@[expose] public section

section TranslatedJacobian

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma jacobianAtOrigin_eq_constantCoeff_jacobian (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma constantCoeff_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finsupp.prod, map_prod]
  simp [map_pow]

lemma formalPartialDeriv_C (b : Fin j) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h
  have := congrArg (fun F : Fin j →₀ ℕ => F b) h
  simp at this

variable [IsUltrametricDist P]

lemma jacobian_translateSubst (e : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) = 1 := by
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X (j := j) (P := P)
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian at h1 ⊢
  have h : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e a)) = Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    ext a b
    simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add]
  rw [h, h1]

lemma exists_nonneg_lt_forall_norm_le {y : Fin j → P} {c : ℝ} (hc : 0 < c) (hy : ∀ m, ‖y m‖ < c) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < c ∧ ∀ m, ‖y m‖ ≤ δ := by
  rcases isEmpty_or_nonempty (Fin j) with h | h
  · exact ⟨0, le_rfl, hc, fun m => (IsEmpty.false m).elim⟩
  · obtain ⟨m₀, hm₀⟩ := Finite.exists_max fun m => ‖y m‖
    exact ⟨‖y m₀‖, norm_nonneg _, hy m₀, hm₀⟩

variable [CompleteSpace P]

lemma evalTsum_ne_zero_of_norm_constantCoeff_gt (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {B δ : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : Fin j → P) (hy : ∀ m, ‖y m‖ ≤ δ)
    (hlt : B * δ < ‖constantCoeff f‖) : Desingularization.NonarchimedeanAnalysis.evalTsum y f ≠ 0 := by
  have hy1 : ∀ m, ‖y m‖ < 1 := fun m => (hy m).trans_lt hδ1
  set c := constantCoeff f with hc
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨B, hf⟩
  have hg : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow δ B 1 (f - C c) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast (fun J => ?_) (fun J hJ => ?_) hδ0
    · by_cases hJ : J = 0
      · subst hJ
        rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hc, sub_self, norm_zero]
        exact hB
      · rw [map_sub, coeff_C, if_neg hJ, sub_zero]; exact hf J
    · have hJ0 : J = 0 := by
        have : J.degree = 0 := by omega
        exact (Finsupp.degree_eq_zero_iff J).1 this
      subst hJ0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, hc, sub_self]
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hδ0 hδ1.le hy hB hg
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum y f = c + Desingularization.NonarchimedeanAnalysis.evalTsum y (f - C c) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy1 hfb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  rw [e]
  intro h0
  have : ‖c‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (f - C c)‖ := by
    rw [← norm_neg (Desingularization.NonarchimedeanAnalysis.evalTsum y _), ← eq_neg_of_add_eq_zero_left h0]
  rw [pow_one] at h1
  linarith

end

section
variable {j p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma constantCoeff_eq_zero_of_isArtinSchreierTower {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∀ m, constantCoeff (W m) = 0 := by
  induction h with
  | base v hv => exact hv.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro m
    have hA := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ1.le (P := E)
    have hA0 := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.constantCoeff_eq_zero_of_isAdmissibleSubst hA
    refine constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih ?_
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hA0) hA0 (hv.2 m)

lemma isArtinSchreierTower_map {H : Type u} [NormedField H] {i : E →+* H} (hi : ∀ x, ‖i x‖ = ‖x‖) {r : ℕ}
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r w) : IsArtinSchreierTower p r fun m => map i (w m) := by
  induction h with
  | base v hv => exact IsArtinSchreierTower.base _ (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAutFixingOrigin_map hi hv)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hw0 := constantCoeff_eq_zero_of_isArtinSchreierTower hw
    have hA0 := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.constantCoeff_eq_zero_of_isAdmissibleSubst
      (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ1.le (P := E))
    have e : (fun m => map i (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) =
        fun m => (subst (fun m => map i (w m)) (subst (artinSchreierSubst p a (i π)) (map i (v m)) :
          MvPowerSeries (Fin j) H) : MvPowerSeries (Fin j) H) := by
      funext m
      rw [map_subst (hasSubst_of_constantCoeff_zero hw0),
        map_subst (hasSubst_of_constantCoeff_zero hA0)]
      simp only [Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.map_artinSchreierSubst]
    rw [e]
    refine IsArtinSchreierTower.step r _ a (i π) _ ih ?_ (by rw [hi]; exact hπ1)
      (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAutFixingOrigin_map hi hv)
    intro h0; apply hπ0; rw [← norm_eq_zero, ← hi, h0, norm_zero]

end

theorem jacobianAtOrigin_comp_translateSubst_ne_zero {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [CharP E p] [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (r : ℕ) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (hW : IsArtinSchreierTower p r W)
    (V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (hV : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V m) ∧ constantCoeff (V m) = 0) (γ : ℝ) (hγ : 0 < γ)
    (hlin : γ ≤ ‖jacobianAtOrigin V‖) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (hsmall : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))‖ < γ) :
    jacobianAtOrigin (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (map ι (subst W (V m)))) ≠ 0 := by
  have : CharP H p := charP_of_injective_ringHom ι.injective p
  set Fw : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => map ι (W m) with hFw
  set Gv : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => map ι (V m) with hGv
  have hT : IsArtinSchreierTower p r Fw := isArtinSchreierTower_map hι hW
  have hTP := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.towerProperties_of_isArtinSchreierTower hT
  have hFa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 Fw := hTP.adm
  have hGa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 Gv := fun m => ⟨fun I => by
      simp only [hGv]; rw [coeff_map, hι]; exact (hV m).1 I, by
      simp only [hGv]; rw [constantCoeff_map, (hV m).2, map_zero, norm_zero]⟩
  have hΦ : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (map ι (subst W (V m)))) =
      fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Fw (Gv m)) := by
    funext m
    rw [map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isArtinSchreierTower hW)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.constantCoeff_eq_zero_of_isAdmissibleSubst hFa)]
  rw [hΦ]
  obtain ⟨ρ, hρ0, hρ1, hρe⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  have hR : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρe
  have hFρ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Fw := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hFa hρ0
  have hGρ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Gv := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hGa hρ0
  have hSρ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp Fw (Gv m)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hFρ hGρ hρ0 hρ1.le
  have hJG : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Gv) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hGa m).1
  rw [jacobianAtOrigin_eq_constantCoeff_jacobian, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hR hSρ hρ0 hρ1, jacobian_translateSubst, mul_one, constantCoeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hFρ hGρ hρ0 hρ1]
  have hce : (fun m => constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e m)) = e := by
    funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  rw [hce, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hFρ hρ0 hρ1.le ⟨1, hJG⟩) (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm hTP.jac),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hFρ hρ0 hρ1 hρe ⟨1, hJG⟩]
  refine mul_ne_zero ?_ ?_
  · have hy : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (Fw m)‖ < min γ 1 := fun m =>
      lt_min (hsmall m) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hFρ hρ0 hρ1.le hρe m).trans_lt hρ1)
    obtain ⟨δ, hδ0, hδc, hδ⟩ := exists_nonneg_lt_forall_norm_le (lt_min hγ zero_lt_one) hy
    refine evalTsum_ne_zero_of_norm_constantCoeff_gt (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Gv) zero_le_one hJG hδ0 (hδc.trans_le (min_le_right _ _)) _ hδ ?_
    rw [hGv, ← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.map_jacobian, constantCoeff_map, ← jacobianAtOrigin_eq_constantCoeff_jacobian, hι, one_mul]
    exact (hδc.trans_le (min_le_left _ _)).trans_le hlin
  · exact evalTsum_ne_zero_of_norm_constantCoeff_gt (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Fw) (norm_nonneg _) hTP.jac.2 hρ0 hρ1 e hρe
      (mul_lt_of_lt_one_right (norm_pos_iff.2 hTP.jac.1) hρ1)

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end TranslatedJacobian

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem almostOrthonormalPBasisOverGaussPoint_of_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPF : GraphPointsFiniteSeparated k p) (hPB : AlmostOrthonormalPBasisOfTaylorBound.{u} p) (hTay : ExistsUniqueTaylorMap.{u} p) (hN : UltrametricInverseFunction.{u}) : AlmostOrthonormalPBasisOverGaussPoint k p := by
  intro j P _ _ _ G β hHomogeneousPolydisc Kh γ l L hKh hP hβ hl0 hlγ hγ0 hγ1 z R H₀ H₁ ι e T hι hPt hH₀ hH₁
  classical
  have hp := (Fact.out : p.Prime)
  have hPp : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hEp : CharP G.E p :=
    charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  have hHp : CharP R.H p := charP_of_injective_ringHom ι.injective p
  have hιi : ∀ a, ‖ι a‖ = ‖a‖ := by rcases hι with rfl | rfl; exacts [R.iso.1, R.iso.2]
  have hιO : ∀ a, ι a ∈ R.baseSubfield := by
    rcases hι with rfl | rfl; exacts [fun a => (R.mem a).1, fun a => (R.mem a).2]
  have hl1 : l < 1 := hlγ.trans (by nlinarith)
  obtain ⟨a₀, ha₀⟩ := hHomogeneousPolydisc.big.onto l hl0.le
  set lam : R.H := ι (G.ψ (algebraMap P G.O a₀)) with hlam
  have hlamO : lam ∈ R.baseSubfield := hιO _
  have hlaml : ‖lam‖ = l := by
    rw [hlam, hιi, G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) a₀) = l
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, ha₀]
  have hroot : ∀ n : ℕ, 0 < n → ∀ c : R.baseSubfield, ∃ d : R.baseSubfield, d ^ n = c := fun n hn c => by
    haveI := R.isAlgClosed_baseSubfield
    exact IsAlgClosed.exists_pow_nat_eq c hn
  have hOmH₀ : ∀ c ∈ R.baseSubfield, c ∈ H₀ := fun c hc => by
    rw [← SetLike.mem_coe, hH₀]; exact subset_closure (le_sup_left (a := R.baseSubfield) hc)
  have hxH₀ : ∀ m, R.x m ∈ H₀ := fun m => by
    rw [← SetLike.mem_coe, hH₀]
    exact subset_closure (le_sup_right (a := R.baseSubfield) (Subfield.subset_closure ⟨m, rfl⟩))
  have hH₀c : IsClosed (H₀ : Set R.H) := by rw [hH₀]; exact isClosed_closure
  have hK1 : ∃ c ∈ H₀, 0 < ‖c‖ ∧ ‖c‖ < 1 :=
    ⟨lam, hOmH₀ _ hlamO, by rw [hlaml]; exact hl0, by rw [hlaml]; exact hl1⟩
  obtain ⟨ρ, s₀, -, -, hPF'⟩ := hPF j P G β hHomogeneousPolydisc Kh γ l L hKh hP hβ hl0 hlγ hγ0 hγ1
  have hxl : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  obtain ⟨hptf, -⟩ := hPF' R.H ι R.x hιi hxl
  obtain ⟨-, -, -, -, -, hEvalEq, -⟩ := hptf e T hPt
  obtain ⟨he, hPtW, hPtT⟩ := hPt
  set Wt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)) with hWt
  have hzH₀ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (Wt m)) ∈ H₀ := fun m => by
    rw [hPtW m]
    refine evalTsum_mem H₀ hH₀c (fun I => ?_) hxH₀
    rw [coeff_map]; exact hOmH₀ _ (hιO _)
  obtain ⟨F, hFfin, hFsep, -, heF⟩ := exists_isSeparable_isClosed_mem_of_isArtinSchreierTower (p := p) ι hιi H₀ hH₀c hK1
    (fun a => hOmH₀ _ (hιO a)) L.r Wt L.towT e he hzH₀
  have hint : ∀ c : G.E, ‖c‖ ≤ 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G.taylor c - C c) ∧ constantCoeff (G.taylor c - C c) = 0 := by
    intro c hc
    refine ⟨fun I => ?_, by rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]⟩
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self,
        norm_zero]; exact zero_le_one
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact (G.norm_coeff_taylor_le c I).trans hc
  have hUn : ∀ m, ‖G.ψ (L.U m)‖ ≤ 1 := fun m => by
    rw [G.iso]; exact ArtinSchreierTower.HasIntegralCoeffs.supNorm_le_one (L.U_int m)
  set bU : Fin j → G.E := fun m => L.σ (G.ψ (L.U m)) with hbU
  have hbn : ∀ m, ‖bU m‖ ≤ 1 := fun m => by rw [hbU, L.sig.1]; exact hUn m
  set U : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R.H := fun m => map ι (G.taylor (bU m) - C (bU m)) with hU
  have hUO : ∀ m, CoeffsMem R.baseSubfield (U m) := fun m I => by rw [hU, coeff_map]; exact hιO _
  have hUi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m) := fun m I => by
    rw [hU, coeff_map, hιi]; exact (hint _ (hbn m)).1 I
  have hTb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (G.taylor (bU m))) := fun m =>
    ⟨1, fun I => by rw [coeff_map, hιi]; exact (G.norm_coeff_taylor_le _ I).trans (hbn m)⟩
  have hUx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (U m) = R.x m := fun m => by
    show Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (G.taylor (bU m) - C (bU m))) = R.x m
    rw [map_sub, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub he (hTb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← hPtT, hEvalEq m]
    ring
  have hW0 : ∀ m, constantCoeff (Wt m) = 0 := fun m => by
    rw [hWt]; simp only; rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]
  have hsW : HasSubst Wt := hasSubst_of_constantCoeff_zero hW0
  set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) with hV
  have hUV : ∀ m, map ι (subst Wt (V m)) = U m := fun m => by
    show map ι (subst Wt (map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))))) =
      map ι (G.taylor (bU m) - C (bU m))
    congr 1
    rw [map_sub, subst_sub hsW, map_C, subst_C, ← L.sig.2.2 (G.ψ (L.U m))]
  have hVi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V m) ∧ constantCoeff (V m) = 0 := fun m => by
    obtain ⟨h1, h2⟩ := hint _ (hUn m)
    refine ⟨fun I => ?_, ?_⟩
    · show ‖coeff I (map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))))‖ ≤ 1
      rw [coeff_map, L.sig.1]; exact h1 I
    · show constantCoeff (map L.σ (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m)))) = 0
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
        map_zero]
  have hlinV : γ ≤ ‖jacobianAtOrigin V‖ := by
    have h1 : jacobianAtOrigin V = L.σ (jacobianAtOrigin fun m => G.taylor (G.ψ (L.U m))) := by
      rw [← jacobianAtOrigin_sub_C (fun m => G.taylor (G.ψ (L.U m))) (fun m => G.ψ (L.U m))]
      simp only [jacobianAtOrigin, hV, coeff_map]
      rw [RingHom.map_det]; rfl
    rw [h1, L.sig.1]; exact L.big
  have hq : l / γ ^ 2 < 1 := (div_lt_one (by positivity)).2 hlγ
  have hsmall : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (Wt m))‖ < γ := fun m => by
    rw [hPtW m]
    have hlγ' : l / γ < γ := by rw [div_lt_iff₀ hγ0]; nlinarith
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_) hlγ'
    rw [coeff_map, norm_mul, RingHom.comp_apply, hιi, L.sig.1, norm_prod_pow_eq_pow_degree R.gauss.1]
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, (L.s_inv m).1, norm_zero, zero_mul]; positivity
    · have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]; intro h; exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
      have hs := L.s_le m I
      have hlI : l ^ I.degree = (l / γ ^ 2) ^ I.degree * γ ^ (2 * I.degree) := by
        rw [div_pow, pow_mul, div_mul_cancel₀ _ (pow_pos (pow_pos hγ0 2) _).ne']
      rw [hlI, ← mul_assoc, mul_comm _ ((l / γ ^ 2) ^ I.degree), mul_assoc]
      calc (l / γ ^ 2) ^ I.degree * (‖coeff I (L.s m)‖ * γ ^ (2 * I.degree))
          ≤ (l / γ ^ 2) ^ 1 * γ := mul_le_mul (pow_le_pow_of_le_one (by positivity) hq.le hdeg) hs
            (by positivity) (by positivity)
        _ = l / γ := by field_simp
  have hlin : jacobianAtOrigin (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m)) ≠ 0 := by
    have := jacobianAtOrigin_comp_translateSubst_ne_zero (p := p) ι hιi L.r Wt L.towT V hVi γ hγ0 hlinV e he hsmall
    simpa only [hUV] using this
  set a : Fin j → R.H := fun m => ι (G.ψ (G.u m)) with ha
  have haO : ∀ m, a m ∈ R.baseSubfield := fun m => hιO _
  have hun : ∀ m, ‖G.ψ (G.u m)‖ ≤ 1 := fun m =>
    (G.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.pos⟩)).2 m
  have hfa : ∀ m, ‖a m + e m‖ ≤ 1 := fun m =>
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rw [ha]; simp only; rw [hιi]; exact hun m) (he m).le)
  have hTu : ∀ m, T (G.ψ (G.u m)) = a m + e m := fun m => by
    rw [hPtT, G.taylor_coordinate, map_add, map_C, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  haveI := hFfin
  haveI := hFsep
  obtain ⟨h1, h2, h4⟩ := isSeparable_and_exists_unique_pPow_basis_expansion hPB hTay hN hroot R.gauss hl0 hl1 hlamO hlaml H₀ hH₀ e he F heF U hUO
    hUi hUx hlin a haO hfa H₁ hH₁
  have hH₀H₁ : ∀ c ∈ H₀, c ∈ H₁ := fun c hc => by rw [hH₁]; exact le_sup_left (a := H₀) hc
  have heH₁ : ∀ m, e m ∈ H₁ := fun m => by
    rw [hH₁]; exact le_sup_right (a := H₀) (Subfield.subset_closure ⟨m, rfl⟩)
  refine ⟨h1, h2, fun c => ?_, fun ν b hν hνl y hy => ?_⟩
  · rw [hPtT]
    refine evalTsum_mem H₁ h2 (fun I => ?_) heH₁
    rw [coeff_map]; exact hH₀H₁ _ (hOmH₀ _ (hιO _))
  · simp only [hTu]
    exact h4 ν b hν hνl y hy

end Desingularization.LogResolution.FiberSystems
