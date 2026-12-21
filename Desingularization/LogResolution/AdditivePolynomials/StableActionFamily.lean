module

public import Desingularization.LogResolution.AdditivePolynomials.ResidueAutomorphism

@[expose] public section

section ConstantCoefficientCompatibility

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

lemma residueOfNormLeOne_sum_constantCoeff_mul {s : ℕ} (c : Fin s → integralSubring U) (m : Fin s → P) (hm : ∀ i, ‖m i‖ ≤ 1) :
    residueOfNormLeOne (∑ i, MvPowerSeries.constantCoeff (((c i : integralSubring U) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i) =
      ∑ i, constantCoeffResidueHom U (c i) * residueOfNormLeOne (m i) := by
  rw [residueOfNormLeOne_sum _ _ fun i _ => norm_mul_le_one (norm_constantCoeff_integralSubring_le_one U (c i)) (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residueOfNormLeOne_mul (norm_constantCoeff_integralSubring_le_one U (c i)) (hm i), constantCoeffResidueHom_apply]

def IsCompatibleWithConstantCoeff (U : FramedSeriesSetting k p η j) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) : Prop :=
  ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
    ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
    ‖h y - ∑ i, MvPowerSeries.constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i‖ < 1

variable {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E} (Dh : IsometricAutomorphismData U E red φ₂)
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

lemma constantCoeffResidueHom_coeffLift (hU1 : IsCompatibleWithConstantCoeff U h Dh.H) (a : coeffValuationSubring U.K') :
    constantCoeffResidueHom U (Dh.cc a) = residueAutomorphism h hiso (residueOfNormLeOne ((a : U.K') : P)) := by
  have h1 := hU1 (algebraMapOfValuationSubring U a) 1 (fun _ => Dh.cc a) (fun _ => 1)
    (fun _ => ⟨(Dh.cc a).2, by simp⟩) (by simp [ofAdjoinRange_algebraMapOfValuationSubring, Dh.hcc])
  simp only [Finset.univ_unique, Finset.sum_singleton, OneMemClass.coe_one, mul_one] at h1
  rw [residueAutomorphism_residueOfNormLeOne h hiso (norm_coeffValuationSubring_le_one U.K' a), constantCoeffResidueHom_apply]
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_constantCoeff_integralSubring_le_one U _) (by rw [hiso]; exact norm_coeffValuationSubring_le_one U.K' a) ?_
  rw [norm_sub_rev]; exact h1

lemma residueAutomorphism_eq_sum_of_norm_sub_lt_one (hU1 : IsCompatibleWithConstantCoeff U h Dh.H) (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) {s : ℕ} (c : Fin s → integralSubring U)
    (m : Fin s → U.AA) (hm : ∀ i, ‖(m i : P)‖ ≤ 1)
    (hlt : ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1) :
    residueAutomorphism h hiso (residueOfNormLeOne (y : P)) = ∑ i, constantCoeffResidueHom U (c i) * residueOfNormLeOne (m i : P) := by
  have h1 := hU1 y s (fun i => c i) m (fun i => ⟨(c i).2, hm i⟩) hlt
  rw [residueAutomorphism_residueOfNormLeOne h hiso hy, ← residueOfNormLeOne_sum_constantCoeff_mul c (fun i => (m i : P)) hm]
  exact residueOfNormLeOne_eq_of_norm_sub_lt_one (by rw [hiso]; exact hy)
    (norm_sum_le_one _ _ fun i _ => norm_mul_le_one (norm_constantCoeff_integralSubring_le_one U (c i)) (hm i)) h1

variable (hred : IsReductionHomOnIntegral U red)

lemma constantCoeffResidueHom_eq_prod_pow_and_ne_zero (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1)
    (hΘd : ∀ a, ((Dh.Θ a a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C (w a)) (α : Fin U.M →₀ ℕ) (t : integralSubring U)
    (ht : reductionHom hred t = ∏ a, (Dh.residueMatrix a a) ^ α a) :
    constantCoeffResidueHom U t = residueOfNormLeOne (∏ a, w a ^ α a) ∧ residueOfNormLeOne (∏ a, w a ^ α a) ≠ 0 := by
  have h1 : reductionHom hred t = reductionHom hred (∏ a, Dh.Θ a a ^ α a) := by
    rw [ht, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]; rfl
  have hw1 : ∀ a, ‖w a ^ α a‖ ≤ 1 := fun a => by rw [norm_pow, hw, one_pow]
  refine ⟨?_, ?_⟩
  · rw [constantCoeffResidueHom_eq_of_reductionHom_eq hred h1, map_prod, residueOfNormLeOne_prod _ _ fun a _ => hw1 a]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, residueOfNormLeOne_pow (hw a).le, constantCoeffResidueHom_apply, hΘd, MvPowerSeries.constantCoeff_C]
  · rw [Ne, residueOfNormLeOne_eq_zero_iff (norm_prod_le_one _ _ fun a _ => hw1 a), norm_prod]
    simp [hw]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end ConstantCoefficientCompatibility

section FlowResidueExpansion

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}

theorem residue_eq_sum_eval₂_of_isFlowResidue (G : CurveData U) (F : WeightEchelonBasis U.I G.Cb) (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
    (a₀ l₀ : Fin F.m) (H : ActionLiftConditions U.K' U.x U.I G.subring G.Cb F γ)
    (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)
    (hφ₁ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K'))) (hL : EvalSmallIffMemMapIdeal U red φ₁)
    (ub : Fin j → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (hub₁ : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => φ₁ (ub i)) (hub₂ : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => φ₂ (ub i))
    (hCanonE : ∀ (T₁ T₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (A : Matrix (Fin F.m) (Fin F.m) E),
      (Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => T₁ (ub i)) → (Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p fun i => T₂ (ub i)) → IsLowerTriangular A → (∀ a, A a a ≠ 0) →
      (∀ G ∈ spanMap T₂ F.boundedDegreeRelations, linearSubst A G ∈ spanMap T₁ F.boundedDegreeRelations) → ∀ i : ℕ,
      γ.map (fun f => T₂ (f.coeff i)) * A = (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i)))
    (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')
    (hRepE : ∀ (φ₁ φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (g : Matrix (Fin U.M) (Fin U.M) E), IsLowerTriangular g →
      (∀ G ∈ U.I, linearSubst g (map φ₂ G) ∈ U.I.map (map φ₁)) →
      (∀ i, linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span E (map φ₁ '' (G.Cb : Set _))) →
      let Θ : Matrix (Fin F.m) (Fin F.m) E := Matrix.of fun i i' => coeffPairing φ₁ (l i') (linearSubst g (map φ₂ (F.y i)))
      IsLowerTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
      (∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁)) ∧
      ∀ Q ∈ spanMap φ₂ F.boundedDegreeRelations, linearSubst Θ Q ∈ spanMap φ₁ F.boundedDegreeRelations)
    (Dh : IsometricAutomorphismData U E red φ₂) (htriΘ : ∀ a l, a < l → Dh.Θ a l = 0)
    (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖) (hU1 : IsCompatibleWithConstantCoeff U h Dh.H) (hstab : U.StabilizesSubringUnitBall G.subring Dh.H)
    (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1) (hΘd : ∀ a, ((Dh.Θ a a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C (w a))
    (yt : Fin F.m → G.subring) (hyt : ∀ i, IsCongrLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i))
    (Yx : Fin F.m → MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) (hYx : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i)
    (x : G.subring →+* P) (hxle : ∀ z : G.subring, ‖x z‖ ≤ ‖(z : P)‖) {t : P} (ht : ‖t‖ ≤ 1) (hxt : IsFlowResidue H.liftedActionCoeff t x)
    (xt xt' : U.AA →+* P) (hxt_ext : ∀ z : G.subring, xt ⟨z, G.le z.2⟩ = x z)
    (hxt'le : ∀ z : U.AA, ‖xt' z‖ ≤ ‖(z : P)‖)
    (hU2 : ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (xt y) - ∑ i, MvPowerSeries.constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * xt' (m i)‖ < 1) :
    ∀ i, residueOfNormLeOne (xt' ⟨yt i, G.le (yt i).2⟩) = ∑ i', (γ i i').eval₂ (residueFieldMapOfSubfield U.K')
      ((residueOfNormLeOne (∏ a, w a ^ F.α l₀ a) / residueOfNormLeOne (∏ a, w a ^ F.α a₀ a)) * residueAutomorphism h hiso (residueOfNormLeOne t)) * residueOfNormLeOne (yt i' : P) := by
  have hI : IsReductionKernelIdeal U.K' U.x U.I := H.hI
  have hCbI : ∀ Gb ∈ U.I, Gb ∈ G.Cb := fun Gb hGb => by
    obtain ⟨G', hR, hlt⟩ := (hI.2 Gb).1 hGb
    exact (G.Cb_eq Gb).2 ⟨G', hR, 0, G.subring.zero_mem, by rwa [sub_zero]⟩
  have hCbL : ∀ Gb ∈ G.Cb, ∃ Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K'), reduceCoeffs U.K' Y = Gb ∧ ∃ y ∈ G.subring,
      ‖evalIntegral U.K' U.x Y - y‖ < 1 := fun Gb hGb => by
    obtain ⟨G', hR, y, hy, hlt⟩ := (G.Cb_eq Gb).1 hGb
    obtain ⟨Y, rfl, hY⟩ := exists_reduceCoeffs_eq_of_isReduction U.K' hR
    exact ⟨Y, hY, y, hy, by rwa [evalIntegral_eq_evalCoeffField]⟩
  have hg : IsLowerTriangular Dh.residueMatrix := fun a l hal => by
    simp only [IsometricAutomorphismData.residueMatrix, Matrix.of_apply, htriΘ a l hal, ZeroMemClass.coe_zero]; exact reduction_zero hred
  have hyp1 := Dh.linearSubst_map_mem_map_ideal hred φ₁ hL hI
  have hyp2 := fun i => Dh.linearSubst_map_mem_span_image hred φ₁ hL hφ₁ G.le hCbI hCbL H.cl hstab hI (F.y i) (F.mem i)
  obtain ⟨hT', hD', h3, hext⟩ := hRepE φ₁ φ₂ Dh.residueMatrix hg hyp1 hyp2
  set Θ' : Matrix (Fin F.m) (Fin F.m) E :=
    Matrix.of fun i i' => coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) with hΘ'
  set θt := liftedMatrixEntry Dh F l Yx with hθt
  have hredθ : ∀ i i', reductionHom hred (θt i i') = Θ' i i' := fun i i' =>
    reductionHom_liftedMatrixEntry Dh hred φ₁ hL hφ₁ F l Yx hYx i i'
  set Ω : Matrix (Fin F.m) (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Matrix.of fun i i' => constantCoeffResidueHom U (θt i i') with hΩ
  have hΩd : ∀ i, Ω i i = residueOfNormLeOne (∏ a, w a ^ F.α i a) ∧ residueOfNormLeOne (∏ a, w a ^ F.α i a) ≠ 0 := fun i =>
    constantCoeffResidueHom_eq_prod_pow_and_ne_zero Dh hred w hw hΘd (F.α i) (θt i i) (by rw [hredθ]; exact hD' i)
  have hΩtri : ∀ i i', i < i' → Ω i i' = 0 := fun i i' hii => by
    have : reductionHom hred (θt i i') = reductionHom hred 0 := by rw [hredθ, map_zero]; exact hT' i i' hii
    simp only [hΩ, Matrix.of_apply]; rw [constantCoeffResidueHom_eq_of_reductionHom_eq hred this, map_zero]
  have hΩne : ∀ i, Ω i i ≠ 0 := fun i => by rw [(hΩd i).1]; exact (hΩd i).2
  have hΘ'd : ∀ i, Θ' i i ≠ 0 := fun i h0 => by
    have : reductionHom hred (θt i i) = reductionHom hred 0 := by rw [hredθ, map_zero]; exact h0
    apply hΩne i; simp only [hΩ, Matrix.of_apply]; rw [constantCoeffResidueHom_eq_of_reductionHom_eq hred this, map_zero]
  have hcan := hCanonE φ₁ φ₂ Θ' hub₁ hub₂ hT' hΘ'd hext
  have hentry : ∀ n i i', ∑ l, reductionHom hred (Dh.cc (residueLift ((γ i l).coeff n))) * reductionHom hred (θt l i') =
      (reductionHom hred (θt l₀ l₀) / reductionHom hred (θt a₀ a₀)) ^ n *
        ∑ l, reductionHom hred (θt i l) * reductionHom hred (integralTaylorHom U (residueLift ((γ l i').coeff n))) := by
    intro n i i'
    have := congrFun (congrFun (hcan n) i) i'
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [hredθ, reductionHom_apply, Dh.hcc_red, coe_integralTaylorHom, ← hφ₁, residue_residueLift]
    exact this
  have hvne : reductionHom hred (θt a₀ a₀) ≠ 0 := by rw [hredθ]; exact hΘ'd a₀
  have hωne : constantCoeffResidueHom U (θt a₀ a₀) ≠ 0 := hΩne a₀
  have htr := fun n => sum_mul_eq_div_pow_mul_of_factor_through (reductionHom hred) (constantCoeffResidueHom U) (fun a b hab => constantCoeffResidueHom_eq_of_reductionHom_eq hred hab)
    (fun i l => Dh.cc (residueLift ((γ i l).coeff n))) θt θt (fun i l => integralTaylorHom U (residueLift ((γ i l).coeff n)))
    (θt l₀ l₀) (θt a₀ a₀) hvne hωne n (hentry n)
  have hcc' : ∀ q, constantCoeffResidueHom U (Dh.cc (residueLift q)) = (residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K') q := fun q => by
    rw [constantCoeffResidueHom_coeffLift Dh h hiso hU1, RingHom.comp_apply, ← residueFieldMapOfSubfield_residue, residue_residueLift]
  have htay' : ∀ q, constantCoeffResidueHom U (integralTaylorHom U (residueLift q)) = residueFieldMapOfSubfield U.K' q := fun q => by
    rw [constantCoeffResidueHom_integralTaylorHom, ← residueFieldMapOfSubfield_residue, residue_residueLift]
  have hcanon : ∀ n i i', ∑ l, (residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K') ((γ i l).coeff n) * Ω l i' =
      (Ω l₀ l₀ / Ω a₀ a₀) ^ n * ∑ l, Ω i l * residueFieldMapOfSubfield U.K' ((γ l i').coeff n) := fun n i i' => by
    have := htr n i i'
    simp only [hcc', htay'] at this
    exact this
  let ytA : Fin F.m → U.AA := fun i => ⟨yt i, G.le (yt i).2⟩
  have hst : ∀ i, ‖Dh.H (U.jA (ytA i)) - ∑ i', U.jO (θt i i') * U.jA (ytA i')‖ < 1 := fun i =>
    norm_equiv_sub_liftedMatrixEntry_lt_one Dh hred φ₁ hL hφ₁ F l Yx hI hYx Θ' (fun _ _ => rfl) h3 ytA hyt i
  have hb_r : ∀ l, residueAutomorphism h hiso (residueOfNormLeOne (yt l : P)) = ∑ i', Ω l i' * residueOfNormLeOne (yt i' : P) := fun l =>
    residueAutomorphism_eq_sum_of_norm_sub_lt_one Dh h hiso hU1 (ytA l) (hyt l).1 (θt l) ytA (fun i => (hyt i).1) (hst l)
  have hX : ∀ i, ∑ i', Ω i i' * residueOfNormLeOne (xt' (ytA i')) =
      ∑ l, (γ i l).eval₂ ((residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K')) (residueAutomorphism h hiso (residueOfNormLeOne t)) * ∑ i', Ω l i' * residueOfNormLeOne (yt i' : P) := by
    intro i
    have h1 := hU2 (ytA i) F.m (fun i' => θt i i') ytA (fun i' => ⟨(θt i i').2, (hyt i').1⟩) (hst i)
    have hm : ∀ i', ‖xt' (ytA i')‖ ≤ 1 := fun i' => (hxt'le _).trans (hyt i').1
    have hxi : ‖xt (ytA i)‖ ≤ 1 := by rw [hxt_ext]; exact (hxle _).trans (hyt i).1
    have h2 : residueOfNormLeOne (h (xt (ytA i))) = ∑ i', constantCoeffResidueHom U (θt i i') * residueOfNormLeOne (xt' (ytA i')) := by
      rw [← residueOfNormLeOne_sum_constantCoeff_mul (fun i' => θt i i') (fun i' => xt' (ytA i')) hm]
      exact residueOfNormLeOne_eq_of_norm_sub_lt_one (by rw [hiso]; exact hxi)
        (norm_sum_le_one _ _ fun i' _ => norm_mul_le_one (norm_constantCoeff_integralSubring_le_one U _) (hm i')) h1
    have h4 : residueOfNormLeOne (h (xt (ytA i))) = residueAutomorphism h hiso (residueOfNormLeOne (x (yt i))) := by
      rw [residueAutomorphism_residueOfNormLeOne h hiso (by rw [← hxt_ext]; exact hxi), hxt_ext]
    rw [H.residue_basis_of_isFlowResidue yt hyt x hxle ht hxt i, map_sum] at h4
    simp only [map_mul, Polynomial.hom_eval₂, hb_r] at h4
    rw [← h4]
    exact h2.symm
  have key := eq_sum_eval₂_mul_of_isLowerTriangular Ω hΩtri hΩne γ (residueFieldMapOfSubfield U.K') ((residueAutomorphism h hiso).comp (residueFieldMapOfSubfield U.K')) (Ω l₀ l₀ / Ω a₀ a₀)
    (residueAutomorphism h hiso (residueOfNormLeOne t)) hcanon (fun i => residueOfNormLeOne (yt i : P)) (fun i => residueOfNormLeOne (xt' (ytA i))) hX
  intro i
  rw [key i, ← (hΩd l₀).1, ← (hΩd a₀).1]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end FlowResidueExpansion

section IsometricExtension

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

theorem exists_isometric_algEquiv_extending {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hUE : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) (big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (N : Subfield P) (small : HasLargeResidueField (N : Set P))
    (M : Subfield P) (x : M →+* P) (hMN : M ≤ N) (hk : ∀ c : k, algebraMap k P c ∈ M)
    (hx : ∀ g, ‖x g‖ = ‖(g : P)‖) (hxk : ∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z := by
  have hmax : Desingularization.LogResolution.FiberSystems.IsMaximalValuedField P := ⟨big.ac, big.sph, big.onto⟩
  have hcard : Cardinal.mk M < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (fun z hz => hMN hz)) small.2
  obtain ⟨g, hg, hgx⟩ := hUE P hmax M x hx (Or.inl ⟨small.1, hcard⟩)
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun c => ?_, hg, fun z => hgx z⟩
  have := hgx ⟨_, hk c⟩
  rw [hxk c (hk c)] at this
  exact this

lemma norm_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a c : P} (h : ‖a - c‖ < ‖a‖) :
    ‖c‖ = ‖a‖ := by
  have : c = a - (a - c) := by ring
  rw [this, sub_eq_add_neg]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact (ne_of_lt h).symm),
    norm_neg, max_eq_left h.le]

theorem exists_mem_fieldRange_norm_pow_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} (ι : K' →+* P)
    {c₀ : ℝ} (hc₀ : c₀ < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ c₀ * ‖(g : P)‖) {a : P} {e : ℕ} (ha : a ≠ 0)
    {c : P} (hc : c ∈ K') (hlt : ‖a ^ e - c‖ < ‖a‖ ^ e) :
    ∃ c' ∈ ι.fieldRange, ‖a ^ e - c'‖ < ‖a‖ ^ e := by
  refine ⟨ι ⟨c, hc⟩, ⟨_, rfl⟩, ?_⟩
  have hpos : 0 < ‖a‖ ^ e := pow_pos (norm_pos_iff.2 ha) e
  have hcn : ‖c‖ = ‖a‖ ^ e := by rw [← norm_pow]; exact norm_eq_of_norm_sub_lt (by rwa [norm_pow])
  have h2 : ‖c - ι ⟨c, hc⟩‖ < ‖a‖ ^ e := by
    rw [norm_sub_rev]
    refine lt_of_le_of_lt (hι ⟨c, hc⟩) ?_
    change c₀ * ‖c‖ < ‖a‖ ^ e
    rw [hcn]
    rcases le_or_gt c₀ 0 with h0 | h0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h0 hpos.le) hpos
    · exact (mul_lt_iff_lt_one_left hpos).2 hc₀
  have : a ^ e - ι ⟨c, hc⟩ = (a ^ e - c) + (c - ι ⟨c, hc⟩) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt h2)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (G : CurveData U) (hI : IsReductionKernelIdeal U.K' U.x U.I)
include hI

lemma isCongrLiftModIdeal_baseEmbedding (g : coeffValuationSubring U.K') :
    IsCongrLiftModIdeal U.K' U.x U.I (G.ι (g : U.K')) (C (IsLocalRing.residue _ g)) := by
  obtain ⟨c, hc, hι⟩ := G.ι_near
  have hg := norm_coeffValuationSubring_le_one U.K' g
  refine (IsCongrLiftModIdeal.const hI g).of_norm_sub_lt_one hI ?_ ?_
  · rw [norm_eq_of_norm_sub_le_mul hc (hι _)]; exact hg
  · rw [norm_sub_rev]; exact lt_of_le_of_lt (hι _) (mul_lt_one_of_lt_one_of_le_one hc (norm_nonneg _) hg)

lemma exists_isCongrLiftModIdeal_C_of_mem_fieldRange : ∀ z : G.subring, (z : P) ∈ G.ι.fieldRange → ‖(z : P)‖ ≤ 1 →
    ∃ c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', IsCongrLiftModIdeal U.K' U.x U.I z (C c) := by
  rintro z ⟨g, hg⟩ hz
  obtain ⟨c, hc, hι⟩ := G.ι_near
  have hgn : ‖(g : P)‖ ≤ 1 := by rw [← norm_eq_of_norm_sub_le_mul hc (hι g), hg]; exact hz
  refine ⟨IsLocalRing.residue _ (⟨g, mem_valuationSubring_iff_norm_le_one.2 hgn⟩ : coeffValuationSubring U.K'), ?_⟩
  have := isCongrLiftModIdeal_baseEmbedding G hI ⟨g, mem_valuationSubring_iff_norm_le_one.2 hgn⟩
  rwa [show ((⟨g, mem_valuationSubring_iff_norm_le_one.2 hgn⟩ : coeffValuationSubring U.K') : U.K') = g from rfl, hg] at this

lemma exists_isCongrLiftModIdeal_C_residue_eq (x : G.subring →+* P) (hx : IsGoodPoint G.ι.fieldRange G.subring x) (q : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :
    ∃ c : G.subring, IsCongrLiftModIdeal U.K' U.x U.I (c : P) (C q) ∧ residueOfNormLeOne (x c) = residueFieldMapOfSubfield U.K' q := by
  obtain ⟨c₀, hc₀, hι⟩ := G.ι_near
  obtain ⟨c₁, hc₁, hx2⟩ := hx.2
  let a := residueLift q
  have ha := norm_coeffValuationSubring_le_one U.K' a
  have hR := isCongrLiftModIdeal_baseEmbedding G hI a
  rw [residue_residueLift] at hR
  refine ⟨⟨G.ι (a : U.K'), G.ι_mem _⟩, hR, ?_⟩
  have hcn : ‖G.ι (a : U.K')‖ ≤ 1 := by rw [norm_eq_of_norm_sub_le_mul hc₀ (hι _)]; exact ha
  have h1 : ‖x ⟨G.ι (a : U.K'), G.ι_mem _⟩ - G.ι (a : U.K')‖ < 1 :=
    lt_of_le_of_lt (hx2 _ ⟨_, rfl⟩) (mul_lt_one_of_lt_one_of_le_one hc₁ (norm_nonneg _) hcn)
  rw [residueOfNormLeOne_eq_of_norm_sub_lt_one ((hx.1 _).trans hcn) hcn h1, ← residue_residueLift q, residueFieldMapOfSubfield_residue]
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one hcn ha ?_
  exact lt_of_le_of_lt (hι _) (mul_lt_one_of_lt_one_of_le_one hc₀ (norm_nonneg _) ha)

lemma exists_reduction_isCongrLiftModIdeal [CompleteSpace P] : ∀ z ∈ G.subring, ‖z‖ ≤ 1 → ∃ W ∈ G.Cb, IsCongrLiftModIdeal U.K' U.x U.I z W := by
  intro z hz hz1
  obtain ⟨Y, hR, hlt⟩ := IsCongrLiftModIdeal.exists_reduceCoeffs_of_isAffinoidGenerated hI U.aff (G.le hz) hz1
  exact ⟨reduceCoeffs U.K' Y, (G.Cb_eq _).2 ⟨_, isReduction_map_subtype_reduceCoeffs U.K' Y, z, hz, hlt⟩, hR⟩
end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma residueOfNormLeOne_prod_pow_ratio_eq {M : ℕ} (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖) (A : Fin M → P) (hA : ∀ a, A a ≠ 0)
    (α β : Fin M →₀ ℕ) {t : P} (ht : ‖t‖ ≤ 1) :
    let w : Fin M → P := fun a => h (A a) / A a
    let lam := (∏ a, A a ^ α a) / ∏ a, A a ^ β a
    ‖h (lam * t) / lam‖ ≤ 1 ∧
      residueOfNormLeOne (h (lam * t) / lam) = residueOfNormLeOne (∏ a, w a ^ α a) / residueOfNormLeOne (∏ a, w a ^ β a) * residueAutomorphism h hiso (residueOfNormLeOne t) := by
  intro w lam
  have hw : ∀ a, ‖w a‖ = 1 := fun a => by
    simp only [w, norm_div, hiso]; exact div_self (norm_ne_zero_iff.2 (hA a))
  have hW : ∀ γ : Fin M →₀ ℕ, ‖∏ a, w a ^ γ a‖ = 1 := fun γ => by simp [norm_prod, hw]
  have hc : ∀ γ : Fin M →₀ ℕ, h (∏ a, A a ^ γ a) / (∏ a, A a ^ γ a) = ∏ a, w a ^ γ a := fun γ => by
    simp only [w, map_prod, map_pow, div_pow]
    rw [Finset.prod_div_distrib]
  have hne : ∀ γ : Fin M →₀ ℕ, (∏ a, A a ^ γ a) ≠ 0 := fun γ =>
    Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hA a)
  have e : h (lam * t) / lam = (∏ a, w a ^ α a) / (∏ a, w a ^ β a) * h t := by
    rw [← hc α, ← hc β]
    simp only [lam, map_mul, map_div₀]
    field_simp [hne α, hne β]
  rw [e]
  have hht : ‖h t‖ ≤ 1 := by rw [hiso]; exact ht
  have hq : ‖(∏ a, w a ^ α a) / (∏ a, w a ^ β a)‖ = 1 := by rw [norm_div, hW, hW, div_one]
  refine ⟨by rw [norm_mul, hq, one_mul]; exact hht, ?_⟩
  rw [residueOfNormLeOne_mul hq.le hht, div_eq_mul_inv, residueOfNormLeOne_mul (hW α).le (by rw [norm_inv, hW, inv_one]),
    residueOfNormLeOne_inv (hW β), residueAutomorphism_residueOfNormLeOne h hiso ht, div_eq_mul_inv]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end IsometricExtension

section StableActionFamily

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

theorem stableActionImpliesFamily_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hGA : AffinoidOfCurveSubring k p) (hUA : ActionTransportsGoodPoints k p) (hUT : ExistsResidueTransitionMatrix k p) (hCF : ExistsWeightEchelonBasis.{u}) (hCan : CanonicalOfUnwoundPBasis.{u} p)
    (hRep : TriangularSubstActsOnEchelonBasis.{u}) (hUE : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) : StableActionImpliesFamily k p := by
  intro K P _ _ _ _ _ _ v η j U hv hG
  obtain ⟨G⟩ := hG
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete U.big.sph
  have hI : IsReductionKernelIdeal U.K' U.x U.I := ⟨fun a => (U.aff.1 a).2, U.I_eq⟩
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := charP_normResidueField U.big.triv U.K'
  obtain ⟨hcl1, hopb, hP0, hint, ⟨r, gen, haff⟩, hext, hres⟩ := hGA K P v η j U hv G.toCurveSubring
  obtain ⟨E, hE, red, φ₁, hred, hφ₁, ⟨ub, hub, hub₁, hper⟩, hL⟩ := hUT K P v η j U hv
  have hCbI : ∀ Gb ∈ U.I, Gb ∈ G.Cb := fun Gb hGb => by
    obtain ⟨G', hR, hlt⟩ := (hI.2 Gb).1 hGb
    exact (G.Cb_eq Gb).2 ⟨G', hR, 0, G.subring.zero_mem, by rwa [sub_zero]⟩
  obtain ⟨N₀, hN₀⟩ := G.curve
  obtain ⟨F, hF⟩ := hCF (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M U.I G.Cb hCbI hint N₀
  obtain ⟨γ, a₀, l₀, hγS, hγO, hγ1, hγC⟩ :=
    hCan (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') j F.m ub F.boundedDegreeRelations hub ⟨F.N₂, fun Q hQ => hQ.1⟩ (hN₀ F hF)
  obtain ⟨l, hl⟩ := hRep (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M U.I G.Cb F hCbI
  let H : ActionLiftConditions U.K' U.x U.I G.subring G.Cb F γ := ⟨hI, G.Cb_eq, exists_reduction_isCongrLiftModIdeal G hI, hγS, hγO, hγ1⟩
  choose yt hyt using fun i => H.exists_isCongrLiftModIdeal_aeval (X i)
  simp only [aeval_X] at hyt
  choose Yx hYx using fun i => MvPolynomial.map_surjective
    (f := IsLocalRing.residue (coeffValuationSubring U.K')) IsLocalRing.residue_surjective (F.y i)
  obtain ⟨c₀, hc₀, hι⟩ := G.ι_near
  have hAd : ∀ a, U.A a a ≠ 0 := fun a => (U.diag a).2
  let cpr : Fin F.m → P := fun i => ∏ a, U.A a a ^ F.α i a
  have hcpr : ∀ i, cpr i ∈ U.P₀ ∧ cpr i ≠ 0 := fun i =>
    ⟨U.P₀.prod_mem fun a _ => U.P₀.pow_mem (U.diag a).1 _,
      Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hAd a)⟩
  refine ⟨{
    P := P
    big := U.big
    η := η
    iso := hv
    P₀ := U.P₀
    K' := G.ι.fieldRange
    N := U.N
    affinoidRing := G.subring
    scal := U.scal
    P₀_k := U.P₀_k
    le₁ := hP0
    le₂ := G.le.trans U.le₂
    hL := G.hL
    closedN := U.closedN
    closedK := hcl1
    tens := U.tens
    j := j
    u := fun i => ⟨G.ι (U.u i), ⟨_, rfl⟩⟩
    opb := hopb
    bigN := U.bigN
    small := U.small
    univ := exists_isometric_algEquiv_extending hUE U.big U.N U.small
    r := r
    gen := gen
    aff := haff
    const := fun g hg => ?_
    D := H.liftedActionCoeff
    ga := H.isLiftedGaAction _ (exists_isCongrLiftModIdeal_C_of_mem_fieldRange G hI)
    lam := cpr l₀ / cpr a₀
    lam_mem := ⟨U.P₀.div_mem (hcpr l₀).1 (hcpr a₀).1, div_ne_zero (hcpr l₀).2 (hcpr a₀).2⟩
    act := ?_
    nn := G.nn }⟩
  · obtain ⟨e, c, hc, hlt⟩ := U.const g hg
    have ha : η g ≠ 0 := by
      intro h0; apply hg
      exact (η : K →+* P).injective (a₁ := g) (a₂ := 0) (by simp [h0])
    exact ⟨e, exists_mem_fieldRange_norm_pow_sub_lt G.ι hc₀ hι ha hc hlt⟩
  · intro h hiso t ht x hxG hxR
    obtain ⟨Hh, σ, hAct, hStabC⟩ := G.act h hiso
    obtain ⟨φ₂, Θ, hub₂, hφ₂, hex, htriΘ, hintΘ, hdiag, hΘx⟩ := hper h Hh σ hiso hAct
    obtain ⟨hU1, hU2⟩ := hUA K P v η j U hv h Hh σ hiso hAct
    obtain ⟨xt, hxtG, hxt_ext⟩ := hext x hxG
    obtain ⟨xt', hxt'G, hxt'η, hxt'U⟩ := hU2 xt hxtG
    choose ccv hccv using hex
    have hccI : ∀ a : coeffValuationSubring U.K', Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((ccv a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun a I =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ((U.O_eq (ccv a)).1 (ccv a).2) I).trans ((hccv a).2.le.trans (norm_coeffValuationSubring_le_one U.K' a))
    let Dh : IsometricAutomorphismData U E red φ₂ :=
      { H := Hh
        iso := hAct.1
        Θ := fun a l => ⟨Θ a l, hintΘ a l⟩
        hΘ := fun a => hΘx a
        cc := fun a => ⟨ccv a, hccI a⟩
        hcc := fun a => (hccv a).1
        hcc_red := fun a => (hφ₂ a (ccv a) (hccv a).1).symm }
    have htri' : ∀ a l, a < l → Dh.Θ a l = 0 := fun a l hal => Subtype.ext (htriΘ a l hal)
    let w : Fin U.M → P := fun a => h (U.A a a) / U.A a a
    have hw : ∀ a, ‖w a‖ = 1 := fun a => by
      simp only [w, norm_div, hiso.1]; exact div_self (norm_ne_zero_iff.2 (hAd a))
    have core := residue_eq_sum_eval₂_of_isFlowResidue G F γ a₀ l₀ H hred φ₁ hφ₁ hL ub hub₁ hub₂
      (fun T₁ T₂ A h1 h2 h3 h4 h5 => hγC E T₁ T₂ A h1 h2 h3 h4 h5) l
      (fun φ₁ φ₂ g hg h1 h2 => hl E φ₁ φ₂ g hg h1 h2) Dh htri' h hiso.1 hU1 hStabC w hw hdiag
      yt hyt Yx hYx x hxG.1 ht hxR xt xt' hxt_ext hxt'G.1 hxt'U
    obtain ⟨hs1, hs2⟩ := residueOfNormLeOne_prod_pow_ratio_eq h hiso.1 (fun a => U.A a a) hAd (F.α l₀) (F.α a₀) ht
    refine ⟨xt'.comp (Subring.inclusion G.le), hres xt' hxt'G, fun g => ?_, ?_⟩
    · have e1 := hxt'η g
      have e2 := hxt_ext ⟨η g, G.hL g⟩
      exact e1.trans (congrArg h e2)
    · refine H.isFlowResidue_of_residue_basis yt hyt _ (hres xt' hxt'G).1 (exists_isCongrLiftModIdeal_C_residue_eq G hI _ (hres xt' hxt'G)) hs1 fun i => ?_
      rw [hs2]
      exact core i

end Desingularization.LogResolution.AnalyticFrames

end StableActionFamily
