module

public import Desingularization.LogResolution.StableChartRefinement.KaehlerDifferentialCoords
public import Desingularization.HenselianFunctions.DeterminantNearOne
public import Desingularization.LogResolution.StableChartRefinement.PushedJacobianBound

@[expose] public section

section DerivationCoeffMatrix

open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

noncomputable def nuInField {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : K := ⟨C.logNormalizer i, C.mem_of_mem_centerRing (LogNormalizer.logNormalizer_mem_centerRing C i)⟩

noncomputable def derivationCoeff (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (l : C.CoordinateIndex) (f : K) : K :=
  ⟨d l f, ((hD K C).2 d hd).2.2.1 l f⟩ / nuInField C l

theorem coe_derivationCoeff (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (l : C.CoordinateIndex) (f : K) :
    ((derivationCoeff hD C hd l f : K) : Ω) = d l f / C.logNormalizer l := rfl

theorem derivationMatrix_eq_mul_derivationCoeffMatrix (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (C₁ C'' : ValuationChart (normValuation Ω) K)
    {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d) (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) :
    (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (nuInField C₁ j)) =
      (of fun i i' => Dr i ⟨P (coordInField C'' (chartIdxEquiv C₁ C'' i')), hPE _⟩ / P (nuInField C'' (chartIdxEquiv C₁ C'' i'))) *
      (of fun i' j => P (derivationCoeff hD C'' hd (chartIdxEquiv C₁ C'' i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (chartIdxEquiv C₁ C'' i'))) := by
  ext i j
  simp only [of_apply, Matrix.mul_apply]
  rw [apply_algHom_eq_sum_mul_apply_coordInField hD C'' hd (derivationCoeff hD C'' hd) (fun l f => coe_derivationCoeff hD C'' hd l f) P hPE (Dr i) (coordInField C₁ j),
    Finset.sum_div]
  refine (Fintype.sum_equiv (chartIdxEquiv C₁ C'') _ _ fun i' => ?_).symm
  have hn : P (nuInField C'' (chartIdxEquiv C₁ C'' i')) ≠ 0 := by
    intro h
    have h' : nuInField C'' (chartIdxEquiv C₁ C'' i') = 0 := (map_eq_zero_iff P P.toRingHom.injective).1 h
    exact logNormalizer_ne_zero C'' _ (congrArg Subtype.val h')
  rw [map_mul, map_div₀]
  field_simp

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationCoeffMatrix

section DerivationMatrixNearIdentity

open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem norm_derivationMatrix_sub_one_le {K E : IntermediateField k Ω} (hKE : K ≤ E)
    (C₁ C'' : ValuationChart (normValuation Ω) K) {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d)
    (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E) (θ ε : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < ε) (hε1 : ε ≤ 1)
    (hP : ∀ f : K, ‖P f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) (hDr : ∀ i (f : K), Dr i ⟨f, hKE f.2⟩ = d (chartIdxEquiv C₁ C'' i) f)
    (hb : ∀ i (g : E), ‖Dr i g‖ * ε ≤ ‖(g : Ω)‖) (i i' : C₁.CoordinateIndex) :
    ‖Dr i ⟨P (coordInField C'' (chartIdxEquiv C₁ C'' i')), hPE _⟩ / P (nuInField C'' (chartIdxEquiv C₁ C'' i')) -
      (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i'‖ ≤ θ / ε := by
  set e := chartIdxEquiv C₁ C''
  set l := e i'
  set t : K := coordInField C'' l
  set nn : K := nuInField C'' l
  have hε0 : 0 < ε := hθ0.trans_lt hθε
  have hθ1 : θ < 1 := hθε.trans_le hε1
  have hn0 : (nn : Ω) ≠ 0 := logNormalizer_ne_zero C'' l
  have hnpos : 0 < ‖(nn : Ω)‖ := norm_pos_iff.2 hn0
  have hPn : ‖P nn‖ = ‖(nn : Ω)‖ := Desingularization.HenselianFunctions.DualNumberJacobian.norm_eq_of_norm_sub_le_mul hθ1 (hP nn)
  have hPn0 : P nn ≠ 0 := fun h => by rw [h, norm_zero] at hPn; exact hnpos.ne hPn
  have htn : ‖(t : Ω)‖ ≤ ‖(nn : Ω)‖ := by
    have := JacobianBound.nnnorm_coords_le_logNormalizer C'' l
    exact_mod_cast this
  set x : E := ⟨P t, hPE t⟩ - ⟨t, hKE t.2⟩ with hxdef
  have hx : ‖(x : Ω)‖ ≤ θ * ‖(nn : Ω)‖ := (hP t).trans (mul_le_mul_of_nonneg_left htn hθ0)
  have hsplit : Dr i ⟨P t, hPE t⟩ = d (e i) t + Dr i x := by
    rw [hxdef, map_sub, hDr]; ring
  have hdual : d (e i) t = if i = i' then (nn : Ω) else 0 := by
    rw [hd (e i) l t rfl]
    simp only [l, e.injective.eq_iff]
    rfl
  have hDx : ‖Dr i x‖ ≤ θ * ‖(nn : Ω)‖ / ε := by
    rw [le_div_iff₀ hε0]; exact (hb i x).trans hx
  have key : Dr i ⟨P t, hPE t⟩ / P nn - (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i' =
      (Dr i x + if i = i' then (nn : Ω) - P nn else 0) / P nn := by
    rw [hsplit, hdual, Matrix.one_apply]
    split_ifs <;> field_simp <;> ring
  rw [key, norm_div, hPn, div_le_div_iff₀ hnpos hε0]
  have hnum : ‖Dr i x + (if i = i' then (nn : Ω) - P nn else 0)‖ ≤ θ * ‖(nn : Ω)‖ / ε := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDx ?_)
    split_ifs
    · rw [← norm_neg, neg_sub]
      refine (hP nn).trans ?_
      rw [le_div_iff₀ hε0]
      nlinarith [norm_nonneg (nn : Ω), mul_nonneg hθ0 (norm_nonneg (nn : Ω))]
    · rw [norm_zero]; positivity
  calc ‖Dr i x + (if i = i' then (nn : Ω) - P nn else 0)‖ * ε ≤ θ * ‖(nn : Ω)‖ / ε * ε :=
        mul_le_mul_of_nonneg_right hnum hε0.le
    _ = θ * ‖(nn : Ω)‖ := by field_simp

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationMatrixNearIdentity

section InfLogJacobianNormBound

open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem infLogJacobianNorm_le_nnnorm_det (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (hKE : K ≤ E)
    (C₁ C'' : ValuationChart (normValuation Ω) K) (hLE : C₁.IsDominatedBy C'') {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d)
    (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < C''.infLogJacobianNorm)
    (hε1 : C''.infLogJacobianNorm ≤ 1) (hP : ∀ f : K, ‖P f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) (hDr : ∀ i (f : K), Dr i ⟨f, hKE f.2⟩ = d (chartIdxEquiv C₁ C'' i) f)
    (hb : ∀ i (g : E), ‖Dr i g‖₊ * C''.infLogJacobianNorm ≤ ‖(g : Ω)‖₊) :
    C₁.infLogJacobianNorm ≤ ‖det (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (nuInField C₁ j))‖₊ := by
  set ε : ℝ≥0 := C''.infLogJacobianNorm
  set e := chartIdxEquiv C₁ C''
  have hθ1 : θ < 1 := hθε.trans_le (by exact_mod_cast hε1)
  have hbR : ∀ i (g : E), ‖Dr i g‖ * ε ≤ ‖(g : Ω)‖ := fun i g => by exact_mod_cast hb i g
  rw [derivationMatrix_eq_mul_derivationCoeffMatrix hD C₁ C'' hd P hPE Dr, det_mul, nnnorm_mul]
  set c : ℝ≥0 := θ.toNNReal / ε
  have hεpos : (0 : ℝ≥0) < ε := by
    have : (0 : ℝ) < ε := hθ0.trans_lt hθε
    exact_mod_cast this
  have hc : c < 1 := by
    show θ.toNNReal / ε < 1
    rw [div_lt_one hεpos]
    exact (Real.toNNReal_lt_iff_lt_coe hθ0).2 hθε
  have hB := Desingularization.HenselianFunctions.DualNumberJacobian.nnnorm_det_eq_one_of_near_one (of fun i i' => Dr i ⟨P (coordInField C'' (e i')), hPE _⟩ / P (nuInField C'' (e i'))) c hc fun i i' => by
    have := norm_derivationMatrix_sub_one_le hKE C₁ C'' hd P hPE θ ε hθ0 hθε (by exact_mod_cast hε1) hP Dr hDr hbR i i'
    have h2 : ((‖Dr i ⟨P (coordInField C'' (e i')), hPE _⟩ / P (nuInField C'' (e i')) - (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i'‖₊ : ℝ≥0) : ℝ)
        ≤ ((c : ℝ≥0) : ℝ) := by
      simp only [coe_nnnorm, c, NNReal.coe_div, Real.coe_toNNReal _ hθ0]; exact this
    exact_mod_cast h2
  rw [hB, one_mul]
  set Jk : Matrix C₁.CoordinateIndex C₁.CoordinateIndex K :=
    of fun i' j => derivationCoeff hD C'' hd (e i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (e i') with hJk
  have hJm : (of fun i' j => P (derivationCoeff hD C'' hd (e i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (e i'))) =
      P.toRingHom.mapMatrix Jk := by ext; rfl
  rw [hJm, ← RingHom.map_det]
  have hPJ : ‖P.toRingHom Jk.det‖₊ = ‖((Jk.det : K) : Ω)‖₊ := by
    have h := Desingularization.HenselianFunctions.DualNumberJacobian.norm_eq_of_norm_sub_le_mul hθ1 (hP Jk.det)
    show ‖P Jk.det‖₊ = ‖((Jk.det : K) : Ω)‖₊
    exact NNReal.eq (by simpa using h)
  rw [hPJ]
  have hcoe : ((Jk.det : K) : Ω) = det (of fun i j => d (e j) (coordInField C₁ i) / C₁.logNormalizer i)ᵀ := by
    have h1 := RingHom.map_det (K.val : K →+* Ω) Jk
    rw [show ((Jk.det : K) : Ω) = (K.val : K →+* Ω) Jk.det from rfl, h1]
    congr 1
    ext i' j
    simp only [RingHom.mapMatrix_apply, map_apply, transpose_apply, of_apply, hJk]
    show ((derivationCoeff hD C'' hd (e i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (e i') : K) : Ω) = _
    push_cast
    rw [coe_derivationCoeff]
    have hn1 : C''.logNormalizer (e i') ≠ 0 := logNormalizer_ne_zero C'' _
    have hn2 : C₁.logNormalizer j ≠ 0 := logNormalizer_ne_zero C₁ _
    show d (e i') (coordInField C₁ j) / C''.logNormalizer (e i') / C₁.logNormalizer j * C''.logNormalizer (e i') = d (e i') (coordInField C₁ j) / C₁.logNormalizer j
    field_simp
  rw [hcoe, det_transpose]
  exact infLogJacobianNorm_le_of_isLogJacobian hLE ⟨e, d, coordInField C₁, hd, fun _ => rfl, rfl⟩

end Desingularization.LogResolution.PushedBall.DerivationExtension

end InfLogJacobianNormBound
