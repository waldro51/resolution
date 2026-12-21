module

public import Desingularization.LogResolution.AdditivePolynomials.JoinCoordinates
public import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
public import Desingularization.LogResolution.AdditivePolynomials.SeparatingPBasis
public import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
public import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis

@[expose] public section

section ModelPoints

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k : Type u} [Field k] {p : ℕ}
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

structure ModelPointsCondition (S : TangentModelData p η t j) : Prop where
  uniq : ∀ b c : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → (∀ h : S.M, Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ h)) → b = c
  ex : ∀ Q : S.M →ₐ[k] P, Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => η h) Q → ∃ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)
  near : ∀ a : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h))

variable [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]

theorem modelPointsCondition_of_existsVirtualCoordinatesPolydisc (hD0 : ExistsVirtualCoordinatesPolydisc k p) (hTS : ThickOfPowMem k p) {v : Valuation K ℝ≥0} (G : GroundField p K v)
    (hV : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1) (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hiso : ∀ g, ‖η g‖ = v g)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : TangentModelData p η t j) :
    ModelPointsCondition S := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, hx, -⟩ := Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis.exists_isPBasis_intermediateField_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hFK : HasFinitePBasis K := ⟨n, t, ht⟩
  set w : Valuation S.M ℝ≥0 := v.comap (algebraMap S.M K) with hw
  have hVM : IsPFiniteValued k w := by
    refine ⟨fun c hc => ?_, ⟨n, x, hx⟩, ?_⟩
    · rw [hw, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
      apply NNReal.coe_injective
      rw [← hiso, η.commutes]; exact hP.triv c hc
    · obtain ⟨x0, h0, h1⟩ := hV
      refine ⟨⟨x0 ^ p ^ S.a, S.pow_mem x0⟩, ?_, ?_⟩
      · rw [hw, Valuation.comap_apply]
        show v (x0 ^ p ^ S.a) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ h0
      · rw [hw, Valuation.comap_apply]
        show v (x0 ^ p ^ S.a) ≠ 1
        rw [map_pow]; intro h2; apply h1
        have hn : p ^ S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
        have h3 : ((v x0 : ℝ)) ^ p ^ S.a = 1 := by exact_mod_cast h2
        have h4 := (pow_eq_one_iff_of_nonneg (v x0).2 hn).1 h3
        exact NNReal.coe_eq_one.1 h4
  have hTk : HasBoundedDerivations k v := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.thick_of_finitePBasis k K p v hFK hT
  have hTM : HasBoundedDerivations k w := hTS K v hFK hTk S.M S.a S.pow_mem
  have hisoM : ∀ g : S.M, ‖(η.comp S.M.val) g‖ = w g := fun g => hiso g
  obtain ⟨-, hall⟩ := hD0 S.M w hVM hTM n x hx P hP (η.comp S.M.val) hisoM
  obtain ⟨hQ, hrc⟩ := hall S.Φ S.vc
  refine ⟨fun b c hb hc heq => ?_, fun Q hN => ?_, fun a ha => ?_⟩
  · obtain ⟨Q, -, hQb, hN, -⟩ := hrc b hb
    exact (hQ Q hN).unique ⟨hb, hQb⟩ ⟨hc, fun h => (hQb h).trans (heq h)⟩
  · obtain ⟨b, ⟨hb, hQb⟩, -⟩ := hQ Q hN
    exact ⟨b, hb, hQb⟩
  · obtain ⟨Q, -, hQa, hN, -⟩ := hrc a ha
    have : (fun h : S.M => Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) = ⇑Q := funext fun h => (hQa h).symm
    rw [this]; exact hN

end

section
variable {k : Type u} [Field k] {p : ℕ}
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

noncomputable def mapAlgHom (g : P ≃ₐ[k] P) (σ : Type) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

noncomputable def mapIsometry (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (S : TangentModelData p η t j) :
    TangentModelData p ((g : P →ₐ[k] P).comp η) t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := (mapAlgHom g (Fin n)).comp S.Φ
  vc :=
    { const := fun h => by
        show constantCoeff (map (g : P →+* P) (S.Φ h)) = g (η h)
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          S.vc.const h]; rfl
      contr := fun h I => by
        show ‖coeff I (map (g : P →+* P) (S.Φ h))‖ ≤ ‖g (η h)‖
        rw [coeff_map]
        show ‖g (coeff I (S.Φ h))‖ ≤ ‖g (η h)‖
        rw [hg, hg]; exact S.vc.contr h I
      gen := fun N m c hc => by
        obtain ⟨r, h, a, ha, hco⟩ := S.vc.gen N m c hc
        refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI => ?_⟩
        · show ‖g (a s)‖ * ‖g (η (h s))‖ ≤ c
          rw [hg, hg]; exact ha s
        · have e1 := hco I hI
          show coeff I (∑ s, g (a s) • map (g : P →+* P) (S.Φ (h s))) = coeff I (X m)
          have e2 : coeff I (∑ s, g (a s) • map (g : P →+* P) (S.Φ (h s))) =
              g (coeff I (∑ s, a s • S.Φ (h s))) := by
            simp only [map_sum, coeff_smul, coeff_map, map_mul]; rfl
          rw [e2, e1, coeff_X]
          split_ifs <;> simp }
  base := fun m I hI => S.base m I (by
    intro h0; apply hI
    show coeff I (map (g : P →+* P) (S.Φ _)) = 0
    rw [coeff_map, h0, map_zero])

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

theorem exists_isPolydiscAutomorphism_map_seriesMap (hTC : TangentModelsDifferByTriangularAut k p) {v : Valuation K ℝ≥0} (G : GroundField p K v)
    (hV : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1) (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hiso : ∀ g, ‖η g‖ = v g)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : TangentModelData p η t j)
    (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) :
    ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
      (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) ∧
      ∀ h : S.M, map (g : P →+* P) (S.Φ h) = subst τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (S.Φ h)) := by
  obtain ⟨-, h2⟩ := hTC K P v G η hV hT hiso hsm n t j hj hP ht
  obtain ⟨Q, S1, hM, -, hQ, hΦ1⟩ := h2 S a ha
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hQg : Q = (g : P →ₐ[k] P).comp η := by
    apply AlgHom.ext; intro x
    have e1 : Q (x ^ p ^ S.a) = g (η (x ^ p ^ S.a)) := by
      have := hQ ⟨x ^ p ^ S.a, S.pow_mem x⟩
      rw [hga ⟨x ^ p ^ S.a, S.pow_mem x⟩]; exact this
    rw [map_pow, map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char_pow] at e1
    rw [AlgHom.comp_apply]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 e1)
  subst hQg
  have hiso' : ∀ x, ‖((g : P →ₐ[k] P).comp η) x‖ = v x := fun x => by
    rw [AlgHom.comp_apply]; exact (hg _).trans (hiso x)
  obtain ⟨h1, -⟩ := hTC K P v G ((g : P →ₐ[k] P).comp η) hV hT hiso'
    (Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η (g : P →ₐ[k] P) hg hsm) n t j hj hP ht
  obtain ⟨τ, τu, hτ, hτu, h0, htri, hfor⟩ := h1 S1 (mapIsometry g hg S) hM.symm
  refine ⟨τ, τu, hτ, hτu, h0, htri, fun h => ?_⟩
  have hmem : (h : K) ∈ S1.M := by rw [hM]; exact h.2
  have e2 := hfor ⟨h, hmem⟩ h rfl
  rw [hΦ1 h ⟨h, hmem⟩ rfl] at e2
  exact e2

variable [CompleteSpace P]

theorem map_evalTsum_of_map_eq_subst_comp {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0)
    {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hform : map (g : P →+* P) F = subst τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) F)) {b : Fin n → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    g (Desingularization.NonarchimedeanAnalysis.evalTsum b F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a m + Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b i)) (τ m)) F := by
  have hgb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (b i) := fun i => by rw [hg]; exact hb i
  rw [map_evalTsum g hg hb hF, hform, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0,
    evalTsum_comp hτ hgb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst ha hF), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ hgb) hF]

end
end Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates

end ModelPoints

section FiberSumEvaluation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

theorem exists_polydisc_map_evalTsum_seriesMap (hTC : TangentModelsDifferByTriangularAut k p) {v : Valuation K ℝ≥0} (G : GroundField p K v) (hV : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1)
    (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hiso : ∀ g, ‖η g‖ = v g) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : TangentModelData p η t j)
    (D : ModelPointsCondition S) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) :
    ∃ θ : (Fin n → P) → (Fin n → P),
      (∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ b) ∧ ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ b) (S.Φ h)) ∧
      (∀ b b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) → b' = θ b) ∧
      ∀ b c, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
        ∀ m, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m)) := by
  obtain ⟨τ, τu, hτ, hτu, h0, htri, hform⟩ := exists_isPolydiscAutomorphism_map_seriesMap hTC G hV hT hiso hsm hP hj ht S g hg a ha hga
  set θ : (Fin n → P) → (Fin n → P) := fun b m => a m + Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b i)) (τ m) with hθ
  have hgb : ∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (b i) := fun b hb i => by
    rw [hg]; exact hb i
  have hin : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ b) := fun b hb m =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ha m) (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ (hgb b hb) m))
  have hev : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ b) (S.Φ h) :=
    fun b hb h => map_evalTsum_of_map_eq_subst_comp hτ h0 ha g hg (hasBoundedCoeffs_seriesMap S h) (hform h) hb
  have hbase : ∀ b m, θ b (Fin.castLE hj m) =
      a (Fin.castLE hj m) + Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b (Fin.castLE hj i))) (τu m) := by
    intro b m
    simp only [hθ]
    rw [htri m, evalTsum_baseToAll]
  refine ⟨θ, fun b hb => ⟨hin b hb, hev b hb⟩,
    fun b b' hb hb' hbb => D.uniq _ _ hb' (hin b hb) (fun h => (hbb h).symm.trans (hev b hb h)),
    fun b c hb hc => ⟨fun hbc m => ?_, fun hθbc m => ?_⟩⟩
  · rw [hbase, hbase]
    congr 2
    funext i
    rw [hbc i]
  · obtain ⟨σ', hσ, hσ1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτu
    have hrec : ∀ z : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ m, z m = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (τu i)) (σ' m) := by
      intro z hz m
      rw [← evalTsum_comp hτu hz (hσ.1 m).1.hasBoundedCoeffs, hσ1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hzb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (b (Fin.castLE hj i)) := fun i => hgb b hb _
    have hzc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (c (Fin.castLE hj i)) := fun i => hgb c hc _
    have heq : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b (Fin.castLE hj i))) (τu i)) =
        fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (c (Fin.castLE hj i))) (τu i) := by
      funext i
      have := hθbc i
      rw [hbase, hbase] at this
      exact add_left_cancel this
    have hgbc : g (b (Fin.castLE hj m)) = g (c (Fin.castLE hj m)) := by
      have e1 := hrec _ hzb m
      have e2 := hrec _ hzc m
      rw [e1, e2, heq]
    exact g.injective hgbc

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

omit [Algebra k P] in
lemma evalTsum_sum_smul {σ : Type} [LinearOrder σ] [Finite σ] {w : σ → P} (hw : ∀ m, ‖w m‖ < 1)
    {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries σ P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum w (f s) := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_sum, coeff_smul, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum (fun s _ => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hw (hf s)).mul_left (c s))]
  congr 1
  funext s
  exact tsum_mul_left

lemma evalTsum_sum_smul_fiberAt (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P}
    (hw : ∀ v, ‖w v‖ < 1) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (∑ s, c s • restrictToFiberAt hj y (S.Φ (h s))) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) (S.Φ (h s)) := by
  rw [evalTsum_sum_smul hw c _ fun s => hasBoundedCoeffs_fiberAt hj hy (hasBoundedCoeffs_seriesMap S _)]
  congr 1
  funext s
  rw [evalTsum_fiberAt hj hy hw (hasBoundedCoeffs_seriesMap S _)]

lemma hasBoundedCoeffs_sum_smul_fiberAt (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj y (S.Φ (h s))) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj hy (hasBoundedCoeffs_seriesMap S _))

lemma norm_sum_mul_evalTsum_joinCoords_le_blockNorm (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P}
    (hw : ∀ v, ‖w v‖ < 1) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) (S.Φ (h s))‖ ≤ blockNorm S hj y c h := by
  unfold blockNorm
  rw [← evalTsum_sum_smul_fiberAt S hj hy hw c h]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hw m).le) _ (hasBoundedCoeffs_sum_smul_fiberAt S hj hy c h)

lemma blockNorm_le_of_forall_norm_le (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {r : ℕ}
    (c : Fin r → P) (h : Fin r → S.M) {W : ℝ}
    (hW : ∀ w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ v, ‖w v‖ < 1) → ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) (S.Φ (h s))‖ ≤ W) :
    blockNorm S hj y c h ≤ W := by
  unfold blockNorm
  exact supNorm_le_of_forall_norm_evalTsum_le hP (hasBoundedCoeffs_sum_smul_fiberAt S hj hy c h) fun w hw => by
    rw [evalTsum_sum_smul_fiberAt S hj hy hw c h]
    exact hW w hw

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

omit [CompleteSpace P] in
lemma map_sum_mul (g : P ≃ₐ[k] P) {r : ℕ} (x e : Fin r → P) :
    g (∑ s, x s * e s) = ∑ s, g (x s) * g (e s) := by
  simp [map_sum, map_mul]

theorem blockNorm_image_eq (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p η t j) (hj : j ≤ n) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (θ θ' : (Fin n → P) → (Fin n → P))
    (hθ : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ b) ∧ ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ b) (S.Φ h))
    (hθu : ∀ b b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) → b' = θ b)
    (hθi : ∀ b c, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
        ∀ m, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m)))
    (hθ' : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ' b) ∧ ∀ h : S.M, g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ' b) (S.Φ h))
    (b : Fin n → P) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (r : ℕ) (x : Fin r → P) (h : Fin r → S.M) :
    blockNorm S hj (fun m => θ b (Fin.castLE hj m)) (fun s => g (x s)) h =
      blockNorm S hj (fun m => b (Fin.castLE hj m)) x h := by
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => b (Fin.castLE hj m) := fun m => hb _
  have hy' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => θ b (Fin.castLE hj m) := fun m => (hθ b hb).1 _
  apply le_antisymm
  · apply blockNorm_le_of_forall_norm_le hP S hj hy'
    intro w' hw'
    set c' := joinCoords hj (fun m => θ b (Fin.castLE hj m)) w'
    have hc' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' := norm_joinCoords_lt_one hj hy' hw'
    obtain ⟨hcs, hevs⟩ := hθ' c' hc'
    set cs := θ' c'
    have hgs : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum cs (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (S.Φ h) := fun h => by
      rw [← hevs h, AlgEquiv.apply_symm_apply]
    have hθcs : c' = θ cs := hθu cs c' hcs hc' hgs
    have hbase : ∀ m, b (Fin.castLE hj m) = cs (Fin.castLE hj m) :=
      (hθi b cs hb hcs).2 fun m => by
        rw [← hθcs]
        exact (joinCoords_castLE hj (fun m => θ b (Fin.castLE hj m)) w' m).symm
    have hcsj : cs = joinCoords hj (fun m => b (Fin.castLE hj m)) (fun v => cs v.1) := by
      conv_lhs => rw [← joinCoords_self hj cs]
      congr 1
      funext m
      exact (hbase m).symm
    have e : ∑ s, g (x s) * Desingularization.NonarchimedeanAnalysis.evalTsum c' (S.Φ (h s)) = g (∑ s, x s * Desingularization.NonarchimedeanAnalysis.evalTsum cs (S.Φ (h s))) := by
      rw [map_sum_mul]
      congr 1
      funext s
      rw [hgs]
    rw [e, hg]
    have hle := norm_sum_mul_evalTsum_joinCoords_le_blockNorm S hj hy (w := fun v => cs v.1) (fun v => hcs _) x h
    rwa [← hcsj] at hle
  · apply blockNorm_le_of_forall_norm_le hP S hj hy
    intro w hw
    set c := joinCoords hj (fun m => b (Fin.castLE hj m)) w
    have hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c := norm_joinCoords_lt_one hj hy hw
    obtain ⟨hθc, hevc⟩ := hθ c hc
    have hbase : ∀ m, θ c (Fin.castLE hj m) = θ b (Fin.castLE hj m) :=
      (hθi c b hc hb).1 fun m => joinCoords_castLE hj (fun m => b (Fin.castLE hj m)) w m
    have hcj : θ c = joinCoords hj (fun m => θ b (Fin.castLE hj m)) (fun v => θ c v.1) := by
      conv_lhs => rw [← joinCoords_self hj (θ c)]
      congr 1
      funext m
      exact hbase m
    have e : g (∑ s, x s * Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ (h s))) = ∑ s, g (x s) * Desingularization.NonarchimedeanAnalysis.evalTsum (θ c) (S.Φ (h s)) := by
      rw [map_sum_mul]
      congr 1
      funext s
      rw [hevc]
    rw [← hg, e]
    have hle := norm_sum_mul_evalTsum_joinCoords_le_blockNorm S hj hy' (w := fun v => θ c v.1) (fun v => hθc _) (fun s => g (x s)) h
    rwa [← hcj] at hle

end
end Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates

end FiberSumEvaluation

section FiberPermutation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates

theorem isometriesPermuteFibersOfSeparatingBasis_of_tangentModels {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTC : TangentModelsDifferByTriangularAut k p) (hD0 : ExistsVirtualCoordinatesPolydisc k p) (hTS : ThickOfPowMem k p) : IsometriesPermuteFibersOfSeparatingBasis k p := by
  intro K P _ _ _ _ _ v G η hV hT hiso hsm n t j hj S hP ht
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have D := modelPointsCondition_of_existsVirtualCoordinatesPolydisc hD0 hTS G hV hT hiso hsm hP hj ht S
  refine ⟨fun g a hg ha hga => ?_, D.uniq, D.ex⟩
  obtain ⟨θ, hθ, hθu, hθi⟩ := exists_polydisc_map_evalTsum_seriesMap hTC G hV hT hiso hsm hP hj ht S D g hg a ha hga
  have hNear : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => η h) ((g.symm : P →ₐ[k] P).comp (η.comp S.M.val)) := by
    obtain ⟨c0, hc0, hle⟩ := D.near a ha
    refine ⟨c0, hc0, fun h => ?_⟩
    have h1 := hle h
    simp only at h1
    rw [← hga h] at h1
    show ‖g.symm (η h) - η h‖ ≤ c0 * ‖η h‖
    calc ‖g.symm (η h) - η h‖ = ‖g (g.symm (η h) - η h)‖ := (hg _).symm
      _ = ‖η h - g (η h)‖ := by rw [map_sub, AlgEquiv.apply_symm_apply]
      _ = ‖g (η h) - η h‖ := norm_sub_rev _ _
      _ ≤ c0 * ‖η h‖ := h1
  obtain ⟨as, has, hgas⟩ := D.ex _ hNear
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
    rw [← hg (g.symm x), AlgEquiv.apply_symm_apply]
  obtain ⟨θ', hθ', -, -⟩ :=
    exists_polydisc_map_evalTsum_seriesMap hTC G hV hT hiso hsm hP hj ht S D g.symm hgs as has (fun h => hgas h)
  refine ⟨fun b hb => ⟨θ b, (hθ b hb).1, (hθ b hb).2⟩,
    fun b b' c c' hb hb' hc hc' hbb hcc => ?_⟩
  obtain rfl := hθu b b' hb hb' hbb
  obtain rfl := hθu c c' hc hc' hcc
  exact ⟨hθi b c hb hc, fun r x h => blockNorm_image_eq hP S hj g hg θ θ' hθ hθu hθi hθ' b hb r x h⟩

end Desingularization.LogResolution.AnalyticFrames

end FiberPermutation
