module

public import Desingularization.LogResolution.AdditivePolynomials.IntegralSeries
public import Desingularization.LogResolution.AdditivePolynomials.BoundedCoefficients
public import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties
public import Desingularization.BoundedPowerSeries.IntegralSubstInverse
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesApprox
public import Desingularization.CompleteValuedFields.PolynomialApprox

@[expose] public section

section TaylorExpansionOfDeck

section TaylorCompletion

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma hasBoundedCoeffs_taylorCompleted (Y : DescentLevel p η t j hj κ) (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tayj x) := ⟨‖(x : P)‖, Y.tayj_le x⟩

lemma completeSpace_of_descentLevel (Y : DescentLevel p η t j hj κ) : CompleteSpace P :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph

noncomputable def evalTaylorHom (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.KKj →+* P :=
  haveI := completeSpace_of_descentLevel Y
  { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hasBoundedCoeffs_taylorCompleted Y x) (hasBoundedCoeffs_taylorCompleted Y y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hasBoundedCoeffs_taylorCompleted Y x) (hasBoundedCoeffs_taylorCompleted Y y) }

lemma evalTaylorHom_apply (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (x : Y.KKj) :
    evalTaylorHom Y hb x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x) := rfl

theorem exists_ringEquiv_eq_evalTsum_taylorCompleted (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (Y : DescentLevel p η t j hj κ) {b : Fin n → P}
    (hb : ∀ m, ‖b m‖ < 1) :
    ∃ g : P ≃+* P, (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧ ∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x) := by
  have := completeSpace_of_descentLevel Y
  have := Y.T.big.ac
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have hσ : ∀ x : Y.KKj, x ≠ 0 → ‖evalTaylorHom Y hb x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have h1 := Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ (norm_nonneg (x : P))
      (Y.tayj_le x)
    rw [Y.tayj_c] at h1
    have hx0 : 0 < ‖(x : P)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [evalTaylorHom_apply]
    calc _ ≤ ρ * ‖(x : P)‖ := h1
      _ < 1 * ‖(x : P)‖ := by gcongr
      _ = _ := one_mul _
  obtain ⟨g, hg1, hg2⟩ := hL P Y.T.big.sph Y.KKj (evalTaylorHom Y hb) hσ
  exact ⟨g, hg1, fun x => hg2 x⟩

end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma evalTsum_zero {σ : Type} (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
    have : (I.prod fun m e => (0 : σ → P) m ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
        (by simp [zero_pow (by simpa using hm)])
    rw [this, mul_zero]

lemma constantCoeff_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show (∑' I : Fin j →₀ ℕ, coeff I f * coeff 0 (I.prod fun m e => τ m ^ e)) = _
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  congr 1; funext I
  rw [coeff_zero_eq_constantCoeff_apply, map_finsuppProd]
  simp [map_pow]

lemma fiberCoeff_zero (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    fiberCoeff hj F 0 = fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J) F := by
  funext J
  simp [fiberCoeff]

lemma constantCoeff_fiberCoeff (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : constantCoeff (fiberCoeff hj F 0) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) F = _
  simp

lemma varsSubset_range_castLE (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range (Fin.castLE hj)) F := fun I hI m hm =>
  ⟨⟨m, hF I hI m hm⟩, rfl⟩

lemma evalTsum_eq_fiberCoeff_of_varsSubset (hj : j ≤ n) (b : Fin n → P) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b F = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => b (Fin.castLE hj m)) (fiberCoeff hj F 0) := by
  rw [evalTsum_of_varsSubset_range (Fin.castLE_injective hj) b F (varsSubset_range_castLE hj hF), fiberCoeff_zero]
  rfl

lemma evalTsum_extend_zero_eq_fiberCoeff (hj : j ≤ n) (a : Fin j → P) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) F = Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj F 0) := by
  rw [evalTsum_extend_zero (Fin.castLE_injective hj), fiberCoeff_zero]

lemma extend_zero_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) :
    Function.extend (Fin.castLE hj) a 0 (Fin.castLE hj m) = a m :=
  (Fin.castLE_injective hj).extend_apply _ _ _

lemma norm_extend_zero_lt_one (hj : j ≤ n) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (m : Fin n) :
    ‖Function.extend (Fin.castLE hj) a 0 m‖ < 1 := by
  by_cases hm : ∃ m', Fin.castLE hj m' = m
  · obtain ⟨m', rfl⟩ := hm
    rw [extend_zero_castLE]
    exact ha m'
  · rw [Function.extend_apply' _ _ _ hm]
    simp
end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end TaylorCompletion

section TaylorExpansionOfDeck

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

theorem residuePointMovedBy_of_ringEquiv (U : FramedSeriesSetting k p η j) {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m)
    (δ : U.AA ≃+* U.AA) (z : Fin m → P) (g : P ≃+* P) (hg : ∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖)
    (hgη : ∀ h : M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex h)) (hgK : ∀ c : U.AA, (c : P) ∈ U.K' → g (δ c) = c)
    (hiso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖) (hfix : ∀ x, δ ⟨η x, U.hL x⟩ = ⟨η x, U.hL x⟩) :
    ResiduePointMovedBy U H δ 0 z := by
  intro r c h hc hle
  set y : U.AA := ∑ s, c s * ⟨η (h s), U.hL _⟩ with hydef
  have hy' : (y : P) = ∑ s, (c s : P) * η (h s) := by rw [hydef]; push_cast; rfl
  have hy : ((δ y : U.AA) : P) = ∑ s, (δ (c s) : P) * η (h s) := by
    rw [hydef, map_sum]; push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hfix]; push_cast; rfl
  have h0 : ∀ s, Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin m → P) (H.ex (h s)) = η (h s) := fun s => by
    rw [evalTsum_zero, H.const]
  have hgy : g (δ y : P) = ∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex (h s)) := by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hgK _ (hc s), hgη]
  simp_rw [h0]
  rw [← hgy, ← hy]
  by_cases hy0 : ((δ y : U.AA) : P) = 0
  · rw [hy0, map_zero, sub_zero, norm_zero]; exact zero_lt_one
  · calc _ < ‖((δ y : U.AA) : P)‖ := hg _ hy0
      _ = ‖(y : P)‖ := hiso y
      _ ≤ 1 := by rw [hy']; exact hle

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n}

theorem evalTsum_taylorCompleted_eq_of_isTaylorExpansionOfDeck (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j) (hK : U.K' = Y.T.K')
    (hKj : Y.Kj = Y.T.K')
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (δ : U.AA ≃+* U.AA) (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hC : IsTaylorExpansionOfDeck Y U δ δ₁)
    (hbase : ∀ c : U.AA, (c : P) ∈ U.K' → (δ c : P) ∈ U.K') (b : Fin n → P)
    (hb : ∀ m, b (Fin.castLE hj m) = constantCoeff (δ₁ m)) (c : U.AA) (hc : (c : P) ∈ U.K')
    (x : Y.KKj) (hx : (x : P) = c) : Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x) = δ c := by
  have hxK : (x : P) ∈ Y.Kj := by rw [hKj, hx, ← hK]; exact hc
  have hmem : ((δ c : U.AA) : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← hK]; exact hbase c hc)
  have e1 := hC c x ⟨_, hmem⟩ hc hx rfl
  rw [evalTsum_eq_fiberCoeff_of_varsSubset hj b (hOnly x hxK)]
  have : (fun m => b (Fin.castLE hj m)) = fun m => constantCoeff (δ₁ m) := funext hb
  rw [this, ← constantCoeff_comp, e1, constantCoeff_fiberCoeff, Y.tayj_c]

theorem map_eq_evalTsum_seriesMap (Y : DescentLevel p η t j hj .top)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj) (g : P ≃+* P) (b : Fin n → P)
    (hgx : ∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)) (h : Y.S.M) :
    g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := by
  have := hgx ⟨_, hT2 h⟩
  rw [hT1 h ⟨_, hT2 h⟩ rfl] at this
  exact this

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end TaylorExpansionOfDeck

end TaylorExpansionOfDeck

section PolydiscAutomorphism

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma constantCoeff_formalPartialDeriv (b : Fin m) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show ((((0 : Fin m →₀ ℕ) b + 1 : ℕ) : P) * coeff (0 + Finsupp.single b 1) f) = _
  simp

lemma norm_det_linearPartMatrix_of_isPolydiscAutomorphism {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism cc) :
    ‖(Desingularization.PolydiscAutomorphisms.SubstitutionInverse.linearPartMatrix cc).det‖ = 1 := by
  have h2 := h.2
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian at h2
  rw [RingHom.map_det] at h2
  convert h2 using 3
  ext a b
  simp [Desingularization.PolydiscAutomorphisms.SubstitutionInverse.linearPartMatrix, RingHom.mapMatrix_apply, constantCoeff_formalPartialDeriv]

lemma isIntegralZeroConst_of_isPolydiscAutomorphism {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism cc) (h0 : ∀ l, constantCoeff (cc l) = 0) :
    Desingularization.PolydiscAutomorphisms.SubstitutionInverse.IsIntegralZeroConst cc := ⟨fun i I => (h.1 i).1 I, h0⟩

lemma supNorm_subst_of_isPolydiscAutomorphism {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism cc) (h0 : ∀ l, constantCoeff (cc l) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (subst cc f) = Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq (isIntegralZeroConst_of_isPolydiscAutomorphism h h0) (norm_det_linearPartMatrix_of_isPolydiscAutomorphism h) hf

lemma subst_sum_smul {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ l, constantCoeff (cc l) = 0) {r : ℕ}
    (c : Fin r → P) (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst cc (∑ s, c s • f s) = ∑ s, c s • subst cc (f s) := by
  have hs := hasSubst_of_constantCoeff_zero h0
  rw [← coe_substAlgHom hs, map_sum]
  simp only [map_smul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma fiberAt_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictToFiberAt hj 0 f = restrictToFiber (j := j) f := by
  ext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (fiberCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma hasBoundedCoeffs_hull_expansion (Y : DescentLevel p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.Hj.ex h) :=
  Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.hasBoundedCoeffs_of_isRestricted (Y.Hj.restr h)

theorem blockNorm_zero (Y : DescentLevel p η t j hj κ) {r : ℕ} (c : Fin r → P) (h : Fin r → Y.S.M) :
    blockNorm Y.S hj 0 c h = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Y.Hj.ex (h s)) := by
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Y.Hj.ex (h s)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_hull_expansion Y (h s))
  rw [← supNorm_subst_of_isPolydiscAutomorphism hcc hcc0 hGb, subst_sum_smul hcc0]
  simp_rw [hccΨ]
  unfold blockNorm
  simp_rw [fiberAt_zero]
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  refine (Equiv.iSup_comp (g := fun J => ‖coeff J (∑ s, c s • restrictToFiber (j := j) (Y.S.Φ (h s)))‖)
    (Finsupp.domCongr e).toEquiv).symm.trans ?_
  congr 1; funext I
  rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  simp only [map_sum, map_smul, hΨ]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

def trivialExtension (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : BigIsometricExtension k P where
  Q := P
  big := hP
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma map_trivialExtension_embedding (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {σ : Type} (f : MvPowerSeries σ P) :
    map ((trivialExtension hP).i : P →+* (trivialExtension hP).Q) f = f := by
  ext I; rfl

lemma norm_map_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := hg x hx
    have : g x = x + (g x - x) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h1)]
    exact max_eq_left h1.le

lemma evalTsum_zero_seriesMap (S : AlgClosedValuedFields.TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) (S.Φ h) = η h := by
  rw [evalTsum_zero, S.vc.const]; rfl

lemma exists_algEquiv_trivialOnGraded_eq_evalTsum (Y : DescentLevel p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)) ∧
      ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M),
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Y.Hj.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Y.Hj.ex (h s)) := by
  obtain ⟨g, h1, h2, h3⟩ := Y.Hj.trans (trivialExtension Y.T.big) z hz
  refine ⟨g, h1, fun h => ?_, fun r c h => ?_⟩
  · have := h2 h; rw [map_trivialExtension_embedding] at this; exact this
  · have := h3 r c h; simp only [map_trivialExtension_embedding] at this; exact this

theorem sameBlock_of_evalTsum_eq (Y : DescentLevel p η t j hj κ) (hP : IsometriesPermuteFibers Y.S hj) {z : Fin (n - j) → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) {bb : Fin n → P} (hbb : ∀ m, ‖bb m‖ < 1)
    (hQ : ∀ h : Y.S.M, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum bb (Y.S.Φ h)) :
    SameBlock Y.S hj 0 (fun m => bb (Fin.castLE hj m)) := by
  have := completeSpace_of_descentLevel Y
  obtain ⟨g, hgG, hgη, hgN⟩ := exists_algEquiv_trivialOnGraded_eq_evalTsum Y hz
  have hgη' : ∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum bb (Y.S.Φ h) := fun h => (hgη h).trans (hQ h)
  have hiso : ∀ x, ‖g x‖ = ‖x‖ := norm_map_of_trivialOnGraded hgG
  have h0 : ∀ m, ‖(0 : Fin n → P) m‖ < 1 := fun m => by simp
  have H0 : ∀ h : Y.S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (Y.S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum bb (Y.S.Φ h) := fun h => by
    rw [evalTsum_zero_seriesMap]; exact hgη' h
  have hblk := ((hP.1 g bb hiso hbb hgη').2 0 bb 0 bb h0 hbb h0 hbb H0 H0).2
  refine ⟨⟨fun m => by simp, fun m => hbb _, fun m => ?_⟩, fun r c h => ?_⟩
  · set tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hmem : ((tm : Y.S.M) : K) ∈ Y.T.B₀ := by
      rw [Y.B₀_eq]
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (baseMap Y.S hj m) = η tm := by
      rw [evalTsum_zero]; unfold baseMap; rw [constantCoeff_fiberCoeff, Y.S.vc.const]; rfl
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => bb (Fin.castLE hj m)) (baseMap Y.S hj m) = η tm := by
      unfold baseMap
      rw [← evalTsum_eq_fiberCoeff_of_varsSubset hj bb (Y.S.base ⟨Fin.castLE hj m, m.2⟩), ← hQ tm, Y.Hj.base tm hmem, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    rw [e1, e2]
  · have key := hblk r (fun s => g.symm (c s)) h
    simp only [AlgEquiv.apply_symm_apply] at key
    rw [key]
    show blockNorm Y.S hj 0 c h = blockNorm Y.S hj 0 _ h
    rw [blockNorm_zero, blockNorm_zero, ← hgN r (fun s => g.symm (c s)) h]
    simp only [AlgEquiv.apply_symm_apply]
end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end PolydiscAutomorphism

section FiniteCombination

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

def IsFiniteCombination (Y : DescentLevel p η t j hj κ) (Q : Y.S.M →+* P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (x : P) : Prop :=
  ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), G = ∑ s, c s • Y.Hj.ex (h s) ∧
    x = ∑ s, c s * Q (h s)

variable {Y : DescentLevel p η t j hj κ} {Q : Y.S.M →+* P}

lemma isFiniteCombination_C (a : P) : IsFiniteCombination Y Q (C a) a :=
  ⟨1, fun _ => a, fun _ => 1, by simp [smul_eq_C_mul], by simp⟩

lemma IsFiniteCombination.add {G G' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x x' : P} (h1 : IsFiniteCombination Y Q G x) (h2 : IsFiniteCombination Y Q G' x') :
    IsFiniteCombination Y Q (G + G') (x + x') := by
  obtain ⟨r, c, h, rfl, rfl⟩ := h1
  obtain ⟨r', c', h', rfl, rfl⟩ := h2
  exact ⟨r + r', Fin.append c c', Fin.append h h', by simp [Fin.sum_univ_add],
    by simp [Fin.sum_univ_add]⟩

lemma sum_finProdFinEquiv_symm {X : Type*} [AddCommMonoid X] {r r' : ℕ} (F : Fin r → Fin r' → X) :
    ∑ i : Fin (r * r'), F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 =
      ∑ s, ∑ s', F s s' := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => F q.1 q.2), Fintype.sum_prod_type]

lemma IsFiniteCombination.mul {G G' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x x' : P} (h1 : IsFiniteCombination Y Q G x) (h2 : IsFiniteCombination Y Q G' x') :
    IsFiniteCombination Y Q (G * G') (x * x') := by
  obtain ⟨r, c, h, rfl, rfl⟩ := h1
  obtain ⟨r', c', h', rfl, rfl⟩ := h2
  refine ⟨r * r', fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
    fun i => h (finProdFinEquiv.symm i).1 * h' (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · rw [sum_finProdFinEquiv_symm (fun s s' => (c s * c' s') • Y.Hj.ex (h s * h' s')), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul, smul_mul_smul_comm]
  · rw [sum_finProdFinEquiv_symm (fun s s' => (c s * c' s') * Q (h s * h' s')), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul]; ring

lemma IsFiniteCombination.neg {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x : P} (h1 : IsFiniteCombination Y Q G x) : IsFiniteCombination Y Q (-G) (-x) := by
  have := (isFiniteCombination_C (Y := Y) (Q := Q) (-1)).mul h1
  simpa using this

lemma IsFiniteCombination.sub {G G' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x x' : P} (h1 : IsFiniteCombination Y Q G x) (h2 : IsFiniteCombination Y Q G' x') :
    IsFiniteCombination Y Q (G - G') (x - x') := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

lemma isFiniteCombination_expansion (h : Y.S.M) : IsFiniteCombination Y Q (Y.Hj.ex h) (Q h) :=
  ⟨1, fun _ => 1, fun _ => h, by simp, by simp⟩

lemma isFiniteCombination_finsupp_sum (c : Y.S.M →₀ P) :
    IsFiniteCombination Y Q (c.sum fun i a => a • Y.Hj.ex i) (c.sum fun i a => a * Q i) := by
  classical
  let e := c.support.equivFin
  refine ⟨c.support.card, fun s => c (e.symm s), fun s => e.symm s, ?_, ?_⟩
  · rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun i : c.support => c i • Y.Hj.ex i)).symm
  · rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun i : c.support => c i * Q i)).symm

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

theorem exists_evalTsum_expansion_eq_of_norm_le_supNorm (Y : DescentLevel p η t j hj κ) (Q : Y.S.M →+* P)
    (hQ : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M),
      ‖∑ s, c s * Q (h s)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Y.Hj.ex (h s))) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) := by
  have := completeSpace_of_descentLevel Y
  have hb : ∀ G x, IsFiniteCombination Y Q G x → ‖x‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := by
    rintro G x ⟨r, c, h, rfl, rfl⟩; exact hQ r c h
  have hX : ∀ l, ∃ x, IsFiniteCombination Y Q (X l) x := by
    intro l
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Y.Hj.coord l)
    exact ⟨_, hc ▸ isFiniteCombination_finsupp_sum c⟩
  choose z hz using hX
  have hz1 : ∀ l, ‖z l‖ ≤ 1 := fun l => (hb _ _ (hz l)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l).le
  have hpoly : ∀ q : MvPolynomial (Fin (n - j)) P,
      IsFiniteCombination Y Q (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (MvPolynomial.eval z q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using isFiniteCombination_C a
    | add p q hp hq => simpa using hp.add hq
    | mul_X p l hp => simpa using hp.mul (hz l)
  refine ⟨z, hz1, fun h => ?_⟩
  by_contra hne
  have hd : 0 < ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set ε := ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)‖ / 2 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨q, hq⟩ := Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.exists_mvPolynomial_coeff_approx (Y.Hj.ex h) (Y.Hj.restr h) hε
  have hdiff : ∀ I, ‖coeff I (Y.Hj.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P))‖ ≤ ε := fun I => by
    rw [map_sub, MvPolynomial.coeff_coe]; exact (hq I).2.le
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (Y.Hj.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le hdiff
  have r1 : ‖Q h - MvPolynomial.eval z q‖ ≤ ε := (hb _ _ ((isFiniteCombination_expansion h).sub (hpoly q))).trans hsup
  have r2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) - MvPolynomial.eval z q‖ ≤ ε := by
    rw [← Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.evalTsum_coe, ← Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hz1 (Y.Hj.restr h)
      (Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.isRestricted_coe q)]
    exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le hz1 hε.le hdiff
  have : ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)‖ ≤ ε := by
    have e : Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = (Q h - MvPolynomial.eval z q) -
        (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) - MvPolynomial.eval z q) := by ring
    rw [e]
    have := IsUltrametricDist.norm_add_le_max (Q h - MvPolynomial.eval z q)
      (-(Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) - MvPolynomial.eval z q))
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le r1 r2)
  linarith

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end FiniteCombination

section BlockNorm

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma norm_coeff_seriesMap_le (Y : DescentLevel p η t j hj κ) (h : Y.S.M) (I : Fin n →₀ ℕ) :
    ‖coeff I (Y.S.Φ h)‖ ≤ ‖η h‖ := Y.S.vc.contr h I

lemma hasBoundedCoeffs_seriesMap (Y : DescentLevel p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S.Φ h) := ⟨_, norm_coeff_seriesMap_le Y h⟩

noncomputable def pointHom (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.S.M →+* P :=
  haveI := completeSpace_of_descentLevel Y
  { toFun := fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hasBoundedCoeffs_seriesMap Y x) (hasBoundedCoeffs_seriesMap Y y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hasBoundedCoeffs_seriesMap Y x) (hasBoundedCoeffs_seriesMap Y y) }

lemma pointHom_apply (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (h : Y.S.M) :
    pointHom Y hb h = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := rfl

lemma hasBoundedCoeffs_fiberAt_seriesMap (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (h : Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj a (Y.S.Φ h)) := by
  refine ⟨‖η h‖, fun I => ?_⟩
  exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le (fun m => (ha m).le) (norm_nonneg _) fun J => norm_coeff_seriesMap_le Y h _

lemma norm_sum_mul_evalTsum_extend_zero_le_blockNorm (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {r : ℕ}
    (c : Fin r → P) (h : Fin r → Y.S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ (h s))‖ ≤ blockNorm Y.S hj a c h := by
  unfold blockNorm
  have hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj a (Y.S.Φ (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt_seriesMap Y ha (h s))
  refine le_trans (le_of_eq ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hB 0)
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, evalTsum_extend_zero_eq_fiberCoeff, smul_eq_mul]
  rfl

theorem exists_evalTsum_expansion_eq_of_sameBlock (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (hs : SameBlock Y.S hj 0 a) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ h) := by
  have ha : ∀ m, ‖a m‖ < 1 := hs.1.2.1
  have hb := norm_extend_zero_lt_one hj ha
  obtain ⟨z, hz, hQ⟩ := exists_evalTsum_expansion_eq_of_norm_le_supNorm Y (pointHom Y hb) fun r c h => by
    simp only [pointHom_apply]
    exact (norm_sum_mul_evalTsum_extend_zero_le_blockNorm Y ha c h).trans (le_of_eq (by rw [← hs.2 r c h, blockNorm_zero]))
  exact ⟨z, hz, fun h => (hQ h).symm⟩

theorem distLtOne_evalTsum_seriesMap (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : Y.S.M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) := by
  have := completeSpace_of_descentLevel Y
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have := Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ (norm_nonneg _) (norm_coeff_seriesMap_le Y h)
  rw [Y.S.vc.const] at this
  exact this

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end BlockNorm
