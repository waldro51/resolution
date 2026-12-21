module

public import Desingularization.LogResolution.AdditivePolynomials.IntegralSeries
public import Desingularization.LogResolution.AdditivePolynomials.BoundedCoefficients
public import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties

@[expose] public section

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
