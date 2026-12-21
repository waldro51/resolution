module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.SeeEquivalence

@[expose] public section

section DegreeBounds

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderNumericalProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem sum_mem_and_toFun_sum_mul_le {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {ι : Type*} (s : Finset ι) (x : ι → K)
    {c B : ℝ} (hc0 : 0 ≤ c) (hB : 0 ≤ B) (h : ∀ i ∈ s, x i ∈ R ∧ w.v (x i) * c ≤ B) :
    (∑ i ∈ s, x i) ∈ R ∧ w.v (∑ i ∈ s, x i) * c ≤ B := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact ⟨zero_mem _, by rw [toFun_zero hc, zero_mul]; exact hB⟩
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨h3, h4⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨add_mem h3 h1, ?_⟩
    have hmax := w.add _ (hc.1 h3) _ (hc.1 h1)
    calc w.v (x a + ∑ i ∈ s, x i) * c ≤ max (w.v (x a)) (w.v (∑ i ∈ s, x i)) * c :=
          mul_le_mul_of_nonneg_right hmax hc0
      _ = max (w.v (x a) * c) (w.v (∑ i ∈ s, x i) * c) := max_mul_of_nonneg _ _ hc0
      _ ≤ B := max_le h4 h2

theorem degree_le_of_add_eq {σ : Type} {d d₁ d₂ : σ →₀ ℕ} (hp : d₁ + d₂ = d) :
    Finsupp.degree d₁ ≤ Finsupp.degree d := by
  rw [← hp, map_add]
  exact Nat.le_add_right _ _

theorem coeff_mul_mem_and_toFun_mul_pow_le {σ : Type} {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {P U : MvPowerSeries σ K}
    (hP : HasCoeffsIn (R : Set K) P) (hU : HasCoeffsIn (R : Set K) U) {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (d : σ →₀ ℕ) (h : ∀ d₁ d₂, d₁ + d₂ = d → w.v (coeff d₁ P) * r ^ Finsupp.degree d₁ ≤ B) :
    coeff d (P * U) ∈ R ∧ w.v (coeff d (P * U)) * r ^ Finsupp.degree d ≤ B := by
  classical
  rw [coeff_mul]
  refine sum_mem_and_toFun_sum_mul_le hc _ _ (pow_nonneg hr0 _) hB fun p hp => ⟨mul_mem (hP _) (hU _), ?_⟩
  have hd' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [w.mul _ (hc.1 (hP _)) _ (hc.1 (hU _)), ← hd', map_add, pow_add]
  have h1 := h p.1 p.2 hd'
  have h2 : w.v (coeff p.2 U) ≤ 1 := (hc.2 _ (hU _)).1
  have h3 : r ^ Finsupp.degree p.2 ≤ 1 := pow_le_one₀ hr0 hr1
  have h4 := w.nonneg (coeff p.2 U)
  have h7 : 0 ≤ r ^ Finsupp.degree p.2 := pow_nonneg hr0 _
  calc w.v (coeff p.1 P) * w.v (coeff p.2 U) * (r ^ Finsupp.degree p.1 * r ^ Finsupp.degree p.2)
      = (w.v (coeff p.1 P) * r ^ Finsupp.degree p.1) * (w.v (coeff p.2 U) * r ^ Finsupp.degree p.2) := by ring
    _ ≤ B * 1 := mul_le_mul h1 (mul_le_one₀ h2 h7 h3) (mul_nonneg h4 h7) hB
    _ = B := mul_one B

theorem le_of_forall_mul_pow_le {a t : ℝ} (N : ℕ) (h : ∀ r : ℝ, 0 ≤ r → r < 1 → a * r ^ N ≤ t) : a ≤ t := by
  have hc : Filter.Tendsto (fun r : ℝ => a * r ^ N) (nhdsWithin 1 (Set.Iio 1)) (nhds (a * 1 ^ N)) :=
    ((continuous_const.mul (continuous_pow N)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, mul_one] at hc
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact h r hr.1.le hr.2

theorem monotone_and_le_of_attained_bounds {σ : Type} (P : Set K) (a : K → (σ →₀ ℕ) → ℝ) (ha : ∀ f d, 0 ≤ a f d) (D : ℕ → ℝ) (B : ℝ → ℝ)
    (hD : ∀ n, (∀ f ∈ P, ∀ d, Finsupp.degree d ≤ n → a f d ≤ D n) ∧
      ∃ f ∈ P, ∃ d, Finsupp.degree d ≤ n ∧ a f d = D n)
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → (∀ f ∈ P, ∀ d, a f d * r ^ Finsupp.degree d ≤ B r) ∧
      ∃ f ∈ P, ∃ d, a f d * r ^ Finsupp.degree d = B r) :
    Monotone D ∧ (∀ n, D n ≤ B 1) ∧ B 0 = D 0 ∧
    (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, D n * r ^ n ≤ B r) ∧ ∃ n, D n * r ^ n = B r) ∧
    (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → B r ≤ B r') ∧
    (∀ t, (∀ r, 0 ≤ r → r < 1 → B r ≤ t) → B 1 ≤ t) := by
  have D0 : ∀ n, 0 ≤ D n := fun n => by
    obtain ⟨f, -, d, -, e⟩ := (hD n).2
    rw [← e]
    exact ha f d
  refine ⟨fun n m hnm => ?_, fun n => ?_, ?_, fun r hr0 hr1 => ⟨fun n => ?_, ?_⟩, fun r r' hr0 hrr hr1 => ?_,
    fun t ht => ?_⟩
  · obtain ⟨f, hf, d, hd, e⟩ := (hD n).2
    rw [← e]
    exact (hD m).1 f hf d (hd.trans hnm)
  · obtain ⟨f, hf, d, -, e⟩ := (hD n).2
    have h1 := (hB 1 zero_le_one le_rfl).1 f hf d
    rw [one_pow, mul_one] at h1
    rw [← e]
    exact h1
  · apply le_antisymm
    · obtain ⟨f, hf, d, e⟩ := (hB 0 le_rfl zero_le_one).2
      rw [← e]
      by_cases hd : Finsupp.degree d = 0
      · rw [hd, pow_zero, mul_one]
        exact (hD 0).1 f hf d hd.le
      · rw [zero_pow hd, mul_zero]
        exact D0 0
    · obtain ⟨f, hf, d, hd, e⟩ := (hD 0).2
      have h1 := (hB 0 le_rfl zero_le_one).1 f hf d
      rw [Nat.le_zero.1 hd, pow_zero, mul_one] at h1
      rw [← e]
      exact h1
  · obtain ⟨f, hf, d, hd, e⟩ := (hD n).2
    rw [← e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd) (ha f d)).trans
      ((hB r hr0 hr1).1 f hf d)
  · obtain ⟨f, hf, d, e⟩ := (hB r hr0 hr1).2
    refine ⟨Finsupp.degree d, le_antisymm ?_ ?_⟩
    · obtain ⟨f', hf', d', hd', e'⟩ := (hD (Finsupp.degree d)).2
      rw [← e']
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd') (ha f' d')).trans
        ((hB r hr0 hr1).1 f' hf' d')
    · rw [← e]
      exact mul_le_mul_of_nonneg_right ((hD _).1 f hf d le_rfl) (pow_nonneg hr0 _)
  · obtain ⟨f, hf, d, e⟩ := (hB r hr0 (hrr.trans hr1)).2
    rw [← e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrr _) (ha f d)).trans
      ((hB r' (hr0.trans hrr) hr1).1 f hf d)
  · obtain ⟨f, hf, d, e⟩ := (hB 1 zero_le_one le_rfl).2
    rw [one_pow, mul_one] at e
    rw [← e]
    exact le_of_forall_mul_pow_le (Finsupp.degree d) fun r hr0 hr1 =>
      ((hB r hr0 hr1.le).1 f hf d).trans (ht r hr0 hr1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderNumericalProperties

end DegreeBounds

section LogTaylorTranslation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderNumericalProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isPoint_of_mem (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s) :
    BirationalSubalgebras.IsPoint R := by
  obtain ⟨⟨S, -, -, hch, e⟩, -⟩ := (L.localResolutionHypotheses.nv K j F F.X s F.var F.inv hs.1 hs.2.1).1
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, hRA⟩

theorem exists_isLogTaylorTranslation (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s)
    (c : LogCoordinates R (pullback F.X F.π R)) :
    ∃ τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K, (∀ f, constantCoeff (τ f) = f) ∧
      IsLogTaylorTranslation c 1 τ ∧ ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ, h0, hT, hR'⟩ := (L.taylorPt K (pullback F.X F.π) R (isPoint_of_mem L hs hR) c).1 1
  exact ⟨τ, h0, hT, hR' (one_mem _)⟩

theorem mem_and_toFun_le_idealNorm_of_mem_pullback (H : LocalResolutionHypotheses k) {R₀ R : Subalgebra k K} {w : SeminormPoint k K} (C : HasUniqueCenter F w R₀) {s J : IdealSheaf k K}
    (hcn : IsCenterOnBlowup F s w R) (hJ : F.IsAdmissibleIdeal F.X J) : ∀ f ∈ pullback F.X J R, f ∈ R ∧ w.v f ≤ idealNorm F.X J w := by
  obtain ⟨-, p, m⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  rw [C.pullback_eq_span hcn.2 (C.le_of_isCenterInBlowup hcn)]
  exact mem_and_toFun_le_of_mem_span hcn.2 (fun x hx => C.le_of_isCenterInBlowup hcn (ideal_subset F.inv hJ.1 C.mem hx)) p.le m

theorem exists_mem_pullback_toFun_eq_idealNorm (H : LocalResolutionHypotheses k) {R₀ R : Subalgebra k K} {w : SeminormPoint k K} (C : HasUniqueCenter F w R₀) {s J : IdealSheaf k K}
    (hcn : IsCenterOnBlowup F s w R) (hJ : F.IsAdmissibleIdeal F.X J) : ∃ f ∈ pullback F.X J R, w.v f = idealNorm F.X J w := by
  obtain ⟨⟨f, hf, e⟩, -, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  rw [C.pullback_eq_span hcn.2 (C.le_of_isCenterInBlowup hcn)]
  exact ⟨f, Submodule.subset_span hf, e⟩

theorem iff_isLogRegularAtCenter_and_le_idealNorm (L : CommutativeAlgebraHypotheses k) (T : DerivNormAndBallSupViaTaylor k) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K}
    (hw : w ∈ F.tube F.X) : ModelControlsIdealAt F s J w ↔ IsLogRegularAtCenter F s w ∧ ballSup F s J 1 w ≤ idealNorm F.X J w := by
  constructor
  · rintro ⟨R, hR, hc, c, τ, h0, hT, hP⟩
    have hcn : IsCenterOnBlowup F s w R := ⟨hR, hc⟩
    refine ⟨⟨R, hcn, ⟨c⟩⟩, ?_⟩
    obtain ⟨hb, f, hf, d, e⟩ := (T K j F s J hs hJ w hw R hcn c τ h0 hT).2 1 zero_le_one le_rfl
    rw [← e, one_pow, mul_one]
    refine le_trans ?_ (hP f hf)
    show _ ≤ ⨆ d, w.v (coeff d (τ f))
    refine le_ciSup (f := fun d => w.v (coeff d (τ f))) ⟨ballSup F s J 1 w, ?_⟩ d
    rintro _ ⟨d', rfl⟩
    have := hb f hf d'
    rwa [one_pow, mul_one] at this
  · rintro ⟨⟨R, hcn, ⟨c⟩⟩, hle⟩
    obtain ⟨τ, h0, hT, -⟩ := exists_isLogTaylorTranslation L hs hcn.1 c
    refine ⟨R, hcn.1, hcn.2, c, τ, h0, hT, fun f hf => ?_⟩
    show (⨆ d, w.v (coeff d (τ f))) ≤ _
    refine (ciSup_le fun d => ?_).trans hle
    have := ((T K j F s J hs hJ w hw R hcn c τ h0 hT).2 1 zero_le_one le_rfl).1 f hf d
    rwa [one_pow, mul_one] at this

theorem numerical_properties_of_isLogRegularAtCenter (L : CommutativeAlgebraHypotheses k) (T : DerivNormAndBallSupViaTaylor k) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K}
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) :
    maxDerivNorm F s J 0 w = idealNorm F.X J w ∧ 0 < idealNorm F.X J w ∧ Monotone (fun n => maxDerivNorm F s J n w) ∧
    (∀ n, maxDerivNorm F s J n w ≤ ballSup F s J 1 w) ∧ ballSup F s J 1 w ≤ 1 ∧ ballSup F s J 0 w = idealNorm F.X J w ∧
    (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxDerivNorm F s J n w * r ^ n ≤ ballSup F s J r w) ∧ ∃ n, maxDerivNorm F s J n w * r ^ n = ballSup F s J r w) ∧
    (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → ballSup F s J r w ≤ ballSup F s J r' w) ∧
    (∀ t, (∀ r, 0 ≤ r → r < 1 → ballSup F s J r w ≤ t) → ballSup F s J 1 w ≤ t) := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  obtain ⟨R, hcn, ⟨c⟩⟩ := hg
  obtain ⟨τ, h0, hT, hco⟩ := exists_isLogTaylorTranslation L hs hcn.1 c
  have TT := T K j F s J hs hJ w hw R hcn c τ h0 hT
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := monotone_and_le_of_attained_bounds (pullback F.X J R) (fun f d => w.v (coeff d (τ f)))
    (fun f d => w.nonneg _) (fun n => maxDerivNorm F s J n w) (fun r => ballSup F s J r w) TT.1 TT.2
  have hP := mem_and_toFun_le_idealNorm_of_mem_pullback L.localResolutionHypotheses C hcn hJ
  obtain ⟨f₀, hf₀, e₀⟩ := exists_mem_pullback_toFun_eq_idealNorm L.localResolutionHypotheses C hcn hJ
  have D0 : maxDerivNorm F s J 0 w = idealNorm F.X J w := by
    obtain ⟨f, hf, d, hd, e⟩ := (TT.1 0).2
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (Nat.le_zero.1 hd)
    subst hd0
    rw [coeff_zero_eq_constantCoeff_apply, h0] at e
    refine le_antisymm ?_ ?_
    · rw [← e]; exact (hP f hf).2
    · have := (TT.1 0).1 f₀ hf₀ 0 (by simp)
      rwa [coeff_zero_eq_constantCoeff_apply, h0, e₀] at this
  refine ⟨D0, (C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses hJ).2.1, m1, m2, ?_, m3.trans D0, m4, m5, m6⟩
  obtain ⟨f, hf, d, e⟩ := (TT.2 1 zero_le_one le_rfl).2
  rw [← e, one_pow, mul_one]
  exact (hcn.2.2 _ (hco f (hP f hf).1 d)).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderNumericalProperties

end LogTaylorTranslation

section IdealNormOfProduct

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderNumericalProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem mulIdeal_eq_mul_idealNorm_of_principal (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) {s J g : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) (hπ : BoundaryIdealPrincipal F)
    (hgq : F.IsAdmissibleIdeal F.X g) (hpr : IsPrincipalAtCenter F s g w) :
    (∀ n, maxDerivNorm F s (mulIdeal J g) n w = maxDerivNorm F s J n w * idealNorm F.X g w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s (mulIdeal J g) r w = ballSup F s J r w * idealNorm F.X g w := by
  obtain ⟨R₀, Cx⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  obtain ⟨R, hcn, ⟨c⟩⟩ := hg
  obtain ⟨τ, h0, hT, hco⟩ := exists_isLogTaylorTranslation L hs hcn.1 c
  have hJg : F.IsAdmissibleIdeal F.X (mulIdeal J g) :=
    (L.model.qops (L.localResolutionHypotheses.sm K j F) (isOpenIn_of_subset F.inv subset_rfl) hJ hgq).1
  have TJ := T K j F s J hs hJ w hw R hcn c τ h0 hT
  have TG := T K j F s (mulIdeal J g) hs hJg w hw R hcn c τ h0 hT
  have le := Cx.le_of_isCenterInBlowup hcn
  obtain ⟨R', hcn', g0, hg0⟩ := hpr
  rw [(existsUnique_isCenterInBlowup L.localResolutionHypotheses hw hs).unique hcn' hcn, Cx.pullback_eq_span hcn.2 le] at hg0
  have prS : IsPrincipalSubmodule R (Submodule.span R (g R₀)) := ⟨g0, SetLike.coe_injective hg0⟩
  obtain ⟨m, hmR, hvm, hspan⟩ := Cx.exists_generator_toFun_eq_idealNorm L.localResolutionHypotheses hgq hcn.2 le prS
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := (Cx.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses hgq).2.1
    rw [← hvm, toFun_zero hcn.2] at this
    exact lt_irrefl _ this
  obtain ⟨Tm, hTm, eT⟩ := Cx.isMonomialSubmodule_of_isPrincipalSubmodule hπ hgq hcn.2 le prS
  have hB := (L.localResolutionHypotheses.ms K j F (normalizedBlowup F.X s) R Tm ⟨s, hs, rfl⟩ hcn.1 ⟨c⟩ hTm).1
    (spanIn R {x | ∃ f ∈ spanIn R Tm, ∃ d, x = coeff d (τ f)}) ⟨c, τ, h0, hT, rfl⟩
  have hsp : Submodule.span R {m} = Submodule.span R Tm := by rw [← hspan, eT]
  have hmT : m ∈ spanIn R Tm := by
    show m ∈ Submodule.span R Tm
    rw [← hsp]; exact Submodule.mem_span_singleton_self m
  have hu : ∀ d, ∃ a : R, a • m = coeff d (τ m) := fun d => by
    have h1 : coeff d (τ m) ∈ spanIn R {x | ∃ f ∈ spanIn R Tm, ∃ d, x = coeff d (τ f)} :=
      Submodule.subset_span ⟨m, hmT, d, rfl⟩
    rw [hB] at h1
    have h2 : coeff d (τ m) ∈ Submodule.span R {m} := by rw [hsp]; exact h1
    exact Submodule.mem_span_singleton.1 h2
  choose a ha using hu
  let U : MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K := fun d => (a d : K)
  have hUc : ∀ d, coeff d U = a d := fun d => rfl
  have hτm : τ m = C m * U := by
    ext d
    rw [coeff_C_mul, hUc, ← ha d, Subalgebra.smul_def, smul_eq_mul, mul_comm]
  have hU0 : constantCoeff U = 1 := by
    have := h0 m
    rw [hτm, map_mul, constantCoeff_C] at this
    exact mul_left_cancel₀ hm0 (this.trans (mul_one m).symm)
  have hUR : HasCoeffsIn (R : Set K) U := fun d => by rw [hUc]; exact (a d).2
  obtain ⟨hUi, hUU⟩ := FC.seriesExpansion_exists.coefIn_inv hUR
    (by rw [hU0]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩)
  have hpJ : pullback F.X J R = (Submodule.span R (J R₀) : Set K) := Cx.pullback_eq_span hcn.2 le J
  have hpG : ∀ h, h ∈ pullback F.X (mulIdeal J g) R ↔ ∃ f ∈ pullback F.X J R, f * m = h := by
    intro h
    rw [Cx.pullback_eq_span hcn.2 le (mulIdeal J g), span_mulIdeal le, hspan, hpJ]
    exact Submodule.mem_mul_span_singleton
  have hmul : ∀ f, τ (f * m) = C m * (τ f * U) := fun f => by rw [map_mul, hτm]; ring
  have hdiv : ∀ f, τ (f * m) * U⁻¹ = C m * τ f := fun f => by
    rw [hmul]
    calc C m * (τ f * U) * U⁻¹ = C m * τ f * (U * U⁻¹) := by ring
      _ = C m * τ f := by rw [hUU, mul_one]
  have hPR := mem_and_toFun_le_idealNorm_of_mem_pullback L.localResolutionHypotheses Cx hcn hJ
  have hmem : ∀ f ∈ pullback F.X J R, f * m ∈ pullback F.X (mulIdeal J g) R :=
    fun f hf => (hpG _).2 ⟨f, hf, rfl⟩
  have hM : idealNorm F.X g w = w.v m := hvm.symm
  refine ⟨fun n => le_antisymm ?_ ?_, fun r hr0 hr1 => le_antisymm ?_ ?_⟩
  · obtain ⟨h, hh, d, hd, e⟩ := (TG.1 n).2
    obtain ⟨f, hf, rfl⟩ := (hpG h).1 hh
    have D0 : 0 ≤ maxDerivNorm F s J n w := by
      obtain ⟨f', -, d', -, e'⟩ := (TJ.1 n).2; rw [← e']; exact w.nonneg _
    obtain ⟨x1, x2⟩ := coeff_mul_mem_and_toFun_mul_pow_le hcn.2 (hco f (hPR f hf).1) hUR zero_le_one le_rfl D0 d
      fun d₁ d₂ h12 => by
        rw [one_pow, mul_one]; exact (TJ.1 n).1 f hf d₁ ((degree_le_of_add_eq h12).trans hd)
    rw [one_pow, mul_one] at x2
    rw [← e, hmul, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 x1), hM,
      mul_comm (maxDerivNorm F s J n w)]
    exact mul_le_mul_of_nonneg_left x2 (w.nonneg m)
  · obtain ⟨f, hf, d, hd, e⟩ := (TJ.1 n).2
    have D0 : 0 ≤ maxDerivNorm F s (mulIdeal J g) n w := by
      obtain ⟨f', -, d', -, e'⟩ := (TG.1 n).2; rw [← e']; exact w.nonneg _
    obtain ⟨-, x2⟩ := coeff_mul_mem_and_toFun_mul_pow_le hcn.2 (hco (f * m) (mul_mem (hPR f hf).1 hmR)) hUi
      zero_le_one le_rfl D0 d
      fun d₁ d₂ h12 => by
        rw [one_pow, mul_one]
        exact (TG.1 n).1 (f * m) (hmem f hf) d₁ ((degree_le_of_add_eq h12).trans hd)
    rw [one_pow, mul_one, hdiv, coeff_C_mul,
      w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 (hco f (hPR f hf).1 d))] at x2
    rw [← e, hM, mul_comm]; exact x2
  · obtain ⟨h, hh, d, e⟩ := (TG.2 r hr0 hr1).2
    obtain ⟨f, hf, rfl⟩ := (hpG h).1 hh
    have B0 : 0 ≤ ballSup F s J r w := by
      obtain ⟨f', -, d', e'⟩ := (TJ.2 r hr0 hr1).2
      rw [← e']; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _)
    obtain ⟨x1, x2⟩ := coeff_mul_mem_and_toFun_mul_pow_le hcn.2 (hco f (hPR f hf).1) hUR hr0 hr1 B0 d
      fun d₁ d₂ _ => (TJ.2 r hr0 hr1).1 f hf d₁
    rw [← e, hmul, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 x1), hM]
    calc w.v m * w.v (coeff d (τ f * U)) * r ^ Finsupp.degree d
        = w.v m * (w.v (coeff d (τ f * U)) * r ^ Finsupp.degree d) := by ring
      _ ≤ w.v m * ballSup F s J r w := mul_le_mul_of_nonneg_left x2 (w.nonneg m)
      _ = ballSup F s J r w * w.v m := mul_comm _ _
  · obtain ⟨f, hf, d, e⟩ := (TJ.2 r hr0 hr1).2
    have B0 : 0 ≤ ballSup F s (mulIdeal J g) r w := by
      obtain ⟨f', -, d', e'⟩ := (TG.2 r hr0 hr1).2
      rw [← e']; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _)
    obtain ⟨-, x2⟩ := coeff_mul_mem_and_toFun_mul_pow_le hcn.2 (hco (f * m) (mul_mem (hPR f hf).1 hmR)) hUi
      hr0 hr1 B0 d
      fun d₁ d₂ _ => (TG.2 r hr0 hr1).1 (f * m) (hmem f hf) d₁
    rw [hdiv, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 (hco f (hPR f hf).1 d))] at x2
    rw [← e, hM]
    calc w.v (coeff d (τ f)) * r ^ Finsupp.degree d * w.v m
        = w.v m * w.v (coeff d (τ f)) * r ^ Finsupp.degree d := by ring
      _ ≤ _ := x2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderNumericalProperties

end IdealNormOfProduct

section LogOrderNumericalProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logOrderNumericalProperties_of_derivNormAndBallSupViaTaylor (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) : LogOrderNumericalProperties k := by
  intro K _ _ j F s J hs hJ w hw
  refine ⟨LogOrderNumericalProperties.iff_isLogRegularAtCenter_and_le_idealNorm L T hs hJ hw, fun hg => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := LogOrderNumericalProperties.numerical_properties_of_isLogRegularAtCenter L T hs hJ hw hg
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    fun g hπ hgq hpr => LogOrderNumericalProperties.mulIdeal_eq_mul_idealNorm_of_principal L FC T hs hJ hw hg hπ hgq hpr⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogOrderNumericalProperties
