module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

section SpanInRadicalIn

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h₁ : Dominates a b) (h₂ : Dominates b c) : Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasCenter_of_dominates {w : SeminormPoint k K} {x R : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x R) : w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro hx hR
    exact hx (isUnitIn_of_le hd.1 hR)
  · intro hR
    exact (hd.2 ⟨hf, hR⟩).2

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} {S S' : Set K} (h : R ≤ R') (hS : S ⊆ spanIn R' S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro f hf
  unfold spanIn at hf hS ⊢
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem mem_spanIn_singleton {R : Subalgebra k K} {f g : K} : f ∈ spanIn R {g} ↔ ∃ a ∈ R, f = a * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    show (a : K) * x ∈ R
    exact mul_mem a.2 hx

theorem subset_radicalIn_of_eq_spanIn_singleton {R : Subalgebra k K} {πR : Set K} {p m : K} (hπ : πR = spanIn R {p}) (hp : p ∈ radicalIn R {m}) :
    πR ⊆ radicalIn R {m} := by
  intro f hf
  rw [hπ, mem_spanIn_singleton] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨hpR, n, hn⟩ := hp
  refine ⟨mul_mem ha hpR, n, ?_⟩
  rw [mem_spanIn_singleton] at hn ⊢
  obtain ⟨b, hb, hb'⟩ := hn
  exact ⟨a ^ n * b, mul_mem (pow_mem ha n) hb, by rw [mul_pow, hb']; ring⟩

theorem self_mem_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) : m ∈ radicalIn R {m} :=
  ⟨hm, 1, by rw [pow_one]; exact subset_spanIn R {m} rfl⟩

theorem mem_radicalIn_mul {R : Subalgebra k K} {p m m' : K} (h : p ∈ radicalIn R {m}) (h' : p ∈ radicalIn R {m'}) :
    p ∈ radicalIn R {m * m'} := by
  obtain ⟨hp, n, hn⟩ := h
  obtain ⟨_, n', hn'⟩ := h'
  refine ⟨hp, n + n', ?_⟩
  rw [mem_spanIn_singleton] at hn hn' ⊢
  obtain ⟨a, ha, ha'⟩ := hn
  obtain ⟨b, hb, hb'⟩ := hn'
  exact ⟨a * b, mul_mem ha hb, by rw [pow_add, ha', hb']; ring⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end SpanInRadicalIn

section NormalizedBlowupPoints

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hL.var.pt h hR⟩

theorem isPoint_of_mem (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt h hR
  exact ⟨A, hA, hRA⟩

theorem isPoint_of_mem_normalizedBlowup (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) : IsPoint R :=
  isPoint_of_mem hL (hL.normalizedBlowup.var h hJ).1 hR

theorem isIntegral_of_le (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem normalization_le (hL : CommutativeAlgebraHypotheses k) {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (isIntegral_of_le hL h hz)

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro z hz
  unfold GlobalPresentations.normalization
  apply Algebra.subset_adjoin
  show IsIntegral A z
  exact isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A))

theorem normalization_mono (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B := by
  unfold GlobalPresentations.normalization
  exact Algebra.adjoin_mono fun z hz => isIntegral_of_le hL h hz

theorem isUnitIn_of_pos {w : SeminormPoint k K} {f : K} (hf : f ∈ w.R) (h : 0 < w.v f) : IsUnitIn w.R f := by
  by_contra hn
  have := (w.supp f hf).2 hn
  linarith

theorem toFun_le_one_of_hasCenter {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hf : f ∈ R) : w.v f ≤ 1 :=
  (hc.2 f hf).1

variable {j : ℕ}

theorem idealNorm_spec_of_eq_spanIn (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.HasCenterOn R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = spanIn R T) :
    0 < idealNorm F.X J w ∧ (∃ g ∈ T, idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (isOpenIn_self hL F.var) hJ.1 hJ.2.2 hw, hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem pullback_eq_spanIn_singleton (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) :
    pullback F.X F.π S = spanIn S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_subset_spanIn le_rfl (spanIn_subset_spanIn hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_subset_spanIn le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

theorem mem_monomials_pullback_iff (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) {m : K} :
    m ∈ monomials (pullback F.X F.π) S ↔ m ∈ S ∧ m ≠ 0 ∧ p ∈ radicalIn S {m} := by
  have hπ := pullback_eq_spanIn_singleton hL hR₁ hp hS hd
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 (by rw [hπ]; exact subset_spanIn S {p} rfl)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, subset_radicalIn_of_eq_spanIn_singleton hπ h3⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end NormalizedBlowupPoints

section BlowupChartOfCenter

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem exists_blowupChart_of_isCenterOnModel (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} (hpp : CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F) {t W : IdealSheaf k K} (hW : F.IsAdmissibleIdeal F.X W)
    {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) {x y : Subalgebra k K} (hx : IsCenterOnBlowup F W w x) (hy : IsCenterOnBlowup F t w y)
    (hxy : Dominates x y) :
    ∃ (R₁ : Subalgebra k K) (p s : K) (T : Set K), R₁ ∈ F.X ∧ Dominates y R₁ ∧ F.π R₁ = spanIn R₁ {p} ∧
      p ∈ R₁ ∧ IsUnitIn w.R p ∧ T.Finite ∧ T ⊆ R₁ ∧ s ∈ T ∧ W R₁ = spanIn R₁ T ∧ T ⊆ spanIn x {s} ∧
      x ∈ spec (normalizedBlowupChart y T s) ∧ idealNorm F.X W w = w.v s ∧ IsUnitIn w.R s := by
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hy.1
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hcy : w.HasCenterOn R₁ := hasCenter_of_dominates hy.2 hd
  obtain ⟨p, hp⟩ := hpp R₁ hR₁
  have hpR : p ∈ R₁ :=
    (hL.idls.at_pt (isOpenIn_self hL F.var) F.idl hR₁).1 (by rw [hp]; exact subset_spanIn _ _ rfl)
  have hpU : IsUnitIn w.R p := by
    obtain ⟨hpos, ⟨g, hg, hgv⟩, -⟩ := idealNorm_spec_of_eq_spanIn hL (hL.model.self F).2 hw hR₁ hcy (Set.finite_singleton p)
      (Set.singleton_nonempty p) (by simpa using hpR) hp
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact isUnitIn_of_pos (hcy.1 hpR) (hgv ▸ hpos)
  obtain ⟨hWsub, -, T, hT, -, hSpanEq⟩ := hL.idls.at_pt (isOpenIn_self hL F.var) hW.1 hR₁
  have hTR : T ⊆ R₁ := fun z hz => hWsub (by rw [hSpanEq]; exact subset_spanIn _ _ hz)
  obtain ⟨s, hsT, hs0, hxs⟩ := (hL.normalizedBlowup.at_pt F.var hW.1 hR₁ hSpanEq).1 ⟨hx.1, hdx.1⟩
  have hbx : normalizedBlowupChart R₁ T s ≤ x := (hL.base.spec_iff.1 hxs).2.1
  have hTs : T ⊆ spanIn x {s} := by
    intro z hz
    rw [mem_spanIn_singleton]
    exact ⟨z / s, hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))),
      (div_mul_cancel₀ z hs0).symm⟩
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL F.var hW.1 hx.1
  have hxy' : x ∈ spec (normalizedBlowupChart y T s) := by
    refine hL.base.mid hxs (normalization_mono hL (Algebra.adjoin_mono
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 hd.1)))) ?_
    refine normalization_le hL (hL.base.pt hxPt).2.1 ?_
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hxy.1 hz
    · exact hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hcx := hx.2
  have hsx : s ∈ w.R := hcy.1 (hTR hsT)
  obtain ⟨hpos, ⟨g, hg, hgv⟩, hle⟩ := idealNorm_spec_of_eq_spanIn hL hW hw hR₁ hcy hT ⟨s, hsT⟩ hTR hSpanEq
  have hsle : w.v s ≤ idealNorm F.X W w := hle s (by rw [hSpanEq]; exact subset_spanIn _ _ hsT)
  have hgle : w.v g ≤ w.v s := by
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hTs hg)
    rw [w.mul a (hcx.1 ha) s hsx]
    have := toFun_le_one_of_hasCenter hcx ha
    have := w.nonneg s
    have := w.nonneg a
    nlinarith
  have hnorm : idealNorm F.X W w = w.v s := le_antisymm (by rw [hgv]; exact hgle) hsle
  exact ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, hT, hTR, hsT, hSpanEq, hTs, hxy', hnorm,
    isUnitIn_of_pos hsx (hnorm ▸ hpos)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end BlowupChartOfCenter

section UnitMultipleLaurentMonomial

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun e _ => mul_mem (hF _) (hG _)

theorem isUnitMultiple_one {S : Subalgebra k K} (τ : PowerSeriesHom k K σ) : IsUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs <;> simp [one_mem S, zero_mem S], by simp, by simp⟩

theorem isUnitMultiple_mul {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {m m' : K} (h : IsUnitMultiple (S : Set K) τ m)
    (h' : IsUnitMultiple (S : Set K) τ m') : IsUnitMultiple (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul hu hu', by rw [map_mul, hu1, hu1', mul_one], ?_⟩
  rw [map_mul, hτ, hτ', map_mul]
  ring

theorem isUnitMultiple_inv (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {m : K} (hm : m ≠ 0)
    (h : IsUnitMultiple (S : Set K) τ m) : IsUnitMultiple (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : IsUnitIn S (constantCoeff u) := by
    rw [hu1]; exact ⟨one_mem S, one_ne_zero, by rw [inv_one]; exact one_mem S⟩
  obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    have h2 : τ m * (C m⁻¹ * u⁻¹) = 1 := by
      rw [hτ, show C m * u * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * (τ m * (C m⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = C m⁻¹ * u⁻¹ := by rw [← mul_assoc, h1, one_mul]

theorem isUnitMultiple_zpow (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {m : K} (hm : m ≠ 0)
    (h : IsUnitMultiple (S : Set K) τ m) : ∀ n : ℤ, IsUnitMultiple (S : Set K) τ (m ^ n) := by
  have hnat : ∀ n : ℕ, IsUnitMultiple (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact isUnitMultiple_one τ
    | succ n ih => rw [pow_succ]; exact isUnitMultiple_mul ih h
  intro n
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n => rw [zpow_negSucc]; exact isUnitMultiple_inv hSA (pow_ne_zero _ hm) (hnat _)

theorem laurentMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [LogCharts.laurentMonomial]

theorem isUnitMultiple_laurentMonomial (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {r : ℕ} (e : Fin r → Kˣ)
    (he : ∀ i, IsUnitMultiple (S : Set K) τ (e i)) (a : Fin r → ℤ) : IsUnitMultiple (S : Set K) τ (LogCharts.laurentMonomial e a) := by
  rw [laurentMonomial_eq_prod]
  exact Finset.prod_induction _ (fun m => IsUnitMultiple (S : Set K) τ m) (fun _ _ h h' => isUnitMultiple_mul h h')
    (isUnitMultiple_one τ) (fun i _ => isUnitMultiple_zpow hSA (Units.ne_zero _) (he i) _)

theorem isUnitMultiple_of_eq_mul_one_add_X {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {f : K} (j : σ) (h : τ f = C f * (1 + C 1 * X j)) :
    IsUnitMultiple (S : Set K) τ f := by
  refine ⟨1 + C 1 * X j, fun d => ?_, ?_, h⟩
  · classical
    rw [map_one, one_mul, map_add, coeff_one, coeff_X]
    split_ifs <;> simp [one_mem S, zero_mem S, add_mem (one_mem S) (one_mem S)]
  · simp

theorem hasCoeffsIn_spanIn_of_isUnitMultiple {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : IsUnitMultiple (S : Set K) τ m) :
    HasCoeffsIn (spanIn S {m}) (τ m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  intro d
  rw [hτ, coeff_C_mul, mem_spanIn_singleton]
  exact ⟨coeff d u, hu d, by ring⟩

theorem preserves_of_isLogTaylorTranslation (hL : CommutativeAlgebraHypotheses k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsConstantCoeffSection τ) (ht : IsLogTaylorTranslation c 1 τ) : Preserves τ (R : Set K) := by
  obtain ⟨τ₀, h₀, ht₀, hk₀⟩ := (hL.taylorPt K π R hR c).1 1
  have : τ = τ₀ := (hL.taylorPt K π R hR c).2 τ τ₀ hτ h₀ (fun i => by rw [ht.1 i, ht₀.1 i])
    (fun i => by rw [ht.2.1 i, ht₀.2.1 i]) (fun i => by rw [ht.2.2 i, ht₀.2.2 i])
  subst this
  exact hk₀ (one_mem R)

theorem hasCoeffsIn_spanIn_apply_generator (hL : CommutativeAlgebraHypotheses k) (hSA : PowerSeriesMapProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (hπR : π R ⊆ R)
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsConstantCoeffSection τ) (ht : IsLogTaylorTranslation c 1 τ)
    {p : K} (hp : π R = spanIn R {p}) (hp0 : p ≠ 0) : HasCoeffsIn (spanIn R {p}) (τ p) := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  have hgR : LogCharts.laurentMonomial c.e a₀ ∈ R := (hL.monomialsMemMono K π R hR hπR c a₀ ha₀).1.1
  have hsc : IsUnitMultiple (R : Set K) τ (LogCharts.laurentMonomial c.e a₀) :=
    isUnitMultiple_laurentMonomial hSA c.e (fun i => isUnitMultiple_of_eq_mul_one_add_X (Sum.inl i) (ht.1 i)) a₀
  have hgrad : LogCharts.laurentMonomial c.e a₀ ∈ radicalIn R {p} := by
    have h1 : LogCharts.laurentMonomial c.e a₀ ∈ radicalIn R (π R) := by
      rw [hrad]; exact self_mem_radicalIn hgR
    obtain ⟨_, n, hn⟩ := h1
    have hsp : spanIn R (π R) = spanIn R {p} := by rw [hp, spanIn_spanIn]
    exact ⟨hgR, n, by rw [← hsp]; exact hn⟩
  have hpR : p ∈ R := hπR (by rw [hp]; exact subset_spanIn _ _ rfl)
  exact hL.monoUnit K R hR τ (LogCharts.laurentMonomial c.e a₀) p hτ (preserves_of_isLogTaylorTranslation hL hR c τ hτ ht) hgR (Units.ne_zero _)
    (hasCoeffsIn_spanIn_of_isUnitMultiple hsc) hpR hp0 hgrad

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end UnitMultipleLaurentMonomial

section ScaledSubstitution

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

noncomputable def scaledSubst {σ σ' : Type} (v : K) (g : σ → MvPowerSeries σ' K) : σ → MvPowerSeries σ' K :=
  fun i => C v⁻¹ * rescale (fun _ => v) (g i)

theorem constantCoeff_rescale {σ : Type} (a : σ → K) (F : MvPowerSeries σ K) :
    constantCoeff (rescale a F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

theorem constantCoeff_scaledSubst {σ σ' : Type} (v : K) (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (i : σ) :
    constantCoeff (scaledSubst v g i) = 0 := by
  simp [scaledSubst, constantCoeff_rescale, hg i]

theorem rescale_subst_eq_subst_scaledSubst {σ σ' : Type} [Finite σ] {v : K} (hv : v ≠ 0) (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    rescale (fun _ => v) (subst g F) = subst (scaledSubst v g) (rescale (fun _ => v) F) := by
  have hg' : HasSubst g := hasSubst_of_constantCoeff_zero hg
  have hsx : HasSubst ((fun _ : σ' => v) • (X : σ' → MvPowerSeries σ' K)) := HasSubst.smul_X _
  have hsx2 : HasSubst ((fun _ : σ => v) • (X : σ → MvPowerSeries σ K)) := HasSubst.smul_X _
  have hgs : HasSubst (scaledSubst v g) := hasSubst_of_constantCoeff_zero (constantCoeff_scaledSubst v g hg)
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hg' hsx, subst_comp_subst_apply hsx2 hgs]
  congr 1
  funext i
  rw [← rescale_eq_subst]
  show _ = subst (scaledSubst v g) (v • (X i : MvPowerSeries σ K))
  rw [← coe_substAlgHom hgs, map_smul, coe_substAlgHom hgs, subst_X hgs, scaledSubst, smul_eq_C_mul, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]

theorem coeff_scaledSubst {σ σ' : Type} (v : K) (g : σ → MvPowerSeries σ' K) (i : σ) (d : σ' →₀ ℕ) :
    coeff d (scaledSubst v g i) = v⁻¹ * (v ^ Finsupp.degree d * coeff d (g i)) := by
  simp only [scaledSubst, coeff_C_mul, coeff_rescale]
  congr 2
  simp [Finsupp.prod, Finsupp.degree, Finset.prod_pow_eq_pow_sum]
  rfl

theorem hasZeroConstantCoeffIn_scaledSubst {σ σ' : Type} {S : Subalgebra k K} {v : K} (hv : v ∈ S) (hv0 : v ≠ 0)
    {g : σ → MvPowerSeries σ' K} (hg : HasZeroConstantCoeffIn (S : Set K) g) : HasZeroConstantCoeffIn (S : Set K) (scaledSubst v g) := by
  intro i
  refine ⟨fun d => ?_, constantCoeff_scaledSubst v g (fun i => (hg i).2) i⟩
  rw [coeff_scaledSubst]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, (hg i).2]
    simp
  · have hdeg : Finsupp.degree d ≠ 0 := by
      intro h; exact hd ((Finsupp.degree_eq_zero_iff d).1 h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    rw [hn, pow_succ, mul_comm (v ^ n) v, mul_assoc, ← mul_assoc v⁻¹, inv_mul_cancel₀ hv0, one_mul]
    exact S.mul_mem (S.pow_mem hv n) ((hg i).1 d)

theorem coeff_subst_mem_nonunits (hSA : PowerSeriesMapProperties k) {σ σ' : Type} [Finite σ] {x : Subalgebra k K}
    (hx : spanIn x (nonUnitsIn x) = nonUnitsIn x) {h : σ → MvPowerSeries σ' K} (hh : HasZeroConstantCoeffIn (x : Set K) h)
    {F : MvPowerSeries σ K} (hF : ∀ e, e ≠ 0 → coeff e F ∈ nonUnitsIn x) :
    ∀ d, d ≠ 0 → coeff d (subst h F) ∈ nonUnitsIn x := by
  classical
  intro d hd
  have hhs : HasSubst h := hasSubst_of_constantCoeff_zero (fun i => (hh i).2)
  set G : MvPowerSeries σ K := F - C (constantCoeff F) with hG
  have hGc : HasCoeffsIn (spanIn x (nonUnitsIn x)) G := by
    intro e
    rw [hx]
    by_cases he : e = 0
    · subst he
      have : coeff (0 : σ →₀ ℕ) G = 0 := by
        rw [hG, map_sub, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, sub_self]
      rw [this]
      refine ⟨x.zero_mem, fun hu => hu.2.1 rfl⟩
    · have : coeff e G = coeff e F := by
        rw [hG, map_sub, coeff_C, if_neg he, sub_zero]
      rw [this]; exact hF e he
  have h1 := hSA.coefIn_subst (R := x) (S := nonUnitsIn x) hh hGc d
  rw [hx] at h1
  have h2 : subst h G = subst h F - C (constantCoeff F) := by
    rw [hG, ← coe_substAlgHom hhs, map_sub, coe_substAlgHom hhs, subst_C]
  rw [h2, map_sub, coeff_C, if_neg hd, sub_zero] at h1
  exact h1

theorem finsuppProd_const_pow_eq_pow_degree {σ : Type} (d : σ →₀ ℕ) (v : K) : d.prod (fun _ n => v ^ n) = v ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const {σ : Type} (v : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => v) F) = v ^ d.degree * coeff d F := by
  rw [coeff_rescale, finsuppProd_const_pow_eq_pow_degree]

noncomputable def rescaleComp {σ : Type} (v : K) (β : PowerSeriesHom k K σ) : PowerSeriesHom k K σ :=
  ((rescaleAlgHom (fun _ => v)).restrictScalars (⊥ : Subfield k)).comp β

theorem rescaleComp_apply {σ : Type} (v : K) (β : PowerSeriesHom k K σ) (f : K) : rescaleComp v β f = rescaleFamily (fun _ => v) β f :=
  rescaleAlgHom_apply _ _

theorem isConstantCoeffSection_rescaleComp {σ : Type} (v : K) (β : PowerSeriesHom k K σ) (hβ : IsConstantCoeffSection β) : IsConstantCoeffSection (rescaleComp v β) := by
  intro f; rw [rescaleComp_apply, rescaleFamily, constantCoeff_rescale]; exact hβ f

theorem spanIn_self (x : Subalgebra k K) : spanIn x (x : Set K) = (x : Set K) :=
  Set.Subset.antisymm (spanIn_subset subset_rfl) (subset_spanIn _ _)

theorem mem_radicalIn_of_mem_spanIn {R : Subalgebra k K} {I : Set K} (hI : spanIn R I ⊆ R) {f : K} (hf : f ∈ spanIn R I) :
    f ∈ radicalIn R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact hf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end ScaledSubstitution
