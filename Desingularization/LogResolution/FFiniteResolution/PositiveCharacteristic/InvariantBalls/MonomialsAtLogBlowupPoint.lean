module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

section SpanInRadicalIn

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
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

theorem spanIn_mono {R R' : Subalgebra k K} {S S' : Set K} (h : R ≤ R') (hS : S ⊆ spanIn R' S') :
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

theorem mem_of_mem_spanIn_singleton {R : Subalgebra k K} {f g : K} (hg : g ∈ R) (hf : f ∈ spanIn R {g}) : f ∈ R :=
  spanIn_subset (by simpa using hg) hf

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

theorem mem_radicalIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {f m : K} (hf : f ∈ radicalIn R {m}) : f ∈ radicalIn R' {m} :=
  ⟨h hf.1, hf.2.choose, spanIn_mono h (subset_spanIn R' {m}) hf.2.choose_spec⟩

theorem mem_radicalIn_mul {R : Subalgebra k K} {p m m' : K} (h : p ∈ radicalIn R {m}) (h' : p ∈ radicalIn R {m'}) :
    p ∈ radicalIn R {m * m'} := by
  obtain ⟨hp, n, hn⟩ := h
  obtain ⟨_, n', hn'⟩ := h'
  refine ⟨hp, n + n', ?_⟩
  rw [mem_spanIn_singleton] at hn hn' ⊢
  obtain ⟨a, ha, ha'⟩ := hn
  obtain ⟨b, hb, hb'⟩ := hn'
  exact ⟨a * b, mul_mem ha hb, by rw [pow_add, ha', hb']; ring⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end SpanInRadicalIn

section NormalizedBlowupPoints

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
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

theorem isIntegral_mono (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem normalization_le_of_le (hL : CommutativeAlgebraHypotheses k) {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (isIntegral_mono hL h hz)

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro z hz
  unfold GlobalPresentations.normalization
  apply Algebra.subset_adjoin
  show IsIntegral A z
  exact isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A))

theorem normalization_mono (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B := by
  unfold GlobalPresentations.normalization
  exact Algebra.adjoin_mono fun z hz => isIntegral_mono hL h hz

theorem isUnitIn_support_of_apply_pos {w : SeminormPoint k K} {f : K} (hf : f ∈ w.R) (h : 0 < w.v f) : IsUnitIn w.R f := by
  by_contra hn
  have := (w.supp f hf).2 hn
  linarith

theorem apply_le_one_of_hasCenter {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hf : f ∈ R) : w.v f ≤ 1 :=
  (hc.2 f hf).1

variable {j : ℕ}

theorem idealNorm_pos_exists_generator_eq (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.HasCenterOn R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = spanIn R T) :
    0 < idealNorm F.X J w ∧ (∃ g ∈ T, idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (isOpenIn_self hL F.var) hJ.1 hJ.2.2 hw, hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem pullback_boundaryIdeal_eq_span_of_dominates (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) :
    pullback F.X F.π S = spanIn S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_mono le_rfl (spanIn_mono hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_mono le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

theorem mem_monomials_pullback_iff (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) {m : K} :
    m ∈ monomials (pullback F.X F.π) S ↔ m ∈ S ∧ m ≠ 0 ∧ p ∈ radicalIn S {m} := by
  have hπ := pullback_boundaryIdeal_eq_span_of_dominates hL hR₁ hp hS hd
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 (by rw [hπ]; exact subset_spanIn S {p} rfl)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, subset_radicalIn_of_eq_spanIn_singleton hπ h3⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end NormalizedBlowupPoints

section NormalizedBlowupChartOfCenter

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem exists_normalizedBlowupChart_of_isCenterOnModel (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} (hpp : CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F) {t W : IdealSheaf k K} (hW : F.IsAdmissibleIdeal F.X W)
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
    obtain ⟨hpos, ⟨g, hg, hgv⟩, -⟩ := idealNorm_pos_exists_generator_eq hL (hL.model.self F).2 hw hR₁ hcy (Set.finite_singleton p)
      (Set.singleton_nonempty p) (by simpa using hpR) hp
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact isUnitIn_support_of_apply_pos (hcy.1 hpR) (hgv ▸ hpos)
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
    refine normalization_le_of_le hL (hL.base.pt hxPt).2.1 ?_
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hxy.1 hz
    · exact hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hcx := hx.2
  have hsx : s ∈ w.R := hcy.1 (hTR hsT)
  obtain ⟨hpos, ⟨g, hg, hgv⟩, hle⟩ := idealNorm_pos_exists_generator_eq hL hW hw hR₁ hcy hT ⟨s, hsT⟩ hTR hSpanEq
  have hsle : w.v s ≤ idealNorm F.X W w := hle s (by rw [hSpanEq]; exact subset_spanIn _ _ hsT)
  have hgle : w.v g ≤ w.v s := by
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hTs hg)
    rw [w.mul a (hcx.1 ha) s hsx]
    have := apply_le_one_of_hasCenter hcx ha
    have := w.nonneg s
    have := w.nonneg a
    nlinarith
  have hnorm : idealNorm F.X W w = w.v s := le_antisymm (by rw [hgv]; exact hgle) hsle
  exact ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, hT, hTR, hsT, hSpanEq, hTs, hxy', hnorm,
    isUnitIn_support_of_apply_pos hsx (hnorm ▸ hpos)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end NormalizedBlowupChartOfCenter

section LogTaylorTranslationUnitMultiples

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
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

theorem laurentMonomial_eq_prod_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [LogCharts.laurentMonomial]

theorem isUnitMultiple_laurentMonomial (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {r : ℕ} (e : Fin r → Kˣ)
    (he : ∀ i, IsUnitMultiple (S : Set K) τ (e i)) (a : Fin r → ℤ) : IsUnitMultiple (S : Set K) τ (LogCharts.laurentMonomial e a) := by
  rw [laurentMonomial_eq_prod_zpow]
  exact Finset.prod_induction _ (fun m => IsUnitMultiple (S : Set K) τ m) (fun _ _ h h' => isUnitMultiple_mul h h')
    (isUnitMultiple_one τ) (fun i _ => isUnitMultiple_zpow hSA (Units.ne_zero _) (he i) _)

theorem isUnitMultiple_of_eq_mul_one_add_X {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {f : K} (j : σ) (h : τ f = C f * (1 + C 1 * X j)) :
    IsUnitMultiple (S : Set K) τ f := by
  refine ⟨1 + C 1 * X j, fun d => ?_, ?_, h⟩
  · classical
    rw [map_one, one_mul, map_add, coeff_one, coeff_X]
    split_ifs <;> simp [one_mem S, zero_mem S, add_mem (one_mem S) (one_mem S)]
  · simp

theorem hasCoeffsIn_span_of_isUnitMultiple {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : IsUnitMultiple (S : Set K) τ m) :
    HasCoeffsIn (spanIn S {m}) (τ m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  intro d
  rw [hτ, coeff_C_mul, mem_spanIn_singleton]
  exact ⟨coeff d u, hu d, by ring⟩

theorem isBoundedOnPolydisc_of_hasCoeffsIn_span (hGaussBoundRules : GaussBoundRules k) {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {F : MvPowerSeries σ K}
    {p : K} (hF : HasCoeffsIn (spanIn R {p}) F) (hpR : p ∈ R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsBoundedOnPolydisc w (fun _ => r) F (w.v p) := by
  refine ⟨fun d => hc.1 (mem_of_mem_spanIn_singleton hpR (hF d)), fun d => ?_⟩
  obtain ⟨a, ha, hd⟩ := mem_spanIn_singleton.1 (hF d)
  rw [hd, w.mul a (hc.1 ha) p (hc.1 hpR), hGaussBoundRules.rp_const]
  have h1 : r ^ Finsupp.degree d ≤ 1 := pow_le_one₀ hr0 hr1
  have h2 := apply_le_one_of_hasCenter hc ha
  have h3 := w.nonneg a
  have h4 := w.nonneg p
  have h5 : 0 ≤ r ^ Finsupp.degree d := pow_nonneg hr0 _
  nlinarith [mul_le_mul h2 h1 h5 zero_le_one]

theorem preserves_of_isLogTaylorTranslation (hL : CommutativeAlgebraHypotheses k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsConstantCoeffSection τ) (ht : IsLogTaylorTranslation c 1 τ) : Preserves τ (R : Set K) := by
  obtain ⟨τ₀, h₀, ht₀, hk₀⟩ := (hL.taylorPt K π R hR c).1 1
  have : τ = τ₀ := (hL.taylorPt K π R hR c).2 τ τ₀ hτ h₀ (fun i => by rw [ht.1 i, ht₀.1 i])
    (fun i => by rw [ht.2.1 i, ht₀.2.1 i]) (fun i => by rw [ht.2.2 i, ht₀.2.2 i])
  subst this
  exact hk₀ (one_mem R)

theorem hasCoeffsIn_span_apply_generator (hL : CommutativeAlgebraHypotheses k) (hSA : PowerSeriesMapProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (hπR : π R ⊆ R)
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
    (hasCoeffsIn_span_of_isUnitMultiple hsc) hpR hp0 hgrad

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end LogTaylorTranslationUnitMultiples

section BallSupIdealNorm

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballSup_le_idealNorm_iff_isBallInUnitBall (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : PowerSeriesMapProperties k)
    (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnBlowup A.F W w x) (hy : IsCenterOnBlowup A.F t w y) (hxy : Dominates x y) (hτ : IsConstantCoeffSection τ)
    (hT : IsLogTaylorTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (ballSup A.F t W r w ≤ A.idealNorm W w ↔ IsBallInUnitBall A.boundaryIdeal τ x w r) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -, hTR, hsT, hSpanEq, hTs, hxsp, hnorm, hsU⟩ :=
    exists_normalizedBlowupChart_of_isCenterOnModel hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hπy : A.boundaryIdeal y = spanIn y {p} := pullback_boundaryIdeal_eq_span_of_dominates hL hR₁ hp hyloc hd
  have hπyR : A.boundaryIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hkeep : Preserves τ (y : Set A.K) := preserves_of_isLogTaylorTranslation hL hyPt c τ hτ hT
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_span hGaussBoundRules hcy (hasCoeffsIn_span_apply_generator hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have monoBd : (∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1) → ∀ m ∈ x, p ∈ radicalIn x {m} →
      IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m) :=
    fun h m hm hpm => hBU.mono τ hρ hτ hcx.1 h hpx hpU hpBd hm hpm
  have hTay := (hC.taylor A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  have hpullW : pullback A.F.X W y = spanIn y (W R₁) := hL.idls.pull_at A.F.var hR₁ hyloc hd
  have hpullx : pullback A.F.X W y ⊆ spanIn x {s} := by
    rw [hpullW, hSpanEq]; exact spanIn_mono hxy.1 (spanIn_mono hdx.1 hTs)
  have hTy : T ⊆ y := fun z hz => hd.1 (hTR hz)
  have hTpull : T ⊆ pullback A.F.X W y := by
    rw [hpullW, hSpanEq]; exact fun z hz => subset_spanIn _ _ (subset_spanIn _ _ hz)
  have hnm : A.idealNorm W w = w.v s := hnorm
  constructor
  · intro hB
    have hbd : ∀ f ∈ pullback A.F.X W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ w.v s :=
      fun f hf d => (hTay.1 f hf d).trans (hnm ▸ hB)
    have hyBd : ∀ f ∈ y, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      fun f hf => hGaussBoundRules.keeps hcy (fun _ => ⟨hr0, hr1⟩) (hkeep f hf)
    have hTBd : ∀ f ∈ T, IsBoundedOnPolydisc w (fun _ => r) (τ f) (w.v s) := fun f hf =>
      ⟨fun d => hcy.1 (hkeep f (hTy hf) d), fun d => by rw [hGaussBoundRules.rp_const]; exact hbd f (hTpull hf) d⟩
    have hall : ∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      hBU.up τ hρ hτ (hL.base.pt hyPt).2.1 hcy.1 hTy hsT hsU hyBd hTBd hxsp hcx
    exact ⟨hall, fun m hm => monoBd hall m hm.1 ((mem_monomials_pullback_iff hL hR₁ hp hxloc hdx).1 hm).2.2⟩
  · intro hBall
    have hall := hBall.1
    have hsx : s ∈ x := hdx.1 (hTR hsT)
    have hprad : p ∈ radicalIn x {s} := by
      have h1 : p ∈ pullback A.F.X A.F.π R₁ :=
        subset_spanIn _ _ ⟨R₁, hR₁, ⟨le_rfl, subset_rfl⟩, by rw [hp]; exact subset_spanIn _ _ rfl⟩
      obtain ⟨-, n, hn⟩ := hW.2.2 R₁ hR₁ h1
      refine ⟨hpx, n, spanIn_mono hdx.1 ?_ hn⟩
      rw [hSpanEq]; exact spanIn_mono hdx.1 hTs
    have hsBd := monoBd hall s hsx hprad
    obtain ⟨f, hf, d, hfd⟩ := hTay.2
    rw [← hfd, hnm]
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hpullx hf)
    have hm := (hGaussBoundRules.mul hρ (hall a ha) hsBd).2 d
    rw [← map_mul, one_mul, hGaussBoundRules.rp_const] at hm
    exact hm

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end BallSupIdealNorm

section MonomialsAtLogBlowupPoint

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
section
variable {K : Type u} [Field K] [Algebra k K]

def IsMonomialFor (R : Subalgebra k K) (p m : K) : Prop := m ∈ R ∧ m ≠ 0 ∧ p ∈ radicalIn R {m}

theorem isMonomialFor_one {R : Subalgebra k K} {p : K} (hp : p ∈ R) : IsMonomialFor R p 1 :=
  ⟨one_mem R, one_ne_zero, hp, 1, by rw [pow_one, mem_spanIn_singleton]; exact ⟨p, hp, by ring⟩⟩

theorem isMonomialFor_mul {R : Subalgebra k K} {p m m' : K} (h : IsMonomialFor R p m) (h' : IsMonomialFor R p m') : IsMonomialFor R p (m * m') :=
  ⟨mul_mem h.1 h'.1, mul_ne_zero h.2.1 h'.2.1, mem_radicalIn_mul h.2.2 h'.2.2⟩

theorem isMonomialFor_prod {R : Subalgebra k K} {p : K} (hp : p ∈ R) (s : Finset K) (f : K → K) (h : ∀ e ∈ s, IsMonomialFor R p (f e)) :
    IsMonomialFor R p (∏ e ∈ s, f e) :=
  Finset.prod_induction _ (IsMonomialFor R p) (fun _ _ h h' => isMonomialFor_mul h h') (isMonomialFor_one hp) h

theorem isUnitIn_of_mem_radicalIn {w : SeminormPoint k K} {R : Subalgebra k K} (hR : R ≤ w.R) {p m : K} (hp : IsUnitIn w.R p)
    (h : p ∈ radicalIn R {m}) (hm : m ∈ w.R) : IsUnitIn w.R m := by
  obtain ⟨-, n, hn⟩ := h
  obtain ⟨a, ha, hpa⟩ := mem_spanIn_singleton.1 hn
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.2.1
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hpa; exact hpn hpa
  refine ⟨hm, hm0, ?_⟩
  have : m⁻¹ = a * (p⁻¹) ^ n := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ hpn, hpa]; field_simp
  rw [this]
  exact mul_mem (hR ha) (pow_mem hp.2.2 n)

end

theorem isBallInUnitBall_iff_of_isLogBlowupPoint (hL : CommutativeAlgebraHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : PowerSeriesMapProperties k)
    (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnBlowup A.F W w x) (hy : IsCenterOnBlowup A.F t w y) (hxy : Dominates x y) (hτ : IsConstantCoeffSection τ)
    (hT : IsLogTaylorTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (W' : IdealSheaf k A.K) (x' : Subalgebra k A.K)
    (hx' : IsCenterOnBlowup A.F W' w x') (hLogBlowupPoint : IsLogBlowupPoint A.boundaryIdeal x x') : (IsBallInUnitBall A.boundaryIdeal τ x' w r ↔ IsBallInUnitBall A.boundaryIdeal τ x w r) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -⟩ := exists_normalizedBlowupChart_of_isCenterOnModel hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hdx' : Dominates x' R₁ := dominates_trans hLogBlowupPoint.1 hdx
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hx'loc : IsLocalSubalgebra x' := hL.valuation_point.cen_loc hx'.2
  have hπy : A.boundaryIdeal y = spanIn y {p} := pullback_boundaryIdeal_eq_span_of_dominates hL hR₁ hp hyloc hd
  have hπyR : A.boundaryIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_span hGaussBoundRules hcy (hasCoeffsIn_span_apply_generator hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have hpx' : p ∈ x' := hdx'.1 hpR
  have hmx := fun {m : A.K} => mem_monomials_pullback_iff hL hR₁ hp hxloc hdx (m := m)
  have hmx' := fun {m : A.K} => mem_monomials_pullback_iff hL hR₁ hp hx'loc hdx' (m := m)
  constructor
  · intro h
    exact ⟨fun f hf => h.1 f (hLogBlowupPoint.1.1 hf), fun m hm => h.2 m (hmx'.2 ⟨hLogBlowupPoint.1.1 hm.1, hm.2.1,
      mem_radicalIn_of_le hLogBlowupPoint.1.1 (hmx.1 hm).2.2⟩)⟩
  · intro hB
    classical
    obtain ⟨E, hEf, hE, hx'sp⟩ := hLogBlowupPoint.2
    have monoBd : ∀ m, IsMonomialFor x p m → IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m) :=
      fun m hm => hB.2 m (hmx.2 hm)
    choose! num hnum den hden heq using hE
    set b : A.K := ∏ e ∈ hEf.toFinset, den e with hb
    have hbM : IsMonomialFor x p b := isMonomialFor_prod hpx _ _ fun e he => hmx.1 (hden e (hEf.mem_toFinset.1 he))
    have hEx' : ∀ e ∈ E, e ∈ x' := fun e he =>
      (hL.base.spec_iff.1 hx'sp).2.1 (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
    have heb : ∀ e ∈ E, e * b = num e * ∏ e' ∈ hEf.toFinset.erase e, den e' := by
      intro e he
      have hd0 : den e ≠ 0 := (hden e he).2.1
      have h1 := heq e he
      rw [eq_div_iff hd0] at h1
      rw [hb, ← Finset.mul_prod_erase _ _ (hEf.mem_toFinset.2 he), ← mul_assoc, h1]
    have hebM : ∀ e ∈ E, IsMonomialFor x p (e * b) := by
      intro e he
      rw [heb e he]
      exact isMonomialFor_mul (hmx.1 (hnum e he)) (isMonomialFor_prod hpx _ _ fun e' he' =>
        hmx.1 (hden e' (hEf.mem_toFinset.1 (Finset.mem_of_mem_erase he'))))
    have hb0 : b ≠ 0 := hbM.2.1
    set T : Set A.K := insert b ((fun e => e * b) '' E) with hT'
    have hTx : T ⊆ x := by
      rintro z (rfl | ⟨e, he, rfl⟩)
      · exact hbM.1
      · exact (hebM e he).1
    have hbU : IsUnitIn w.R b := isUnitIn_of_mem_radicalIn hcx.1 hpU hbM.2.2 (hcx.1 hbM.1)
    have hTBd : ∀ f ∈ T, IsBoundedOnPolydisc w (fun _ => r) (τ f) (w.v b) := by
      rintro z (rfl | ⟨e, he, rfl⟩)
      · exact monoBd _ hbM
      · refine hGaussBoundRules.mono (monoBd _ (hebM e he)) (fun _ => ⟨hr0, le_rfl⟩) ?_
        rw [w.mul e (hx'.2.1 (hEx' e he)) b (hcx.1 hbM.1)]
        have := apply_le_one_of_hasCenter hx'.2 (hEx' e he)
        have := w.nonneg b
        nlinarith
    have hadj : Algebra.adjoin k ((x : Set A.K) ∪ (fun f => f / b) '' T) =
        Algebra.adjoin k ((x : Set A.K) ∪ E) := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro z (hz | ⟨f, (rfl | ⟨e, he, rfl⟩), rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hz)
        · simp only [div_self hb0]; exact one_mem _
        · simp only [mul_div_cancel_right₀ _ hb0]; exact Algebra.subset_adjoin (Or.inr he)
      · rw [Algebra.adjoin_le_iff]
        rintro z (hz | he)
        · exact Algebra.subset_adjoin (Or.inl hz)
        · exact Algebra.subset_adjoin (Or.inr ⟨z * b, Or.inr ⟨z, he, rfl⟩, mul_div_cancel_right₀ _ hb0⟩)
    have hx'b : x' ∈ spec (normalizedBlowupChart x T b) := by
      show x' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((x : Set A.K) ∪ (fun f => f / b) '' T)))
      rw [hadj]; exact hx'sp
    have hall' : ∀ f ∈ x', IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      hBU.up τ hρ hτ (hL.base.pt hxPt).2.1 hcx.1 hTx (Set.mem_insert b _) hbU hB.1 hTBd hx'b hx'.2
    exact ⟨hall', fun m hm => hBU.mono τ hρ hτ hx'.2.1 hall' hpx' hpU hpBd hm.1 (hmx'.1 hm).2.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

end MonomialsAtLogBlowupPoint
