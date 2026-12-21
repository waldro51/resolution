module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ScaledSubstitution
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions

@[expose] public section

section LogRegularPullback

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : SeminormPoint k K} (hR : w.R = w'.R) (hv : ∀ f, w.v f = w'.v f) :
    w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  simp only at hR hv
  subst hR
  have : v = v' := funext hv
  subst this
  rfl

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : SeminormPoint k K'} {w w' : SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) (fun f => (h.2 f).trans (h'.2 f).symm)

variable {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R :=
  ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => mem_radicalIn_mul (hm.2.2 hf) (hm'.2.2 hf)⟩

theorem one_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, mem_spanIn_singleton]; exact ⟨f, hπ hf, by ring⟩⟩⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {m : K} (hm : m ∈ monomials π R) (n : ℕ) :
    m ^ n ∈ monomials π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomials hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hm

theorem prod_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {α : Type} (s : Finset α) (m : α → K)
    (hm : ∀ a ∈ s, m a ∈ monomials π R) : (∏ a ∈ s, m a) ∈ monomials π R :=
  Finset.prod_induction _ (fun x => x ∈ monomials π R) (fun _ _ h h' => mul_mem_monomials h h') (one_mem_monomials hπ) hm

theorem div_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R)
    (hR : m / m' ∈ R) : m / m' ∈ monomials π R := by
  refine ⟨hR, div_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  refine ⟨hfR, n, ?_⟩
  obtain ⟨a, ha, hfa⟩ := mem_spanIn_singleton.1 hn
  rw [mem_spanIn_singleton]
  exact ⟨a * m', R.mul_mem ha hm'.1, by rw [hfa]; field_simp [hm'.2.1]⟩

theorem pullback_boundaryIdeal_subset (hL : CommutativeAlgebraHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) (z : Subalgebra k K) : pullback F.X F.π z ⊆ z := by
  apply spanIn_subset
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 ((hL.idls.at_pt (isOpenIn_self hL F.var) F.idl hR).1 hf)

theorem isCenterOnModel_unique (hC : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} {w : SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K} (h : IsCenterOnBlowup F s w R) (h' : IsCenterOnBlowup F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem isLogRegular_pullback_of_isLogRegularAtCenter (hC : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} {w : SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) {R : Subalgebra k K} (h : IsCenterOnBlowup F s w R) : IsLogRegular (pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [isCenterOnModel_unique hC hs hw h h']
  exact hg'

theorem isUnitIn_iff_toFun_eq_one_of_hasCenter {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hf : f ∈ R) :
    IsUnitIn R f ↔ w.v f = 1 := by
  constructor
  · intro hu
    have h1 := (hc.2 f hf).1
    by_contra hne
    exact ((hc.2 f hf).2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro h1
    by_contra hn
    have := (hc.2 f hf).2.2 hn
    linarith

theorem exists_dominates_of_mem_normalizedBlowup {W : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem prod_zpow_eq_div_prod_pow_toNat {β : Type} (s : Finset β) (w : β → K) (e : β → ℤ) (hw : ∀ b, w b ≠ 0) :
    ∏ b ∈ s, w b ^ e b = (∏ b ∈ s, w b ^ (e b).toNat) / ∏ b ∈ s, w b ^ (-(e b)).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (e b)]
  rw [zpow_sub₀ (hw b), zpow_natCast, zpow_natCast]

theorem integralClosureIdeal_spanIn (R : Subalgebra k K) (I : Set K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal spanIn
  simp only [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem spanIn_pullback (W : BirationalSpace k K) (J : IdealSheaf k K) (S : Subalgebra k K) : spanIn S (pullback W J S) = pullback W J S := by
  unfold pullback
  exact spanIn_spanIn _ _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end LogRegularPullback

section SeminormUnits

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {f g : K} (hf : IsUnitIn R f) (hg : IsUnitIn R g) : IsUnitIn R (f * g) :=
  ⟨R.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact R.mul_mem hf.2.2 hg.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {f : K} (hf : IsUnitIn R f) : IsUnitIn R f⁻¹ :=
  ⟨hf.2.2, inv_ne_zero hf.2.1, by rw [inv_inv]; exact hf.1⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_zpow {R : Subalgebra k K} {f : K} (hf : IsUnitIn R f) (n : ℤ) : IsUnitIn R (f ^ n) := by
  have hnat : ∀ m : ℕ, IsUnitIn R (f ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact isUnitIn_one R
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hf
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat m
  | negSucc m => rw [zpow_negSucc]; exact isUnitIn_inv (hnat _)

theorem isUnitIn_prod {R : Subalgebra k K} {β : Type} (s : Finset β) (f : β → K)
    (hf : ∀ b ∈ s, IsUnitIn R (f b)) : IsUnitIn R (∏ b ∈ s, f b) :=
  Finset.prod_induction _ (fun x => IsUnitIn R x) (fun _ _ h h' => isUnitIn_mul h h') (isUnitIn_one R) hf

theorem isUnitIn_div {R : Subalgebra k K} {f g : K} (hf : IsUnitIn R f) (hg : IsUnitIn R g) :
    IsUnitIn R (f / g) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hf (isUnitIn_inv hg)

theorem toFun_mul (w : SeminormPoint k K) {f g : K} (hf : IsUnitIn w.R f) (hg : IsUnitIn w.R g) :
    w.v (f * g) = w.v f * w.v g :=
  w.mul f hf.1 g hg.1

theorem toFun_pos (w : SeminormPoint k K) {f : K} (hf : IsUnitIn w.R f) : 0 < w.v f := by
  rcases (w.nonneg f).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp f hf.1).1 h.symm) (not_not.2 hf)

theorem toFun_inv (w : SeminormPoint k K) {f : K} (hf : IsUnitIn w.R f) : w.v f⁻¹ = (w.v f)⁻¹ := by
  have h1 : w.v f * w.v f⁻¹ = 1 := by
    rw [← toFun_mul w hf (isUnitIn_inv hf), mul_inv_cancel₀ hf.2.1, w.one]
  exact eq_inv_of_mul_eq_one_right h1

theorem toFun_div (w : SeminormPoint k K) {f g : K} (hf : IsUnitIn w.R f) (hg : IsUnitIn w.R g) :
    w.v (f / g) = w.v f / w.v g := by
  rw [div_eq_mul_inv, toFun_mul w hf (isUnitIn_inv hg), toFun_inv w hg, div_eq_mul_inv]

theorem toFun_zpow (w : SeminormPoint k K) {f : K} (hf : IsUnitIn w.R f) (n : ℤ) : w.v (f ^ n) = w.v f ^ n := by
  have hnat : ∀ m : ℕ, w.v (f ^ m) = w.v f ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, w.one]
    | succ m ih =>
      have hm : IsUnitIn w.R (f ^ m) := by
        have := isUnitIn_zpow hf (m : ℤ)
        rwa [zpow_natCast] at this
      rw [pow_succ, toFun_mul w hm hf, ih, pow_succ]
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat m
  | negSucc m =>
    have hm : IsUnitIn w.R (f ^ (m + 1)) := by
      have := isUnitIn_zpow hf ((m + 1 : ℕ) : ℤ)
      rwa [zpow_natCast] at this
    rw [zpow_negSucc, zpow_negSucc, toFun_inv w hm, hnat]

theorem toFun_prod (w : SeminormPoint k K) {β : Type} (s : Finset β) (f : β → K)
    (hf : ∀ b ∈ s, IsUnitIn w.R (f b)) : w.v (∏ b ∈ s, f b) = ∏ b ∈ s, w.v (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      toFun_mul w (hf a (Finset.mem_insert_self a s))
        (isUnitIn_prod s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

theorem exists_isMin_mul_le_one_of_pred {L : Type} [Fintype L] (Fz : L → Prop) (a b : L → ℝ) (D : ℝ) (hD : 1 ≤ D)
    (ha : ∀ l, 0 < a l) (hb : ∀ l, D⁻¹ ≤ b l ∧ b l ≤ D)
    (hex : ∃ l, Fz l ∧ D * a l ≤ 1 ∧ ∀ l', ¬ Fz l' → D ^ 2 * a l ≤ a l') :
    ∃ l₀, Fz l₀ ∧ a l₀ * b l₀ ≤ 1 ∧ ∀ l, a l₀ * b l₀ ≤ a l * b l := by
  classical
  obtain ⟨ls, hls, hD1, hD2⟩ := hex
  obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Fz) (fun l => a l * b l)
    ⟨ls, by simpa using hls⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ hmin
  have hDpos : 0 < D := by linarith
  have hls' : a l₀ * b l₀ ≤ a ls * b ls := hmin ls hls
  have hbls : a ls * b ls ≤ D * a ls := by
    have := (hb ls).2
    have := ha ls
    nlinarith
  refine ⟨l₀, hl₀, by linarith, fun l => ?_⟩
  by_cases hl : Fz l
  · exact hmin l hl
  · have h1 := hD2 l hl
    have h2 := (hb l).1
    have h3 : D * a ls ≤ a l * D⁻¹ := by
      rw [le_mul_inv_iff₀ hDpos]
      nlinarith [ha ls]
    have h4 : a l * D⁻¹ ≤ a l * b l := mul_le_mul_of_nonneg_left h2 (ha l).le
    linarith

theorem mem_of_hasCenter_of_toFun_le_one {w : SeminormPoint k K} {x : Subalgebra k K} (hc : w.HasCenterOn x) {f : K} (hf : IsUnitIn w.R f)
    (hle : w.v f ≤ 1) (h : f ∈ x ∨ f⁻¹ ∈ x) : f ∈ x := by
  rcases h with h | h
  · exact h
  · have h1 : w.v f⁻¹ ≤ 1 := (hc.2 _ h).1
    rw [toFun_inv w hf] at h1
    have hpos := toFun_pos w hf
    have h2 : w.v f = 1 := by
      have : 1 ≤ w.v f := by rwa [inv_le_one₀ hpos] at h1
      linarith
    have h3 : w.v f⁻¹ = 1 := by rw [toFun_inv w hf, h2, inv_one]
    have hu : IsUnitIn x f⁻¹ := (isUnitIn_iff_toFun_eq_one_of_hasCenter hc h).2 h3
    have := hu.2.2
    rwa [inv_inv] at this

theorem movesVisibly_mono {σ : Type} {R R' : Subalgebra k K} (h : R ≤ R') {M : Set K}
    {τ : K → MvPowerSeries σ K} (hv : MovesVisibly R M τ) : MovesVisibly R' M τ := by
  obtain ⟨d, hd, hc⟩ := hv
  refine ⟨d, hd, ?_⟩
  rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
  · exact Or.inl ⟨f, h hf, isUnitIn_of_le h hu⟩
  · exact Or.inr ⟨m, hm, isUnitIn_of_le h hu⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end SeminormUnits

section RescaleFamily

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isExtensionFixing_apply_eq_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'}
    {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ K'} (h : IsExtensionFixing i v τ τ') (f : K) :
    τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isConstantCoeffSection_mul_one_add_X (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
    [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') (hind : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (a : ι) :
    ∃ θ : PowerSeriesHom k K' Unit, IsConstantCoeffSection θ ∧ (∀ f, θ (i f) = C (i f)) ∧
      ∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit K' :=
    (((Algebra.ofId K' (MvPowerSeries Unit K')).restrictScalars k).comp i).restrictScalars (⊥ : Subfield k)
  have hψ : ∀ f, ψ f = C (i f) := fun f => rfl
  obtain ⟨θ, hθm, hθi, hθv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun b => if b = a then C (v b) * (1 + X ()) else C (v b)) hind hgen
    (fun f => by rw [hψ, constantCoeff_C]) (fun b => by split_ifs <;> simp)
  exact ⟨θ, hθm, fun f => by rw [hθi, hψ], hθv⟩

theorem isUnitMultiple_div (hSA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {S : Subalgebra k K}
    {τ : PowerSeriesHom k K σ} {a b : K} (ha : IsUnitMultiple (S : Set K) τ a) (hb : IsUnitMultiple (S : Set K) τ b) (hb0 : b ≠ 0) :
    IsUnitMultiple (S : Set K) τ (a / b) := by
  rw [div_eq_mul_inv]
  exact isUnitMultiple_mul ha (isUnitMultiple_inv hSA hb0 hb)

theorem rescaleFamily_one {K : Type u} [Field K] {σ : Type} (τ : K → MvPowerSeries σ K) : rescaleFamily (fun _ => (1 : K)) τ = τ := by
  funext f
  show rescale (fun _ => (1 : K)) (τ f) = τ f
  ext d
  rw [coeff_rescale_const]
  simp

theorem movesVisibly_rescaleFamily_of_axis {K : Type u} [Field K] [Algebra k K] {σ : Type} {q : K → MvPowerSeries σ K}
    {α : K → MvPowerSeries Unit K} (l : σ)
    (hcoef : ∀ f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α f))
    {R : Subalgebra k K} {M : Set K} {v : K} (h : MovesVisibly R M (rescaleFamily (fun _ => v) α)) : MovesVisibly R M (rescaleFamily (fun _ => v) q) := by
  obtain ⟨d, hd, hc⟩ := h
  have hdd : d = Finsupp.single () (d ()) := by
    refine Finsupp.ext fun t => ?_
    cases t
    simp
  have ha : d () ≠ 0 := by
    intro h0
    apply hd
    rw [hdd, h0, Finsupp.single_zero]
  have key : ∀ f, coeff (Finsupp.single l (d ())) (rescaleFamily (fun _ => v) q f) = coeff d (rescaleFamily (fun _ => v) α f) := by
    intro f
    simp only [rescaleFamily]
    rw [coeff_rescale_const, coeff_rescale_const, hcoef f (d ()), hdd]
    simp
  refine ⟨Finsupp.single l (d ()), Finsupp.single_ne_zero.2 ha, ?_⟩
  rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
  · exact Or.inl ⟨f, hf, by rw [key]; exact hu⟩
  · exact Or.inr ⟨m, hm, by rw [key]; exact hu⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end RescaleFamily

section GoodIdealOnSquare

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists in
theorem goodIdealOnSquareExists_of_properties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k)
    (hCa : BallAppending.OrderCalculus k) (hGE : GaussExtensionProperties k) (hRS : RegularChartLogCoord k) (hAC : BallIsProductOfAxes k) (hRF : RhoCriteria k) (hRB : LogBallCriterion k)
    (hOr : StableBlowupOrdersMonomials k) (hDi : ScaledDirectionTransfers k) (hHA : HasseOperatorsLowerWeight k) (hSq : GaussPointsOfSquare k) (hMC : MonomialsMapToCube k) (hIM : IntegralClosureMul k)
    (hPC : PrincipalPullbackToCube k) (hHM : IntegralClosureMonomialOnSquare k) (hBB : ExistsTranslationBallAtCubeCenter k) (hTK : TorusPreservesStableModelPoints k) (hAD : LogBlowupPreservedByScalingMove k) (hVC : ComplementVarsIndependent k)
    (hLogBlowupLiftsToCube : LogBlowupLiftsToCube k) : GoodIdealOnSquareExists k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin X υ _ N c AU B iU u jc jU η' hc hsq hgη hθ
  classical
  obtain ⟨I, z, hIst, hzI, hgz, hJ0z, hJdz, hγ⟩ := hθ
  choose cp κ ℓ Fz hκic hκμ hℓ hFz hax using hγ
  let vv : (γ : X.Γ) → (X.C γ).CoordinateIndex → B.K := fun γ l =>
    jU (u (ℓ γ l)) * jc (∏ b, μ b ^ X.e γ l b) / jU (κ γ (∏ b, μ b ^ X.e γ l b))
  let S : Finset B.K := insert 1 (Finset.univ.image fun p : (Σ γ, (X.C γ).CoordinateIndex) => vv p.1 p.2)
  have hIidl : IsCoherentIdeal AU.space I := hIst.1.1
  have hzPt : IsPoint z := isPoint_of_mem_normalizedBlowup hL AU.F.var hIidl hzI.1
  have hzL : IsLocalSubalgebra z := (hL.base.pt hzPt).1
  have hzover := exists_dominates_of_mem_normalizedBlowup hzI.1
  have hMonomialsMapToCube := hMC A₀ AU iU υ u N hsq.cU z hzL hzover
  have hπz : AU.boundaryIdeal z ⊆ z := pullback_boundaryIdeal_subset hL AU.F z
  have hu0 : ∀ a, jU (u a) ≠ 0 := fun a => (map_ne_zero jU).2 (hMonomialsMapToCube.1 a).2.1
  have hSform : ∀ f ∈ S, ∃ a ∈ monomials AU.boundaryIdeal z, ∃ b ∈ monomials AU.boundaryIdeal z, ∃ n : ι → ℤ,
      f = jU a / jU b * ∏ t, jc (μ t) ^ n t := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨1, one_mem_monomials hπz, 1, one_mem_monomials hπz, 0, by simp⟩
    · obtain ⟨⟨γ, l⟩, -, rfl⟩ := Finset.mem_image.1 hf
      refine ⟨u (ℓ γ l) * ∏ b, u (cp γ b) ^ (-(X.e γ l b)).toNat,
        mul_mem_monomials (hMonomialsMapToCube.1 _) (prod_mem_monomials hπz _ _ fun b _ => pow_mem_monomials hπz (hMonomialsMapToCube.1 _) _),
        ∏ b, u (cp γ b) ^ (X.e γ l b).toNat, prod_mem_monomials hπz _ _ fun b _ => pow_mem_monomials hπz (hMonomialsMapToCube.1 _) _,
        X.e γ l, ?_⟩
      show jU (u (ℓ γ l)) * jc (∏ b, μ b ^ X.e γ l b) / jU (κ γ (∏ b, μ b ^ X.e γ l b)) = _
      have h1 : jU (κ γ (∏ b, μ b ^ X.e γ l b)) = ∏ b, jU (u (cp γ b)) ^ X.e γ l b := by
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [map_zpow₀, map_zpow₀, (hκμ γ b).1]
      rw [h1, prod_zpow_eq_div_prod_pow_toNat _ _ _ (fun b => hu0 _), map_prod]
      simp only [map_mul, map_prod, map_pow, map_zpow₀]
      have h2 : ∏ b, jU (u (cp γ b)) ^ (X.e γ l b).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu0 _)
      have h3 : ∏ b, jU (u (cp γ b)) ^ (-(X.e γ l b)).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu0 _)
      field_simp
  obtain ⟨O, hOst, hO⟩ := hOr AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU I z S hIst hzI.1 hSform
  obtain ⟨P, hPst, hPpull, hPmono⟩ := hHM A₀ Ac AU B ι υ ic μ iU u N jc jU X.Ξ₁ X.S X.J X.n z hin.cube hsq X.st
    X.J_st X.hom hzL hzover hJdz
  set W₀ := pullbackIdeal jU AU.space I with hW₀
  set t₁ := pullbackIdeal jc Ac.space X.Ξ₁ with ht₁
  set W := mulIdeal (mulIdeal W₀ (mulIdeal t₁ P)) O with hWdef
  have hW₀st : B.IsStable W₀ := (hFL.cubeProperties AU B jU ι _ _ hsq.BU).2.2.2.1 I hIst
  have ht₁st : B.IsStable t₁ := (hFL.cubeProperties Ac B jc υ _ _ hsq.Bc).2.2.2.1 X.Ξ₁ X.st
  have hmul : ∀ a b, B.IsStable a → B.IsStable b → B.IsStable (mulIdeal a b) := fun a b ha hb => ((hCa.see.st B).2.2 a b ha hb).1
  have hWst : B.IsStable W := hmul _ _ (hmul _ _ hW₀st (hmul _ _ ht₁st hPst)) hOst
  refine ⟨W, hWst, fun r hr ζ hζ => ?_⟩
  obtain ⟨hη't, hζt, hζη', ζ', hζ't, hζ'g, hζζ'⟩ :=
    hSq A₀ Ac AU B ι υ ic μ iU u N jc jU c r η η' ζ hin.cube hsq hin.mem hc hr hgη hζ
  obtain ⟨y₀, hy₀, -⟩ := hCa.cn.ex hW₀st.1 hζt
  have hgd₀ : IsLogRegularAtCenter B.F W₀ ζ :=
    (hFL.cubeGood AU B jU ι _ _ hsq.BU I hIst.1 ζ hζt η' hζη'.1 ⟨z, hzI, hgz⟩).1
  have hgy₀ : IsLogRegular B.boundaryIdeal y₀ := isLogRegular_pullback_of_isLogRegularAtCenter hCa hW₀st.1 hζt hgd₀ hy₀
  have hy₀z : Dominates y₀ (z.map jU) := by
    obtain ⟨w, -, hres, -, -, hdom⟩ := (hFL.cubeProperties AU B jU ι _ _ hsq.BU).2.2.2.2.2.2.1 ζ hζt
    rw [isRestriction_unique hres hζη'.1] at hdom
    exact hdom I hIst.1 z y₀ hzI hy₀
  obtain ⟨x, hx, -⟩ := hCa.cn.ex hWst.1 hζt
  have hprW : IsPrincipalAt (pullback B.space W) x := (hL.normalizedBlowup.var B.F.var hWst.1.1).2.2.1 x hx.1
  have hQ1 : B.F.IsAdmissibleIdeal B.space (mulIdeal W₀ (mulIdeal t₁ P)) := (hmul _ _ hW₀st (hmul _ _ ht₁st hPst)).1
  have hQ2 : B.F.IsAdmissibleIdeal B.space (mulIdeal t₁ P) := (hmul _ _ ht₁st hPst).1
  obtain ⟨hpr1, hprO⟩ := (hCa.cn.pr_mul hWst.1 hQ1 hOst.1 hx.1).1 hprW
  obtain ⟨hprW₀, hpr2⟩ := (hCa.cn.pr_mul hWst.1 hW₀st.1 hQ2 hx.1).1 hpr1
  obtain ⟨hprt₁, hprP⟩ := (hCa.cn.pr_mul hWst.1 ht₁st.1 hPst.1 hx.1).1 hpr2
  have hxy₀ : Dominates x y₀ := (hCa.cn.dom hW₀st.1 hWst.1 hζt hy₀ hx).2 hprW₀
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL B.F.var hWst.1.1 hx.1
  have hxL : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hy₀Pt : IsPoint y₀ := isPoint_of_mem_normalizedBlowup hL B.F.var hW₀st.1.1 hy₀.1
  have hy₀L : IsLocalSubalgebra y₀ := (hL.base.pt hy₀Pt).1
  obtain ⟨Ry₀, hRy₀, hdRy₀⟩ := exists_dominates_of_mem_normalizedBlowup hy₀.1
  obtain ⟨Rx, hRx, hdRx⟩ := exists_dominates_of_mem_normalizedBlowup hx.1
  have hxz : Dominates x (z.map jU) := dominates_trans hxy₀ hy₀z
  have hTicl : ∃ T ⊆ monomials B.boundaryIdeal y₀, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ (pullback B.space W y₀) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ T := by
    obtain ⟨m₀, hm₀, hm₀g, -⟩ := hCa.cn.pr_mono hW₀st.1 hW₀st.1 hy₀.1
      ((hL.normalizedBlowup.var B.F.var hW₀st.1.1).2.2.1 y₀ hy₀.1)
    obtain ⟨TH, hTH, hTHicl⟩ := hPmono y₀ hy₀Pt ⟨Ry₀, hRy₀, hdRy₀⟩ hy₀z
    obtain ⟨TO, hTO, -, hTOg⟩ := (hO y₀ hy₀L ⟨Ry₀, hRy₀, hdRy₀⟩ hy₀z).1
    have hops := fun (I' J' : IdealSheaf k B.K) => (hL.idls.pull_ops (W := B.space) (I := I') (J := J') B.F.var hy₀L
      ⟨Ry₀, hRy₀, hdRy₀⟩).1
    have e1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ (pullback B.space (mulIdeal W₀ (mulIdeal t₁ P)) y₀) =
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ {f | ∃ a ∈ ({m₀} : Set B.K), ∃ b ∈ TH, f = a * b} := by
      have h := hIM y₀ (pullback B.space W₀ y₀) (pullback B.space (mulIdeal t₁ P) y₀) {m₀} TH hy₀Pt (by rw [hm₀g, integralClosureIdeal_spanIn]) hTHicl
      rw [spanIn_pullback, spanIn_pullback] at h
      rw [hops, mulIdeal, integralClosureIdeal_spanIn]
      exact h
    refine ⟨{f | ∃ a ∈ {f | ∃ a ∈ ({m₀} : Set B.K), ∃ b ∈ TH, f = a * b}, ∃ b ∈ TO, f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ⟨a', rfl, b', hb', rfl⟩, b, hb, rfl⟩
      exact mul_mem_monomials (mul_mem_monomials hm₀ (hTH hb')) (hTO hb)
    · have h := hIM y₀ (pullback B.space (mulIdeal W₀ (mulIdeal t₁ P)) y₀) (pullback B.space O y₀) _ TO hy₀Pt e1 (by rw [hTOg, integralClosureIdeal_spanIn])
      rw [spanIn_pullback, spanIn_pullback] at h
      rw [hWdef, hops, mulIdeal, integralClosureIdeal_spanIn]
      exact h
  obtain ⟨T, hT, hTe⟩ := hTicl
  have hLB₀ : IsLogBlowupPoint B.boundaryIdeal y₀ x := hCa.lb.mono hW₀st.1 hWst.1 hζt hy₀ hx hxy₀ hT hTe
  have hgx : IsLogRegular B.boundaryIdeal x := (hCa.lb.good B.pp hW₀st.1 hWst.1 hζt hy₀ hx hgy₀ hLB₀).1
  refine ⟨⟨x, hx, hgx⟩, ⟨x, hx, hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq J₀ hin.stJ z x hzL hzover hxPt
    ⟨Rx, hRx, hdRx⟩ hxz hJ0z⟩, fun hrQ => ?_⟩
  obtain ⟨γ, hcen, hbnd⟩ := X.cover r hrQ ζ' hζ'g
  obtain ⟨-, -, hCnγ, hrad, htform, heform, -⟩ := X.cell γ
  have hCnR : IsCenterOnBlowup Ac.F X.Ξ₁ ζ' (X.C γ).R := ⟨hCnγ.1, hcen⟩
  obtain ⟨y, hy, -⟩ := hCa.cn.ex ht₁st.1 hζt
  obtain ⟨hgy, q, hball, hqy, hsc, hs⟩ := hBB Ac B υ jc (fun a => jU (u a)) N hsq.Bc X.Ξ₁ ζ' (X.ζ γ) ζ (X.C γ) y X.st
    hζ't hζt hζζ'.1 hCnR hrad hy
  have hxy : Dominates x y := (hCa.cn.dom ht₁st.1 hWst.1 hζt hy hx).2 hprt₁
  have hVars0 : IsPureTranscendentalBy (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) := ⟨hsq.B0.indep, hsq.B0.gen⟩
  have hpos : ∀ a, 0 < Sum.elim r c a := by
    rintro (b | a)
    · exact lt_trans (Real.exp_pos _) (hr b).1
    · exact lt_trans (Real.exp_pos _) (hc a).1
  have hUV := (hGE.top hVars0 hζ hpos).2
  have hUμ : ∀ b, IsUnitIn ζ.R (jc (μ b)) := fun b => hUV (Sum.inl b)
  have hUu : ∀ a, IsUnitIn ζ.R (jU (u a)) := fun a => hUV (Sum.inr a)
  have hvμ : ∀ b, ζ.v (jc (μ b)) = r b := fun b => hζ.2.2.1 (Sum.inl b)
  have hvu : ∀ a, ζ.v (jU (u a)) = c a := fun a => hζ.2.2.1 (Sum.inr a)
  have hvvform : ∀ γ' l, vv γ' l = jU (u (ℓ γ' l)) * (∏ b, jc (μ b) ^ X.e γ' l b) /
      ∏ b, jU (u (cp γ' b)) ^ X.e γ' l b := by
    intro γ' l
    show jU (u (ℓ γ' l)) * jc (∏ b, μ b ^ X.e γ' l b) / jU (κ γ' (∏ b, μ b ^ X.e γ' l b)) = _
    rw [map_prod, map_prod, map_prod]
    simp only [map_zpow₀, (hκμ γ' _).1]
  have hUvv : ∀ l, IsUnitIn ζ.R (vv γ l) := by
    intro l; rw [hvvform]
    exact isUnitIn_div (isUnitIn_mul (hUu _) (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUμ b) _))
      (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUu _) _)
  have hvvv : ∀ l, ζ.v (vv γ l) = c (ℓ γ l) * ∏ b, (r b / X.r γ b) ^ X.e γ l b := by
    intro l; rw [hvvform]
    rw [toFun_div ζ (isUnitIn_mul (hUu _) (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUμ b) _))
      (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUu _) _),
      toFun_mul ζ (hUu _) (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUμ b) _),
      toFun_prod ζ _ _ fun b _ => isUnitIn_zpow (hUμ b) _, toFun_prod ζ _ _ fun b _ => isUnitIn_zpow (hUu _) _, hvu]
    simp only [toFun_zpow ζ (hUμ _), toFun_zpow ζ (hUu _), hvμ, hvu, (hκμ γ _).2, div_zpow]
    rw [Finset.prod_div_distrib, mul_div_assoc]
  obtain ⟨l₀, hFl₀, hl₀1, hl₀min⟩ := exists_isMin_mul_le_one_of_pred (Fz γ) (fun l => c (ℓ γ l))
    (fun l => ∏ b, (r b / X.r γ b) ^ X.e γ l b) X.D X.D_ge (fun l => lt_trans (Real.exp_pos _) (hc _).1) hbnd (hFz γ)
  set v₀ := vv γ l₀ with hv₀
  have hOx := (hO x hxL ⟨Rx, hRx, hdRx⟩ hxz).2 hprO
  have hvvS : ∀ l, vv γ l ∈ S := fun l => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨γ, l⟩, Finset.mem_univ _, rfl⟩)
  have h1S : (1 : B.K) ∈ S := Finset.mem_insert_self _ _
  have hv₀x : v₀ ∈ x := by
    have h := hOx v₀ (hvvS l₀) 1 h1S
    rw [div_one, one_div] at h
    exact mem_of_hasCenter_of_toFun_le_one hx.2 (hUvv l₀) (by rw [hvvv]; exact hl₀1) h
  have hv₀l : ∀ l, v₀ / vv γ l ∈ x := by
    intro l
    have h := hOx v₀ (hvvS l₀) (vv γ l) (hvvS l)
    rw [← inv_div v₀ (vv γ l)] at h
    refine mem_of_hasCenter_of_toFun_le_one hx.2 (isUnitIn_div (hUvv l₀) (hUvv l)) ?_ h
    rw [toFun_div ζ (hUvv l₀) (hUvv l), div_le_one (toFun_pos ζ (hUvv l)), hvvv, hvvv]
    exact hl₀min l
  have hVc : IsPureTranscendentalBy jc (fun a => jU (u a)) := ⟨hsq.Bc.indep, hsq.Bc.gen⟩
  choose αc hαc _hαcK using (hRS.ball (X.C γ)).2.1
  choose αB hαBm hαBe using fun l => (hGE.extM hVc).1 (αc l) (hαc l).1
  choose θ hθm hθi hθv using fun a => exists_isConstantCoeffSection_mul_one_add_X hFC.hSeriesHomExtension jc (fun a => jU (u a)) hsq.Bc.indep hsq.Bc.gen a
  let sco : (X.C γ).CoordinateIndex ⊕ υ → B.K := Sum.elim (fun l => jc ((X.C γ).coord l)) fun a => jU (u a)
  let εB : (X.C γ).CoordinateIndex ⊕ υ → Bool := Sum.elim (X.C γ).isLogCoord fun _ => true
  let α : (X.C γ).CoordinateIndex ⊕ υ → PowerSeriesHom k B.K Unit := Sum.elim αB θ
  have hαax : ∀ l, IsConstantCoeffSection (α l) ∧ ∀ i, α l (sco i) = if i = l then
      (if εB i then C (sco i) * (1 + MvPowerSeries.X ()) else C (sco i) + MvPowerSeries.X ()) else C (sco i) := by
    rintro (l | a)
    · refine ⟨hαBm l, ?_⟩
      rintro (i | b)
      · show αB l (jc ((X.C γ).coord i)) = if Sum.inl i = Sum.inl l then
          (if (X.C γ).isLogCoord i then C (jc ((X.C γ).coord i)) * (1 + MvPowerSeries.X ()) else C (jc ((X.C γ).coord i)) + MvPowerSeries.X ())
          else C (jc ((X.C γ).coord i))
        rw [isExtensionFixing_apply_eq_map (hαBe l), (hαc l).2 i]
        by_cases h : i = l
        · subst h
          simp only [if_true]
          split_ifs <;> simp [map_mul, map_add]
        · rw [if_neg h, if_neg (by simpa using h)]
          simp
      · show αB l (jU (u b)) = if (Sum.inr b : (X.C γ).CoordinateIndex ⊕ υ) = Sum.inl l then _ else C (jU (u b))
        rw [(hαBe l).2 b, if_neg (by simp)]
    · refine ⟨hθm a, ?_⟩
      rintro (i | b)
      · show θ a (jc ((X.C γ).coord i)) = if (Sum.inl i : (X.C γ).CoordinateIndex ⊕ υ) = Sum.inr a then _ else C (jc ((X.C γ).coord i))
        rw [hθi a, if_neg (by simp)]
      · show θ a (jU (u b)) = if (Sum.inr b : (X.C γ).CoordinateIndex ⊕ υ) = Sum.inr a then
          (if true then C (jU (u b)) * (1 + MvPowerSeries.X ()) else C (jU (u b)) + MvPowerSeries.X ()) else C (jU (u b))
        rw [hθv a b]
        by_cases h : b = a
        · subst h; simp
        · rw [if_neg h, if_neg (by simpa using h)]
  obtain ⟨hcoef, -, hkp⟩ := hAC q sco εB α hball hαax
  have hπx : B.boundaryIdeal x ⊆ x := pullback_boundaryIdeal_subset hL B.F x
  have hMBx := hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU x hxL ⟨Rx, hRx, hdRx⟩
  have hMBz := (hMBx.2 z hzL hzover hxz).1
  have hv₀M : v₀ ∈ monomials B.boundaryIdeal x := by
    obtain ⟨a, ha, b, hb, n, hn⟩ := hSform v₀ (hvvS l₀)
    have hμ0 : ∀ t, jc (μ t) ≠ 0 := fun t => (hMBx.1 t).2.1
    rw [prod_zpow_eq_div_prod_pow_toNat _ _ _ hμ0, div_mul_div_comm] at hn
    rw [hn] at hv₀x ⊢
    exact div_mem_monomials (mul_mem_monomials (hMBz a ha) (prod_mem_monomials hπx _ _ fun t _ => pow_mem_monomials hπx (hMBx.1 t) _))
      (mul_mem_monomials (hMBz b hb) (prod_mem_monomials hπx _ _ fun t _ => pow_mem_monomials hπx (hMBx.1 t) _)) hv₀x
  have hSA := hFC.seriesExpansion_exists
  let Mr : Set AU.K := {m | ∃ a ∈ monomials AU.boundaryIdeal z, ∃ b ∈ monomials AU.boundaryIdeal z, m = a / b}
  let M' : Set B.K := jU '' Mr ∪ Set.range fun b => jc (μ b)
  have hVic : IsPureTranscendentalBy ic μ := ⟨hin.cube.indep, hin.cube.gen⟩
  have hDict : ∀ l, Preserves (rescaleFamily (fun _ => vv γ l) (αB l)) x ∧
      (∀ m ∈ monomials B.boundaryIdeal x, IsUnitMultiple x (rescaleFamily (fun _ => vv γ l) (αB l)) m) ∧
      (Fz γ l → MovesVisibly x M' (rescaleFamily (fun _ => vv γ l) (αB l))) := by
    intro l
    have hVκ := hVC A₀ Ac AU ι υ ic μ iU u N (cp γ) (κ γ) hin.cube hsq.cU (hκic γ) (fun b => (hκμ γ b).1)
    obtain ⟨αU, -, hαUe⟩ := (hGE.extM hVκ).1 (αc l) (hαc l).1
    obtain ⟨hkU, hsU, hvisU⟩ := hax γ l (αc l) αU (hαc l) hαUe
    choose θU hθUm hθUi hθUv using fun b => exists_isConstantCoeffSection_mul_one_add_X hFC.hSeriesHomExtension iU u hsq.cU.indep hsq.cU.gen (cp γ b)
    have hπzs : AU.boundaryIdeal z ⊆ z := hπz
    have hθUc : ∀ b, (∀ f, θU b (κ γ (ic f)) = C (κ γ (ic f))) ∧
        (∀ a : {a // a ∉ Set.range (cp γ)}, θU b (u a) = C (u a)) ∧
        (∀ b', θU b (κ γ (μ b')) = if b' = b then C (κ γ (μ b')) * (1 + MvPowerSeries.X ()) else C (κ γ (μ b'))) ∧
        Preserves (θU b) z ∧ ∀ m ∈ Mr, IsUnitMultiple z (θU b) m := by
      intro b
      obtain ⟨hk, hsc'⟩ := hTK A₀ AU iU υ u N hsq.cU I z (cp γ b) (θU b) hIst hzI.1 (hθUi b) (hθUv b)
      refine ⟨fun f => by rw [hκic γ f, hθUi b], fun a => ?_, fun b' => ?_, hk, ?_⟩
      · rw [hθUv b, if_neg (fun h => a.2 ⟨b, h.symm⟩)]
      · rw [(hκμ γ b').1, hθUv b]
        by_cases h : b' = b
        · subst h; simp
        · rw [if_neg (fun h' => h ((cp γ).injective h')), if_neg h]
      · rintro m ⟨a, ha, a', ha', rfl⟩
        exact isUnitMultiple_div hSA (hsc' a ha) (hsc' a' ha') ha'.2.1
    have hsUH : ∀ m ∈ monomials AU.boundaryIdeal z, IsUnitMultiple (z : Set AU.K) (rescaleComp (u (ℓ γ l)) αU) m := fun m hm => by
      have := hsU m hm; simpa only [IsUnitMultiple, rescaleComp_apply] using this
    have hsUr : ∀ m ∈ Mr, IsUnitMultiple (z : Set AU.K) (rescaleFamily (fun _ => u (ℓ γ l)) αU) m := by
      rintro m ⟨a, ha, a', ha', rfl⟩
      have := isUnitMultiple_div hSA (hsUH a ha) (hsUH a' ha') ha'.2.1
      simpa only [IsUnitMultiple, rescaleComp_apply] using this
    have hαBe' : IsExtensionFixing jc (Sum.elim (fun b => jU (κ γ (μ b))) fun a : {a // a ∉ Set.range (cp γ)} => jU (u a))
        (αc l) (αB l) := by
      refine ⟨(hαBe l).1, ?_⟩
      rintro (b | a)
      · show αB l (jU (κ γ (μ b))) = C (jU (κ γ (μ b)))
        rw [(hκμ γ b).1]; exact (hαBe l).2 _
      · exact (hαBe l).2 _
    have hMr1 : ∀ m ∈ monomials AU.boundaryIdeal z, m ∈ Mr := fun m hm => ⟨m, hm, 1, one_mem_monomials hπz, (div_one m).symm⟩
    obtain ⟨hkB, hsB, hsμ, hvisB⟩ := hDi ic μ (κ γ) (fun a : {a // a ∉ Set.range (cp γ)} => u a) jc jU (αc l) αU
      (αB l) θU (X.e γ l) z Mr (u (ℓ γ l)) hVic hVκ (fun f => by rw [hκic γ f]; exact hsq.comm f) (hαc l).1
      (hHA ic μ (X.C γ) l (αc l) (X.e γ l) hVic (hαc l) htform (heform l)) hαUe hαBe' hθUc hzL
      ⟨⟨ℓ γ l, hℓ γ l⟩, rfl⟩ (fun b => by rw [(hκμ γ b).1]; exact hMr1 _ (hMonomialsMapToCube.1 _))
      (by rintro m ⟨a, ha, a', ha', rfl⟩; exact div_ne_zero ha.2.1 ha'.2.1) hkU hsUr
    have hkBH : Preserves (rescaleComp (vv γ l) (αB l)) (z.map jU : Set B.K) := fun f hf d => by
      rw [rescaleComp_apply]; exact hkB f hf d
    obtain ⟨hkx', hsx'⟩ := hAD AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU I W η' ζ z y₀ x Unit
      (rescaleComp (vv γ l) (αB l)) hIst hWst hη't hζt hζη'.1 hzI hy₀ hx hLB₀ (isConstantCoeffSection_rescaleComp _ _ (hαBm l)) hkBH
      (fun m hm => by have := hsB m (hMr1 m hm); simpa only [IsUnitMultiple, rescaleComp_apply] using this)
      (fun b => by have := hsμ b; simpa only [IsUnitMultiple, rescaleComp_apply] using this)
    refine ⟨fun f hf d => by rw [← rescaleComp_apply]; exact hkx' f hf d,
      fun m hm => by have := hsx' m hm; simpa only [IsUnitMultiple, rescaleComp_apply] using this, fun hF => ?_⟩
    exact movesVisibly_mono hxz.1 (hvisB (hvisU hF))
  let vl : (X.C γ).CoordinateIndex ⊕ υ → B.K := Sum.elim (vv γ) fun _ => 1
  have hvl : ∀ l, vl l ≠ 0 ∧ v₀ / vl l ∈ x := by
    rintro (l | a)
    · exact ⟨(hUvv l).2.1, hv₀l l⟩
    · exact ⟨one_ne_zero, by show v₀ / 1 ∈ x; rw [div_one]; exact hv₀x⟩
  have hkeepl : ∀ l, Preserves (rescaleFamily (fun _ => vl l) (α l)) x ∧
      ∀ m ∈ monomials B.boundaryIdeal x, IsUnitMultiple x (rescaleFamily (fun _ => vl l) (α l)) m := by
    rintro (l | a)
    · exact ⟨(hDict l).1, (hDict l).2.1⟩
    · show Preserves (rescaleFamily (fun _ => (1 : B.K)) (θ a)) x ∧ ∀ m ∈ monomials B.boundaryIdeal x, IsUnitMultiple x (rescaleFamily (fun _ => (1 : B.K)) (θ a)) m
      rw [rescaleFamily_one]
      exact hTK Ac B jc υ (fun a => jU (u a)) N hsq.Bc W x a (θ a) hWst hx.1 (hθi a) (hθv a)
  obtain ⟨hkq, -⟩ := hkp x (monomials B.boundaryIdeal x) v₀ vl hv₀M hv₀M.2.1 hvl hkeepl
  have hvisq : MovesVisibly x M' (rescaleFamily (fun _ => v₀) q) :=
    movesVisibly_rescaleFamily_of_axis (Sum.inl l₀) (fun f a => hcoef (Sum.inl l₀) f a) ((hDict l₀).2.2 hFl₀)
  have hM' : ∀ m ∈ M', ∃ a ∈ monomials B.boundaryIdeal x, ∃ b ∈ monomials B.boundaryIdeal x, m = a / b := by
    rintro m (⟨m', ⟨a, ha, b, hb, rfl⟩, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨jU a, hMBz a ha, jU b, hMBz b hb, map_div₀ jU a b⟩
    · exact ⟨jc (μ b), hMBx.1 b, 1, one_mem_monomials hπx, (div_one _).symm⟩
  have hRho : B.HasBallRadius t₁ W ζ := hRB B t₁ W ζ x y ((X.C γ).CoordinateIndex ⊕ υ) q sco εB v₀ 1 ht₁st.1 hWst.1 hζt hx hy hgx hgy
    hxy hball hqy hs hsc hv₀M (one_mem_monomials hπx) (by rw [div_one]; exact hv₀x) (by rw [div_one]; exact hkq)
    ⟨M', hM', by rw [div_one]; exact hvisq⟩
  have htst : B.IsStable (pullbackIdeal jc Ac.space Ξ) := (hFL.cubeProperties Ac B jc υ _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  obtain ⟨yΞ, hyΞ, -⟩ := hCa.cn.ex htst.1 hζt
  have hgdΞ : IsLogRegularAtCenter Ac.F Ξ ζ' := hin.good r hrQ ζ' hζ'g
  have hgdB := (hFL.cubeGood Ac B jc υ _ N hsq.Bc Ξ hin.stΞ.1 ζ hζt ζ' hζζ'.1 hgdΞ).1
  have hgyΞ : IsLogRegular B.boundaryIdeal yΞ := isLogRegular_pullback_of_isLogRegularAtCenter hCa htst.1 hζt hgdB hyΞ
  obtain ⟨RΞ, hRΞ, -⟩ := hCa.cn.ex hin.stΞ.1 hζ't
  have hgRΞ : IsLogRegular Ac.boundaryIdeal RΞ := isLogRegular_pullback_of_isLogRegularAtCenter hCa hin.stΞ.1 hζ't hgdΞ hRΞ
  have hLBac : IsLogBlowupPoint Ac.boundaryIdeal RΞ (X.C γ).R := (X.ref ζ' hζ't RΞ (X.C γ).R hRΞ hCnR).2 hgRΞ
  have hLBB : IsLogBlowupPoint B.boundaryIdeal yΞ y := hLogBlowupLiftsToCube Ac B jc υ _ N hsq.Bc Ξ X.Ξ₁ ζ' ζ RΞ (X.C γ).R yΞ y hin.stΞ X.st hζ't hζt hζζ'.1
    hRΞ hCnR hgRΞ hLBac hyΞ hy
  exact hRF.ref B (pullbackIdeal jc Ac.space Ξ) t₁ W ζ yΞ y htst.1 ht₁st.1 hWst.1 hζt hyΞ hy hgyΞ hLBB hRho

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end GoodIdealOnSquare
