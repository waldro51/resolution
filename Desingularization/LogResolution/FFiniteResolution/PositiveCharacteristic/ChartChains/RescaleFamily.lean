import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ScaledSubstitution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions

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
