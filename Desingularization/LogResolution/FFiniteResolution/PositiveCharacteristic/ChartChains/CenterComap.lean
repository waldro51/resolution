module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.MvRationalFunctionField

@[expose] public section

section RadicalInSingleton

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {f g : K} :
    f ∈ radicalIn R {g} ↔ f ∈ R ∧ ∃ (n : ℕ) (r : K), r ∈ R ∧ f ^ n = r * g := by
  unfold radicalIn
  simp only [Set.mem_ofPred_eq, mem_spanIn_singleton_iff]

theorem mem_radicalIn_singleton_trans {R : Subalgebra k K} {p q m : K} (h1 : p ∈ radicalIn R {q}) (h2 : q ∈ radicalIn R {m}) :
    p ∈ radicalIn R {m} := by
  obtain ⟨hp, a, r, hr, ha⟩ := mem_radicalIn_singleton_iff.1 h1
  obtain ⟨_, b, r', hr', hb⟩ := mem_radicalIn_singleton_iff.1 h2
  refine mem_radicalIn_singleton_iff.2 ⟨hp, a * b, r ^ b * r', R.mul_mem (R.pow_mem hr b) hr', ?_⟩
  rw [pow_mul, ha, mul_pow, hb, mul_assoc]

theorem mem_radicalIn_singleton_self {R : Subalgebra k K} {p : K} (hp : p ∈ R) : p ∈ radicalIn R {p} :=
  mem_radicalIn_singleton_iff.2 ⟨hp, 1, 1, R.one_mem, by simp⟩

theorem spanIn_singleton_subset_radicalIn_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    spanIn R {p} ⊆ radicalIn R {m} ↔ p ∈ radicalIn R {m} := by
  constructor
  · intro h
    exact h (mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    obtain ⟨_, n, r', hr', hn⟩ := mem_radicalIn_singleton_iff.1 h
    exact mem_radicalIn_singleton_iff.2 ⟨R.mul_mem hr hp, n, r ^ n * r', R.mul_mem (R.pow_mem hr n) hr',
      by rw [mul_pow, hn, mul_assoc]⟩

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn spanIn
  rw [Submodule.span_eq]

theorem mem_monomials_principalIdeal_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    m ∈ monomials (principalIdeal p) R ↔ m ∈ R ∧ m ≠ 0 ∧ p ∈ radicalIn R {m} := by
  unfold monomials principalIdeal
  simp only [Set.mem_ofPred_eq]
  rw [spanIn_singleton_subset_radicalIn_iff hp]

theorem mem_monomials_principalIdeal_congr {R : Subalgebra k K} {p q m : K} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ∈ radicalIn R {q})
    (hqp : q ∈ radicalIn R {p}) : m ∈ monomials (principalIdeal p) R ↔ m ∈ monomials (principalIdeal q) R := by
  rw [mem_monomials_principalIdeal_iff hp, mem_monomials_principalIdeal_iff hq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mem_radicalIn_singleton_trans hqp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mem_radicalIn_singleton_trans hpq h3⟩

theorem radicalIn_spanIn_singleton_eq_of_mem_radicalIn {R : Subalgebra k K} {p q : K} (hpq : p ∈ radicalIn R {q}) (hqp : q ∈ radicalIn R {p}) :
    radicalIn R (spanIn R {p}) = radicalIn R {q} := by
  rw [radicalIn_spanIn]
  ext f
  exact ⟨fun h => mem_radicalIn_singleton_trans h hpq, fun h => mem_radicalIn_singleton_trans h hqp⟩

theorem mem_monomials_iff_of_eq_spanIn_singleton {π : IdealSheaf k K} {R : Subalgebra k K} {g m : K} (hπ : π R = spanIn R {g}) :
    m ∈ monomials π R ↔ m ∈ monomials (principalIdeal g) R := by
  simp only [monomials, Set.mem_ofPred_eq, principalIdeal, hπ]
end

section
variable {k : Type u} [Field k]

theorem isExtensionFixing_of_comp (hS : PowerSeriesHomExtensionLaws k) {Kc K₁ K' : Type u} [Field Kc] [Algebra k Kc] [Field K₁] [Algebra k K₁]
    [Field K'] [Algebra k K'] {σ ι₁ ιU ιv : Type} (κ : Kc →ₐ[k] K₁) (w : ι₁ → K₁) (i : K₁ →ₐ[k] K')
    (wU : ιU → K') (v' : ιv → K') (hgen : IntermediateField.adjoin k (Set.range κ ∪ Set.range w) = ⊤)
    (hw : ∀ a, ∃ b, i (w a) = wU b) (hv : ∀ a, ∃ b, v' a = wU b)
    (αc : PowerSeriesHom k Kc σ) (α₁ : PowerSeriesHom k K₁ σ) (αU : PowerSeriesHom k K' σ)
    (h₁ : IsExtensionFixing κ w αc α₁) (hU : IsExtensionFixing (i.comp κ) wU αc αU) : IsExtensionFixing i v' α₁ αU := by
  refine ⟨?_, fun a => by obtain ⟨b, hb⟩ := hv a; rw [hb]; exact hU.2 b⟩
  haveI : IsDomain (MvPowerSeries σ K') := NoZeroDivisors.to_isDomain _
  have key : αU.comp (i.restrictScalars (⊥ : Subfield k)) = (MvPowerSeries.mapAlgHom (σ := σ) (i.restrictScalars (⊥ : Subfield k))).comp α₁ := by
    refine hS.algHom_ext_of_range_algebraMap_subset _ _ _ hgen ?_
    rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.mapAlgHom_apply,
        MvPowerSeries.coeff_map]
      rw [h₁.1 g d]
      exact hU.1 g d
    · obtain ⟨b, hb⟩ := hw a
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.mapAlgHom_apply, AlgHom.coe_restrictScalars',
        h₁.2 a, MvPowerSeries.map_C, hb, hU.2 b]
      rw [← hb]; rfl
  intro f d
  have := congrArg (fun φ : K₁ →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' => coeff d (φ f)) key
  simpa [MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map] using this

theorem isConstantCoeffSection_of_isExtensionFixing (hS : PowerSeriesHomExtensionLaws k) {Kc K' : Type u} [Field Kc] [Algebra k Kc] [Field K'] [Algebra k K']
    {σ ι : Type} (κ : Kc →ₐ[k] K') (w : ι → K') (hgen : IntermediateField.adjoin k (Set.range κ ∪ Set.range w) = ⊤)
    (αc : PowerSeriesHom k Kc σ) (αU : PowerSeriesHom k K' σ) (hαc : IsConstantCoeffSection αc) (h : IsExtensionFixing κ w αc αU) : IsConstantCoeffSection αU := by
  have key : (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) (constantCoeff : MvPowerSeries σ K' →+* K')).comp αU =
      AlgHom.id (⊥ : Subfield k) K' := by
    refine hS.algHom_ext_of_range_algebraMap_subset _ _ _ hgen ?_
    rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · show constantCoeff (αU (κ g)) = κ g
      rw [← coeff_zero_eq_constantCoeff_apply, h.1 g 0, coeff_zero_eq_constantCoeff_apply, hαc g]
    · show constantCoeff (αU (w a)) = w a
      rw [h.2 a]; simp
  intro f
  exact congrArg (fun φ : K' →ₐ[(⊥ : Subfield k)] K' => φ f) key
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end RadicalInSingleton

section MonomialLogCoordinates

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem prod_zpow_eq_div {r : ℕ} (x : Fin r → K) (hx : ∀ i, x i ≠ 0) (e : Fin r → ℤ) :
    ∏ i, x i ^ e i = (∏ i, x i ^ (e i).toNat) / ∏ i, x i ^ (-e i).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i)]
  congr 1
  omega

theorem prod_zpow_natCast {r : ℕ} (x : Fin r → K) (n : Fin r → ℕ) :
    ∏ i, x i ^ ((n i : ℕ) : ℤ) = ∏ i, x i ^ n i := by
  simp [zpow_natCast]

variable (hR : RegularChartLogCoord k) {η : SeminormPoint k K} (C : LogRegularLocalRing η)
include hR

theorem prod_logCoord_mem : ∏ i, C.x i ∈ C.R := C.R.prod_mem fun i _ => ((hR.mon C).1 i).1

theorem isMonomial_prod_logCoord_pow (n : Fin C.r → ℕ) : C.IsMonomial (∏ i, C.x i ^ n i) :=
  ⟨fun i => (n i : ℤ), by
    rw [prod_zpow_natCast, div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (C.x_ne i))]
    exact isUnitIn_one⟩

theorem isMonomial_iff_mem_monomials {π : IdealSheaf k K} {g : K} (hπ : π C.R = spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g}) :
    ∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials π C.R := by
  intro m hm
  rw [mem_monomials_iff_of_eq_spanIn_singleton hπ, (hR.mon C).2.1 m hm, mem_monomials_principalIdeal_congr (prod_logCoord_mem hR C) hg hg2 hg1]

theorem exists_div_eq_of_isMonomial {m : K} (hm : C.IsMonomial m) : ∃ a b, C.IsMonomial a ∧ C.IsMonomial b ∧ a ∈ C.R ∧ b ∈ C.R ∧ m = a / b := by
  obtain ⟨e, hu⟩ := hm
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hne : ∏ i, C.x i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  set U := m / ∏ i, C.x i ^ e i
  refine ⟨U * ∏ i, C.x i ^ (e i).toNat, ∏ i, C.x i ^ (-e i).toNat, ?_, isMonomial_prod_logCoord_pow hR C _, ?_, ?_, ?_⟩
  · refine ⟨fun i => ((e i).toNat : ℤ), ?_⟩
    rw [prod_zpow_natCast, mul_div_assoc,
      div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)), mul_one]
    exact hu
  · exact C.R.mul_mem hu.1 (C.R.prod_mem fun i _ => C.R.pow_mem ((hR.mon C).1 i).1 _)
  · exact C.R.prod_mem fun i _ => C.R.pow_mem ((hR.mon C).1 i).1 _
  · rw [mul_div_assoc, ← prod_zpow_eq_div _ hx, div_mul_cancel₀ _ hne]

theorem preserves_of_preservesRingAndMonomials_of_eq_spanIn {π : IdealSheaf k K} {g : K} (hπ : π C.R = spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g}) {σ : Type} (τ : PowerSeriesHom k K σ)
    (hmv : IsConstantCoeffSection τ) (hK : C.PreservesRingAndMonomials τ) :
    Preserves τ C.R ∧ (∀ m ∈ monomials π C.R, IsUnitMultiple C.R τ m) ∧
      (MovesVisibly C.R {m | C.IsMonomial m} τ → MovesVisibly C.R {m | ∃ a ∈ monomials π C.R, ∃ b ∈ monomials π C.R, m = a / b} τ) := by
  have hiff := isMonomial_iff_mem_monomials hR C hπ hg hg1 hg2
  refine ⟨hK.1, fun m hm => (hR.mon C).2.2.2.2 τ hmv hK m ((hiff m hm.1).2 hm), ?_⟩
  rintro ⟨d, hd, h | ⟨m, hm, hu⟩⟩
  · exact ⟨d, hd, Or.inl h⟩
  · obtain ⟨a, b, ha, hb, haR, hbR, rfl⟩ := exists_div_eq_of_isMonomial hR C hm
    exact ⟨d, hd, Or.inr ⟨a / b, ⟨a, (hiff a haR).1 ha, b, (hiff b hbR).1 hb, rfl⟩, hu⟩⟩

theorem isLogRegular_of_eq_spanIn_singleton {π : IdealSheaf k K} {g : K} (hπ : π C.R = spanIn C.R {g})
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g}) : IsLogRegular π C.R := by
  obtain ⟨L, -⟩ := hR.toLog C (π C.R) (by rw [hπ]; exact radicalIn_spanIn_singleton_eq_of_mem_radicalIn hg1 hg2)
  exact ⟨L⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end MonomialLogCoordinates

section CenterComap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (h : Dominates S R) {f : K} (hf : f ∈ R) (hu : IsUnitIn S f) : IsUnitIn R f := by
  by_contra hn
  exact (h.2 ⟨hf, hn⟩).2 hu

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R S : Subalgebra k K} (hS : w.HasCenterOn S) (h : Dominates S R) : w.HasCenterOn R := by
  refine ⟨h.1.trans hS.1, fun f hf => ⟨(hS.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (h.1 hf)).2]
  constructor
  · intro hn hu
    exact hn (hu.1 |> fun _ => ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩)
  · intro hn hu
    exact hn (isUnitIn_of_dominates h hf hu)

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {S : Subalgebra k K'} {f : K} :
    IsUnitIn (S.comap i) f ↔ IsUnitIn S (i f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero i).2 h2, by simpa [map_inv₀] using h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show i f⁻¹ ∈ S
    rw [map_inv₀]
    exact h3

theorem hasCenter_comap (i : K →ₐ[k] K') {w' : SeminormPoint k K'} {w : SeminormPoint k K} (hr : IsRestriction i w' w) {S : Subalgebra k K'}
    (hS : w'.HasCenterOn S) : w.HasCenterOn (S.comap i) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hS.1 hf
  · rw [hr.2 f, isUnitIn_comap_iff]
    exact hS.2 (i f) hf

theorem dominates_of_hasCenter_of_le {w : SeminormPoint k K} {R S : Subalgebra k K} (hR : w.HasCenterOn R) (hS : w.HasCenterOn S) (hle : R ≤ S) :
    Dominates S R := by
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => ?_⟩⟩
  have h1 := ((hR.2 f hf.1).2).2 hf.2
  exact ((hS.2 f (hle hf.1)).2.1 h1) hu

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn S (spanIn R T) = spanIn S T := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {S : Subalgebra k K'} (h : ∀ x ∈ R, i x ∈ S)
    (T : Set K) : spanIn S (i '' spanIn R T) = spanIn S (i '' T) := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun x _ => i x ∈ Submodule.span S (i '' T))
      (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : i (a • y) = (⟨i a, h a a.2⟩ : S) • i y := by
      show i ((a : K) * y) = i a * i y
      rw [map_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

theorem spanIn_mul_spanIn_singleton (S : Subalgebra k K) (x y : K) :
    spanIn S {f | ∃ a ∈ spanIn S {x}, ∃ b ∈ spanIn S {y}, f = a * b} = spanIn S {x * y} := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    obtain ⟨r', hr', rfl⟩ := mem_spanIn_singleton_iff.1 hb
    have : r * x * (r' * y) = r * r' * (x * y) := by ring
    rw [this]
    exact mem_spanIn_singleton_iff.2 ⟨r * r', S.mul_mem hr hr', rfl⟩
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_spanIn_singleton_iff.2 ⟨1, S.one_mem, by simp⟩, y,
      mem_spanIn_singleton_iff.2 ⟨1, S.one_mem, by simp⟩, rfl⟩

theorem span_spanIn_singleton_pow (S : Subalgebra k K) (x : K) (n : ℕ) :
    ((Submodule.span S (spanIn S {x}) ^ n : Submodule S K) : Set K) = spanIn S {x ^ n} := by
  unfold spanIn
  rw [Submodule.span_span]
  congr 1
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem toFun_pow (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end CenterComap
