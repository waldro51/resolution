module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.NormalizationAdjoinConditions

@[expose] public section

section MvRationalFunctionField

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
noncomputable section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (σ : Type)

abbrev MvRationalFunctionField (K : Type u) [Field K] (σ : Type) : Type u := FractionRing (MvPolynomial σ K)

def constantsEmbedding : K →ₐ[k] MvRationalFunctionField K σ := IsScalarTower.toAlgHom k K (MvRationalFunctionField K σ)

def var (a : σ) : MvRationalFunctionField K σ := algebraMap (MvPolynomial σ K) (MvRationalFunctionField K σ) (MvPolynomial.X a)

theorem constantsEmbedding_apply (x : K) : (constantsEmbedding (k := k) (K := K) σ x : MvRationalFunctionField K σ) = algebraMap (MvPolynomial σ K) (MvRationalFunctionField K σ) (MvPolynomial.C x) := by
  simp [constantsEmbedding, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (MvRationalFunctionField K σ)]

theorem algebraicIndependent_var : AlgebraicIndependent (constantsEmbedding (k := k) (K := K) σ).fieldRange (var (K := K) σ) := by
  have H : AlgebraicIndependent K (var (K := K) σ) := (MvPolynomial.algebraicIndependent_X σ K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (MvRationalFunctionField K σ))
    (IsFractionRing.injective (MvPolynomial σ K) (MvRationalFunctionField K σ))
  let φ : K →+* (constantsEmbedding (k := k) (K := K) σ).fieldRange :=
    (constantsEmbedding (k := k) (K := K) σ).toRingHom.codRestrict (constantsEmbedding (k := k) (K := K) σ).fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => (constantsEmbedding (k := k) (K := K) σ).toRingHom.injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let ψ := RingEquiv.ofBijective φ hφ
  refine H.of_ringHom_of_comp_eq (g := RingHom.id _) ψ.symm ψ.symm.injective ?_
  ext y
  obtain ⟨x, rfl⟩ := ψ.surjective y
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
  rfl

theorem algebraMap_mem_adjoin_constantsEmbedding_union_var (p : MvPolynomial σ K) : algebraMap (MvPolynomial σ K) (MvRationalFunctionField K σ) p ∈
    IntermediateField.adjoin k (Set.range (constantsEmbedding (k := k) (K := K) σ) ∪ Set.range (var (K := K) σ)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← constantsEmbedding_apply (k := k)]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p a hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩))

theorem adjoin_constantsEmbedding_union_var_eq_top : IntermediateField.adjoin k (Set.range (constantsEmbedding (k := k) (K := K) σ) ∪ Set.range (var (K := K) σ)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) y
  exact div_mem (algebraMap_mem_adjoin_constantsEmbedding_union_var σ a) (algebraMap_mem_adjoin_constantsEmbedding_union_var σ b)

section
variable {σ} {L : Type u} [Field L] [Algebra k L] (j : K →ₐ[k] L) (w : σ → L)

theorem eval₂Hom_injective_of_algebraicIndependent (hw : AlgebraicIndependent j.fieldRange w) :
    Function.Injective (MvPolynomial.eval₂Hom (j : K →+* L) w) := by
  let φ : K →+* j.fieldRange := j.toRingHom.codRestrict j.fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Injective φ := fun x y hxy => j.toRingHom.injective (congrArg Subtype.val hxy)
  intro p q hpq
  have key : ∀ r : MvPolynomial σ K, MvPolynomial.eval₂Hom (j : K →+* L) w r =
      MvPolynomial.aeval w (MvPolynomial.map φ r) := by
    intro r
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  rw [key, key] at hpq
  exact MvPolynomial.map_injective φ hφ (hw hpq)

variable (hw : AlgebraicIndependent j.fieldRange w)

def liftRingHom : MvRationalFunctionField K σ →+* L :=
  IsFractionRing.lift (A := MvPolynomial σ K) (eval₂Hom_injective_of_algebraicIndependent j w hw)

theorem liftRingHom_algebraMap (p : MvPolynomial σ K) :
    liftRingHom j w hw (algebraMap (MvPolynomial σ K) (MvRationalFunctionField K σ) p) = MvPolynomial.eval₂Hom (j : K →+* L) w p :=
  IsFractionRing.lift_algebraMap _ _

def lift : MvRationalFunctionField K σ →ₐ[k] L :=
  { liftRingHom j w hw with
    commutes' := fun c => by
      have : algebraMap k (MvRationalFunctionField K σ) c = algebraMap (MvPolynomial σ K) (MvRationalFunctionField K σ) (MvPolynomial.C (algebraMap k K c)) := by
        rw [← constantsEmbedding_apply (k := k)]; simp [constantsEmbedding]
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe]
      rw [this, liftRingHom_algebraMap]
      simp }

theorem lift_constantsEmbedding (x : K) : lift j w hw (constantsEmbedding (k := k) (K := K) σ x) = j x := by
  show liftRingHom j w hw _ = _
  rw [constantsEmbedding_apply, liftRingHom_algebraMap]
  simp

theorem lift_var (a : σ) : lift j w hw (var σ a) = w a := by
  show liftRingHom j w hw _ = _
  rw [var, liftRingHom_algebraMap]
  simp

end
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end MvRationalFunctionField

section CenterComap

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

end CenterComap

section NormalizationAdjoinCenter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_dominated_hasCenter_of_mem_normalizedBlowup {W : BirationalSpace k K} {J : IdealSheaf k K} {S : Subalgebra k K} (hS : S ∈ normalizedBlowup W J) {w : SeminormPoint k K}
    (hw : w.HasCenterOn S) : ∃ R₀ ∈ W, Dominates S R₀ ∧ w.HasCenterOn R₀ := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd, hasCenter_of_dominates hw hd⟩

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun a ha =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff.1 h).2).1

theorem subset_of_mem_spec_normalization_adjoin (hB : SubalgebraSpecProperties k) {S : Set K} {R : Subalgebra k K}
    (h : R ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S))) : S ⊆ R := fun x hx =>
  le_of_mem_spec hB h (le_normalization _ (Algebra.subset_adjoin hx))

theorem pullback_eq_spanIn_pullback_of_le (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (J : IdealSheaf k K) {R₀ S S' : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hS' : IsLocalSubalgebra S') (hd : Dominates S R₀) (hd' : Dominates S' R₀) (hle : S ≤ S') :
    pullback W J S' = spanIn S' (pullback W J S) := by
  rw [hI.pull_at hW hR₀ hS' hd', hI.pull_at hW hR₀ hS hd, spanIn_spanIn_of_le hle]

theorem pullback_principalIdeal (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (f : K) {R₀ S : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) : pullback W (principalIdeal f) S = spanIn S {f} := by
  rw [hI.pull_at hW hR₀ hS hd]
  exact spanIn_spanIn_of_le hd.1 {f}

theorem mulIdeal_principalIdeal (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact spanIn_mul_spanIn_singleton R f g

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  simp

variable (C : OrderCalculus k)
include C

theorem isStable_principalIdeal_prod (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.oneIdeal := by
      funext R
      simp [principalIdeal, spanIn_singleton_one]
    rw [this]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem exists_isCenterOnModel_mem_spec_normalization_adjoin_div (hL : CommutativeAlgebraHypotheses k) (hCC : CentersOnCubesAndBlowups k) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinTrans k) (A : LocalizedFrame k) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {R₀ y₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space) (hwR₀ : w.HasCenterOn R₀)
    (bI : IdealSheaf k A.K) (g : A.K) (hb : A.IsStable bI)
    (hbg : ∀ S, IsLocalSubalgebra S → Dominates S R₀ → y₀ ≤ S → pullback A.space bI S = spanIn S {g})
    {β : Type} (aI : β → IdealSheaf k A.K) (f : β → A.K) (ha : ∀ b, A.IsStable (aI b))
    (haf : ∀ b S, IsLocalSubalgebra S → Dominates S R₀ → pullback A.space (aI b) S = spanIn S {f b})
    (hv : ∀ b, w.v (f b) ≤ w.v g) :
    ∀ (L : List β) (s : IdealSheaf k A.K) (y : Subalgebra k A.K) (S₀ : Set A.K), A.IsStable s → IsCenterOnBlowup A.F s w y → y₀ ≤ y →
      y ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S₀)) →
      ∃ (s' : IdealSheaf k A.K) (R' : Subalgebra k A.K), A.IsStable s' ∧ IsCenterOnBlowup A.F s' w R' ∧ y₀ ≤ R' ∧
        R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (S₀ ∪ {x | ∃ b ∈ L, x = f b / g}))) := by
  intro L
  induction L with
  | nil =>
    intro s y S₀ hs hcn hle hy
    refine ⟨s, y, hs, hcn, hle, ?_⟩
    simpa using hy
  | cons b L ih =>
    intro s y S₀ hs hcn hle hy
    have hs1 : A.IsStable (mulIdeal s (addIdeal (aI b) bI)) :=
      ((C.see.st A).2.2 _ _ hs ((C.see.st A).2.2 _ _ (ha b) hb).2.1).1
    obtain ⟨y1, hcn1, -⟩ := C.cn.ex hs1.1 hw
    have hyloc : IsLocalSubalgebra y := hL.valuation_point.cen_loc hcn.2
    obtain ⟨R₀', hR₀', hd', hc'⟩ := exists_dominated_hasCenter_of_mem_normalizedBlowup hcn.1 hcn.2
    have hR := hL.valuation_point.cen_uniq A.F.var hR₀' hR₀ hc' hwR₀
    subst hR
    have h2 := hCC.2 A s (aI b) bI w y y1 (f b) g hs.1 (ha b).1 hb.1 hw hcn hcn1
      (haf b y hyloc hd') (hbg y hyloc hd' hle) (hv b)
    have h3 := hLocalNormAdjoin S₀ {f b / g} y y1 hy h2
    have hle1 : y ≤ y1 := fun x hx => subset_of_mem_spec_normalization_adjoin hL.base h2 (Or.inl hx)
    obtain ⟨s', R', hs', hcn', hle', hR'⟩ := ih _ y1 _ hs1 hcn1 (hle.trans hle1) h3
    refine ⟨s', R', hs', hcn', hle', ?_⟩
    have e : S₀ ∪ {f b / g} ∪ {x | ∃ b ∈ L, x = f b / g} = S₀ ∪ {x | ∃ b' ∈ b :: L, x = f b' / g} := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨b', hb', rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, Or.inl rfl, h⟩
        · exact Or.inr ⟨b', Or.inr hb', rfl⟩
      · rintro (h | ⟨b', (rfl | hb'), rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨b', hb', rfl⟩
    rw [← e]
    exact hR'
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end NormalizationAdjoinCenter

section ExtensionFixingVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem exists_forall₂_of_forall₂_of_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {R1 : γ → δ → Prop}
    {R2 : β → δ → Prop} (H : ∀ m p m', P m p → Q m m' → ∃ p', R1 m' p' ∧ R2 p p') :
    ∀ {ms : List α} {ps : List β} {ms' : List γ}, List.Forall₂ P ms ps → List.Forall₂ Q ms ms' →
      ∃ ps' : List δ, List.Forall₂ R1 ms' ps' ∧ List.Forall₂ R2 ps ps' := by
  intro ms ps ms' h1 h2
  induction h1 generalizing ms' with
  | nil => cases h2; exact ⟨[], .nil, .nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hq h2' =>
      obtain ⟨p', h1', h2''⟩ := H _ _ _ hab hq
      obtain ⟨ps', hA, hB⟩ := ih h2'
      exact ⟨p' :: ps', .cons h1' hA, .cons h2'' hB⟩

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isExtensionFixing_of_inducesFixingVariables {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : LocalPresentation k K} {q' : LocalPresentation k K'} (h : InducesFixingVariables i v q q') :
    ∃ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i v q.τ τ' ∧ ∀ S : Set K', Preserves τ' S → Preserves q'.τ S := by
  obtain ⟨⟨hN, -, -, hco⟩, hv⟩ := h
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := q'
  simp only at hN hco hv
  subst hN
  refine ⟨τ', ⟨fun f d => ?_, hv⟩, fun S hS => hS⟩
  obtain ⟨_, hd⟩ := hco ⟨f, Algebra.mem_top⟩ d
  simpa [finCongr_refl, Finsupp.equivMapDomain_refl] using hd
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_wordAt_forall₂_inducesFixingVariables (hF : ChainProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {R R₁ : Subalgebra k A.K} {R' R₀ : Subalgebra k B.K}
    {l : List (LocalPresentation k A.K)} (hw : A.c.IsPresentationWordAt R (A.c.tor :: l)) (hR₁ : R₁ ∈ A.space) (hRl : IsLocalSubalgebra R)
    (hRd : Dominates R R₁) (hR₀ : R₀ ∈ B.space) (hcl : IsLocalSubalgebra (R₀.comap i)) (hcd : Dominates (R₀.comap i) R₁)
    (hR'l : IsLocalSubalgebra R') (hR'd : Dominates R' R₀) :
    ∃ l', B.c.IsPresentationWordAt R' (B.c.tor :: l') ∧ List.Forall₂ (InducesFixingVariables i v) l l' := by
  obtain ⟨l0, hl0, hF2⟩ := hw
  obtain rfl : l = l0 := (List.cons.inj hl0).2
  have H : ∀ (m : PresentationFamily A.F.X) (p : LocalPresentation k A.K) (m' : PresentationFamily B.F.X), p ∈ m.presentationsAt R →
      (∀ R'' ∈ B.F.X, (∀ p' ∈ m'.presentationsAt R'', ∃ p ∈ m.presentationsAt (R''.comap i), InducesFixingVariables i v p p') ∧
        (∀ p ∈ m.presentationsAt (R''.comap i), ∃ p' ∈ m'.presentationsAt R'', InducesFixingVariables i v p p')) →
      ∃ p', p' ∈ m'.presentationsAt R' ∧ InducesFixingVariables i v p p' := by
    intro m p m' hp hm
    have e1 : m.presentationsAt R = m.presentationsAt R₁ := hF.at_dom m A.F.var hR₁ hRl hRd
    have e2 : m.presentationsAt (R₀.comap i) = m.presentationsAt R₁ := hF.at_dom m A.F.var hR₁ hcl hcd
    have e3 : m'.presentationsAt R' = m'.presentationsAt R₀ := hF.at_dom m' B.F.var hR₀ hR'l hR'd
    rw [e1, ← e2] at hp
    obtain ⟨p', hp', hind⟩ := (hm R₀ hR₀).2 p hp
    exact ⟨p', e3 ▸ hp', hind⟩
  obtain ⟨l', h1, h2⟩ := exists_forall₂_of_forall₂_of_forall₂ H hF2 hc.lifts
  exact ⟨l', ⟨l', rfl, h1⟩, h2⟩

theorem apply_of_isExtensionFixing {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι σ : Type}
    {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ K'}
    (h : IsExtensionFixing i v τ τ') (f : K) : τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d; rw [h.1, MvPowerSeries.coeff_map]; rfl

theorem prod_zpow_single_one {K' : Type u} [Field K'] {s : ℕ} (v : Fin s → K') (b : Fin s) :
    ∏ a, v a ^ ((Pi.single b (1 : ℤ) : Fin s → ℤ) a) = v b := by
  rw [Finset.prod_eq_single b]
  · rw [Pi.single_eq_same, zpow_one]
  · intro a _ hab; rw [Pi.single_eq_of_ne hab, zpow_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem preserves_torusExpansion_spanIn (hT : TorusPreservesSpanOfWeightBasis k) (hVA : IndependentVarsAppend k) (hG : GaussExtensionProperties k) (hS : PowerSeriesHomExtensionLaws k)
    {A₁ AU : LocalizedFrame k} {i : A₁.K →ₐ[k] AU.K} {s : ℕ} {v' : Fin s → AU.K} {N' : Fin s → ℕ}
    (hc : IsCube A₁ AU i v' N') {j : ℕ} (K₀ : IntermediateField k A₁.K) (χ : Fin j → A₁.K)
    (hvars : IsPureTranscendentalBy K₀.val χ) (hK₀ : (K₀ : Set A₁.K) = A₁.F.G.pc 0) (hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (χ a))
    (P : List (LocalPresentation k A₁.K)) (htors : ∀ a, ∃ q ∈ P, IsTorusFamily K₀ χ a q)
    (R' : Subalgebra k AU.K) (T : Set AU.K)
    (hkP : ∀ q ∈ P, ∀ τ' : PowerSeriesHom k AU.K (Fin q.N), IsExtensionFixing i v' q.τ τ' → Preserves τ' (spanIn R' T))
    (hkV : ∀ b (τ' : PowerSeriesHom k AU.K Unit), IsTorusOfVariable i v' b τ' → Preserves τ' (spanIn R' T)) :
    Preserves AU.c.tor.τ (spanIn R' T) := by
  have hv : IsPureTranscendentalBy i v' := ⟨hc.indep, hc.gen⟩
  choose q hqP hqt using htors
  choose lq hq1 hq2 using hqt
  choose τq hτq using fun a => (hG.extM hv).1 (q a).τ (q a).id0
  have hψ : ∀ f, (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) ((C : AU.K →+* MvPowerSeries Unit AU.K).comp i.toRingHom)) f =
      (C (i f) : MvPowerSeries Unit AU.K) := fun f => by
    rfl
  have hex : ∀ b, ∃ τ : PowerSeriesHom k AU.K Unit, IsConstantCoeffSection τ ∧
      (∀ f, τ (i f) = (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) ((C : AU.K →+* MvPowerSeries Unit AU.K).comp i.toRingHom)) f) ∧
      ∀ a, τ (v' a) = if a = b then C (v' a) * (1 + X ()) else C (v' a) := fun b =>
    hS.ext i v' _ _ hc.indep hc.gen (fun f => by rw [hψ, MvPowerSeries.constantCoeff_C])
      (fun a => by split_ifs <;> simp)
  choose tv htv using hex
  have htv1 : ∀ b f, tv b (i f) = C (i f) := fun b f => by
    rw [(htv b).2.1, hψ]
  let tt : Fin (j + s) → Σ T : {T : Type // Finite T}, PowerSeriesHom k AU.K T.1 × T.1 :=
    Fin.addCases (fun a => ⟨⟨Fin (q a).N, inferInstance⟩, τq a, lq a⟩) (fun b => ⟨⟨Unit, inferInstance⟩, tv b, ()⟩)
  have ttl : ∀ a, tt (Fin.castAdd s a) = ⟨⟨Fin (q a).N, inferInstance⟩, τq a, lq a⟩ := fun a =>
    Fin.addCases_left _
  have ttr : ∀ b, tt (Fin.natAdd j b) = ⟨⟨Unit, inferInstance⟩, tv b, ()⟩ := fun b => Fin.addCases_right _
  haveI : ∀ a, Finite (tt a).1.1 := fun a => (tt a).1.2
  set χ' : Fin (j + s) → AU.K := Fin.append (fun a => i (χ a)) v' with hχ'
  obtain ⟨σw, hσw⟩ := hc.wt
  refine hT AU.F.G AU.c.tor (K₀.map i) χ' (fun a => (tt a).2.1) (fun a => (tt a).2.2) AU.c.isTor
    (hVA K₀ χ i v' hvars hv) ?_ ?_ ?_ R' T ?_
  · rintro _ ⟨g, hg, rfl⟩
    have hg0 : g ∈ A₁.F.G.pc 0 := by rw [← SetLike.mem_coe, ← hK₀]; exact hg
    have := hσw 0 0 g hg0
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    convert this using 2 <;> first | rfl | (funext b; cases σw b <;> rfl)
  · intro a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · obtain ⟨l, hl⟩ := hχ a
      refine ⟨fun b => Sum.elim l 0 (σw b), ?_⟩
      have := hσw l 0 (χ a) hl
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
      rw [hχ', Fin.append_left]; exact this
    · refine ⟨fun c => Sum.elim 0 (Pi.single b 1) (σw c), ?_⟩
      have := hσw 0 (Pi.single b 1) 1 A₁.F.G.one
      rw [map_one, one_mul, prod_zpow_single_one] at this
      rw [hχ', Fin.append_right]; exact this
  · intro a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · rw [ttl]
      refine ⟨?_, fun a' => ?_⟩
      · rintro _ ⟨g, hg, rfl⟩
        show τq a (i g) = C (i g)
        rw [apply_of_isExtensionFixing (hτq a).2, hq1 a g hg, MvPowerSeries.map_C]; rfl
      · refine Fin.addCases (fun b0 => ?_) (fun b0 => ?_) a'
        · show τq a (χ' (Fin.castAdd s b0)) = _
          rw [hχ', Fin.append_left, apply_of_isExtensionFixing (hτq a).2, hq2 a b0]
          by_cases hb : b0 = a
          · subst hb; simp
          · have : Fin.castAdd s b0 ≠ Fin.castAdd s a := fun h => hb (Fin.castAdd_inj.1 h)
            simp [hb, this]
        · show τq a (χ' (Fin.natAdd j b0)) = _
          rw [hχ', Fin.append_right, (hτq a).2.2 b0]
          have : Fin.natAdd j b0 ≠ Fin.castAdd s a := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [this]
    · rw [ttr]
      refine ⟨?_, fun a' => ?_⟩
      · rintro _ ⟨g, -, rfl⟩
        exact htv1 b g
      · refine Fin.addCases (fun b0 => ?_) (fun b0 => ?_) a'
        · show tv b (χ' (Fin.castAdd s b0)) = _
          rw [hχ', Fin.append_left, htv1]
          have : Fin.castAdd s b0 ≠ Fin.natAdd j b := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [this]
        · show tv b (χ' (Fin.natAdd j b0)) = _
          rw [hχ', Fin.append_right, (htv b).2.2 b0]
          by_cases hb : b0 = b
          · subst hb; simp
          · have : Fin.natAdd j b0 ≠ Fin.natAdd j b := fun h => hb ((Fin.natAdd_inj j).1 h)
            simp [hb, this]
  · intro a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · rw [ttl]; exact hkP (q a) (hqP a) (τq a) (hτq a).2
    · rw [ttr]; exact hkV b (tv b) ⟨htv1 b, (htv b).2.2⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end ExtensionFixingVariables
