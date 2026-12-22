module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.CommutativeAlgebra.MonomialProjection
public import Desingularization.CommutativeAlgebra.ZeroVars
public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite

@[expose] public section

section TaylorChartData

open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

theorem rescale_X_eq_C_mul_X {K : Type*} [CommRing K] {σ : Type} (a : σ → K) (i : σ) : rescale a (X i) = C (a i) * X i := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp [Finsupp.prod_single_index]
  · simp

theorem laurentMonomial_zero {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1
end

structure TaylorChartData (k K : Type u) [Field k] [Field K] [Algebra k K] where
  R : Subalgebra k K
  πR : Set K
  L : LogCoordinatesFFinite R πR
  τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K
  h0 : ∀ f, constantCoeff (τ f) = f
  hT : IsLogTaylorShape L 1 τ
  hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)
  hy : ∀ j, L.y j ≠ 0
  isU_iff : ∀ x : R, Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

abbrev TaylorVar := Fin Q.L.r ⊕ Fin Q.L.c ⊕ Fin Q.L.d

noncomputable def taylorFun (f : Q.R) : MvPowerSeries Q.TaylorVar Q.R := fun N => ⟨coeff N (Q.τ f), Q.hK f f.2 N⟩

theorem map_taylorFun (f : Q.R) : MvPowerSeries.map Q.R.val.toRingHom (Q.taylorFun f) = Q.τ f := by
  ext N; rw [coeff_map]; rfl

theorem map_val_injective : Function.Injective (MvPowerSeries.map (σ := Q.TaylorVar) Q.R.val.toRingHom) := by
  intro F G h; ext N
  have := congrArg (coeff N) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def taylorRingHom : Q.R →+* MvPowerSeries Q.TaylorVar Q.R where
  toFun := Q.taylorFun
  map_one' := Q.map_val_injective (by rw [map_taylorFun, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := Q.map_val_injective (by rw [map_taylorFun, map_mul, map_taylorFun, map_taylorFun, MulMemClass.coe_mul, map_mul])
  map_zero' := Q.map_val_injective (by rw [map_taylorFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := Q.map_val_injective (by rw [map_taylorFun, map_add, map_taylorFun, map_taylorFun, AddMemClass.coe_add, map_add])

theorem taylorRingHom_algebraMap (c : Desingularization.LogResolution.primeSubfield k) : Q.taylorRingHom (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) = C (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) := by
  apply Q.map_val_injective
  rw [show Q.taylorRingHom (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) = Q.taylorFun (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) from rfl, map_taylorFun, map_C]
  rw [show ((algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c : Q.R) : K) = algebraMap (Desingularization.LogResolution.primeSubfield k) K c from rfl, AlgHom.commutes,
    MvPowerSeries.algebraMap_apply]
  rfl

noncomputable def hasseDeriv (N : Q.TaylorVar →₀ ℕ) : Q.R →ₗ[Desingularization.LogResolution.primeSubfield k] Q.R where
  toFun f := coeff N (Q.taylorRingHom f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by
    rw [Algebra.smul_def, map_mul, taylorRingHom_algebraMap, coeff_C_mul, RingHom.id_apply, Algebra.smul_def]

theorem coe_hasseDeriv (N : Q.TaylorVar →₀ ℕ) (f : Q.R) : ((Q.hasseDeriv N f : Q.R) : K) = coeff N (Q.τ f) := rfl

theorem hasseDeriv_zero (f : Q.R) : Q.hasseDeriv 0 f = f := by
  apply Subtype.ext
  rw [coe_hasseDeriv, coeff_zero_eq_constantCoeff_apply, Q.h0]

theorem hasseDeriv_mul (N : Q.TaylorVar →₀ ℕ) (f g : Q.R) :
    Q.hasseDeriv N (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, Q.hasseDeriv x.1 f * Q.hasseDeriv x.2 g := by
  show coeff N (Q.taylorRingHom (f * g)) = _
  rw [map_mul, coeff_mul]
  rfl

theorem parameters_mem (j : Fin Q.L.c) : Q.L.y j ∈ Q.R := by
  have : Q.L.y j ∈ Desingularization.LogRegularModels.nonUnits Q.R := by rw [Q.L.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.1

noncomputable def coordUnit : Q.TaylorVar → Kˣ := Sum.elim Q.L.e (Sum.elim (fun j => Units.mk0 (Q.L.y j) (Q.hy j)) (fun _ => 1))

noncomputable def laurentMonomial (p : Q.TaylorVar → ℤ) : K := ((∏ i, Q.coordUnit i ^ p i : Kˣ) : K)

theorem laurentMonomial_add (p q : Q.TaylorVar → ℤ) : Q.laurentMonomial (p + q) = Q.laurentMonomial p * Q.laurentMonomial q := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero : Q.laurentMonomial 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (p : Q.TaylorVar → ℤ) : Q.laurentMonomial p ≠ 0 := Units.ne_zero _

def isYVar : Q.TaylorVar → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))
def isWVar : Q.TaylorVar → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

def IsValidExponent (p : Q.TaylorVar → ℤ) : Prop :=
  (fun i => p (Sum.inl i)) ∈ Q.L.Q ∧ (∀ j, 0 ≤ p (Sum.inr (Sum.inl j))) ∧ ∀ j, p (Sum.inr (Sum.inr j)) = 0

theorem laurentMonomial_eq_mul_prod_parameters (p : Q.TaylorVar → ℤ) : Q.laurentMonomial p =
    Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e (fun i => p (Sum.inl i)) * ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p (Sum.inr (Sum.inl j)) : Kˣ) : K) := by
  rw [laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type, Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial]
  simp only [coordUnit, Sum.elim_inl, Sum.elim_inr, one_zpow, Finset.prod_const_one, mul_one, Units.val_mul,
    Units.coe_prod]

theorem laurentMonomial_mem {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : Q.laurentMonomial p ∈ Q.R := by
  rw [laurentMonomial_eq_mul_prod_parameters]
  refine Q.R.mul_mem (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder.laurentMonomial_mem Q.L hp.1) (prod_mem fun j _ => ?_)
  rw [← Int.toNat_of_nonneg (hp.2.1 j), zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem (Q.parameters_mem j) _

theorem isValidExponent_add {p q : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (hq : Q.IsValidExponent q) : Q.IsValidExponent (p + q) :=
  ⟨Q.L.Q.add_mem hp.1 hq.1, fun j => by have := hp.2.1 j; have := hq.2.1 j; simp only [Pi.add_apply]; omega,
    fun j => by simp [hp.2.2 j, hq.2.2 j]⟩

theorem isValidExponent_zero : Q.IsValidExponent 0 := ⟨Q.L.Q.zero_mem, fun _ => le_rfl, fun _ => rfl⟩

open Classical in
noncomputable def monomial (p : Q.TaylorVar → ℤ) : Q.R := if h : Q.IsValidExponent p then ⟨Q.laurentMonomial p, Q.laurentMonomial_mem h⟩ else 0

theorem coe_monomial {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : ((Q.monomial p : Q.R) : K) = Q.laurentMonomial p := by
  simp [monomial, hp]

theorem monomial_add {p q : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (hq : Q.IsValidExponent q) : Q.monomial (p + q) = Q.monomial p * Q.monomial q := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_monomial _ (Q.isValidExponent_add hp hq), coe_monomial _ hp, coe_monomial _ hq, laurentMonomial_add]

theorem monomial_zero : Q.monomial 0 = 1 := by
  apply Subtype.ext; rw [coe_monomial _ Q.isValidExponent_zero, laurentMonomial_zero]; rfl

theorem monomial_ne_zero {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : Q.monomial p ≠ 0 := by
  intro h; apply Q.laurentMonomial_ne_zero p; rw [← coe_monomial _ hp, h]; rfl

noncomputable def rescaleWeight : Q.TaylorVar → K := Sum.elim (fun _ => 1) (Sum.elim (fun j => (Q.L.y j)⁻¹) (fun _ => 1))

noncomputable def rescaledBaseChange : MvPowerSeries Q.TaylorVar (Desingularization.LogResolution.primeSubfield k) →+* MvPowerSeries Q.TaylorVar K :=
  (rescale Q.rescaleWeight).comp (MvPowerSeries.map (algebraMap (Desingularization.LogResolution.primeSubfield k) K))

theorem map_taylor_coordUnit_of_not_isWVar (i : Q.TaylorVar) (hi : Q.isWVar i = false) :
    Units.map Q.τ.toRingHom.toMonoidHom (Q.coordUnit i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorVar K).toMonoidHom (Q.coordUnit i) * Units.map Q.rescaledBaseChange.toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.oneAddXUnit i) := by
  apply Units.ext
  simp only [Units.coe_map, Units.val_mul, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coe_oneAddXUnit, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [rescaledBaseChange, RingHom.comp_apply, map_add, map_one, map_X, map_add, map_one, rescale_X_eq_C_mul_X]
  rcases i with a | j | j
  · simp only [coordUnit, rescaleWeight, Sum.elim_inl]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.1 a]
  · simp only [coordUnit, rescaleWeight, Sum.elim_inr, Sum.elim_inl, Units.val_mk0]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.1 j, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Q.hy j)]
  · simp [isWVar] at hi

theorem taylor_laurentMonomial {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) :
    Q.τ (Q.laurentMonomial p) = C (Q.laurentMonomial p) * Q.rescaledBaseChange ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p : (MvPowerSeries Q.TaylorVar (Desingularization.LogResolution.primeSubfield k))ˣ) : MvPowerSeries Q.TaylorVar (Desingularization.LogResolution.primeSubfield k)) := by
  have hu : Units.map Q.τ.toRingHom.toMonoidHom (∏ i, Q.coordUnit i ^ p i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorVar K).toMonoidHom (∏ i, Q.coordUnit i ^ p i) *
        Units.map Q.rescaledBaseChange.toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p) := by
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, map_zpow, ← mul_zpow]
    by_cases hi : Q.isWVar i = false
    · rw [Q.map_taylor_coordUnit_of_not_isWVar i hi]
    · rcases i with a | j | j
      · simp [isWVar] at hi
      · simp [isWVar] at hi
      · rw [hp.2.2 j, zpow_zero, zpow_zero]
  have := congrArg Units.val hu
  rw [Units.val_mul, Units.coe_map, Units.coe_map, Units.coe_map] at this
  exact this

theorem isValidExponent_yExponent (N : Q.TaylorVar →₀ ℕ) : Q.IsValidExponent (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have : (fun i => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N (Sum.inl i)) = 0 := by funext i; simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]
    rw [this]; exact Q.L.Q.zero_mem
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]

theorem laurentMonomial_yExponent_mul_prod_rescaleWeight (N : Q.TaylorVar →₀ ℕ) : Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * (N.prod fun s e => Q.rescaleWeight s ^ e) = 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), laurentMonomial, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rcases i with a | j | j
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, rescaleWeight]
  · simp only [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, rescaleWeight, coordUnit, Sum.elim_inr, Sum.elim_inl, if_true, Units.val_mk0, zpow_natCast, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Q.hy j))
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, rescaleWeight, coordUnit]

theorem monomial_mul_hasseDeriv_monomial {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (N : Q.TaylorVar →₀ ℕ) :
    Q.monomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * Q.hasseDeriv N (Q.monomial p) = algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * Q.monomial p := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_hasseDeriv, coe_monomial _ (Q.isValidExponent_yExponent N), coe_monomial _ hp, taylor_laurentMonomial _ hp,
    coeff_C_mul, rescaledBaseChange, RingHom.comp_apply, coeff_rescale, coeff_map]
  rw [show ((algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) : Q.R) : K) = algebraMap (Desingularization.LogResolution.primeSubfield k) K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) from rfl]
  have := Q.laurentMonomial_yExponent_mul_prod_rescaleWeight N
  calc Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * (Q.laurentMonomial p * ((N.prod fun s e => Q.rescaleWeight s ^ e) * algebraMap (Desingularization.LogResolution.primeSubfield k) K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N)))
      = (Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * (N.prod fun s e => Q.rescaleWeight s ^ e)) * (algebraMap (Desingularization.LogResolution.primeSubfield k) K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * Q.laurentMonomial p) := by
        ring
    _ = _ := by rw [this, one_mul]

theorem coeffProdOneAddXZPow_eq_zero_of_isWVar {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (N : Q.TaylorVar →₀ ℕ) (hN : ∃ i, Q.isWVar i = true ∧ N i ≠ 0) :
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N : Desingularization.LogResolution.primeSubfield k) = 0 := by
  obtain ⟨i, hi, hNi⟩ := hN
  rcases i with a | j | j
  · simp [isWVar] at hi
  · simp [isWVar] at hi
  · exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_eq_zero p _ (hp.2.2 j) N hNi

theorem isValidExponent_single (i : Q.TaylorVar) (hi : Q.isYVar i = true) : Q.IsValidExponent (Pi.single i 1) := by
  rcases i with a | j | j
  · simp [isYVar] at hi
  · refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
    · have : (fun i' => (Pi.single (Sum.inr (Sum.inl j)) (1 : ℤ) : Q.TaylorVar → ℤ) (Sum.inl i')) = 0 := by
        funext i'; simp
      rw [this]; exact Q.L.Q.zero_mem
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · simp
  · simp [isYVar] at hi

noncomputable def yExponent (p : Q.TaylorVar → ℤ) : Q.TaylorVar →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if Q.isYVar i then (p i).toNat else 0)

theorem yExponent_eq_ite_isYVar {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p) = fun i => if Q.isYVar i then p i else 0 := by
  funext i
  rcases i with a | j | j
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]
  · simp only [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, yExponent, Sum.elim_inr, Sum.elim_inl, if_true]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, if_true]
    exact Int.toNat_of_nonneg (hp.2.1 j)
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]

theorem yExponent_spec {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) :
    Q.IsValidExponent (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) ∧ (∀ i, Q.isYVar i = true → (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) i = 0) ∧
    Q.hasseDeriv (Q.yExponent p) (Q.monomial p) = Q.monomial (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) ∧
    p = Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p) + (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) := by
  have hv : Q.IsValidExponent (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) := by
    rw [yExponent_eq_ite_isYVar _ hp]
    refine ⟨?_, fun j => ?_, fun j => ?_⟩
    · have : (fun i => (p - fun i => if Q.isYVar i = true then p i else 0) (Sum.inl i)) = fun i => p (Sum.inl i) := by
        funext i; simp [isYVar]
      rw [this]; exact hp.1
    · simp [isYVar]
    · simp [isYVar, hp.2.2 j]
  refine ⟨hv, fun i hi => by rw [yExponent_eq_ite_isYVar _ hp]; simp [hi], ?_, by abel⟩
  have hd := Q.monomial_mul_hasseDeriv_monomial hp (Q.yExponent p)
  have hB : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p (Q.yExponent p) : Desingularization.LogResolution.primeSubfield k) = 1 := by
    have := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_yPart_eq_one (k := Desingularization.LogResolution.primeSubfield k) Q.isYVar p (fun i hi => by
      rcases i with a | j | j
      · simp [isYVar] at hi
      · exact hp.2.1 j
      · simp [isYVar] at hi)
    exact this
  rw [hB, map_one, one_mul] at hd
  have hsum : Q.monomial p = Q.monomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) * Q.monomial (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) := by
    rw [← Q.monomial_add (Q.isValidExponent_yExponent _) hv]; congr 1; abel
  apply mul_left_cancel₀ (Q.monomial_ne_zero (Q.isValidExponent_yExponent (Q.yExponent p)))
  rw [hd]
  exact hsum

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

end TaylorChartData

section HasseSystem

section ApproxConstantLift

open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

section
variable {K : Type*} [CommRing K] {σ : Type}

def HasOrderAtLeast (m : ℕ) (F : MvPowerSeries σ K) : Prop := ∀ N : σ →₀ ℕ, N.degree < m → coeff N F = 0

theorem hasOrderAtLeast_zero_left (F : MvPowerSeries σ K) : HasOrderAtLeast 0 F := fun _ h => absurd h (Nat.not_lt_zero _)

theorem hasOrderAtLeast_zero_right (m : ℕ) : HasOrderAtLeast m (0 : MvPowerSeries σ K) := fun N _ => by rw [map_zero]

theorem hasOrderAtLeast_add {m : ℕ} {F G : MvPowerSeries σ K} (hF : HasOrderAtLeast m F) (hG : HasOrderAtLeast m G) : HasOrderAtLeast m (F + G) :=
  fun N h => by rw [map_add, hF N h, hG N h, add_zero]

theorem hasOrderAtLeast_mul {a b : ℕ} {F G : MvPowerSeries σ K} (hF : HasOrderAtLeast a F) (hG : HasOrderAtLeast b G) : HasOrderAtLeast (a + b) (F * G) := by
  intro N hN
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = N.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem hasOrderAtLeast_pow {a : ℕ} {F : MvPowerSeries σ K} (hF : HasOrderAtLeast a F) : ∀ n : ℕ, HasOrderAtLeast (n * a) (F ^ n)
  | 0 => by rw [Nat.zero_mul]; exact hasOrderAtLeast_zero_left _
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact hasOrderAtLeast_mul (hasOrderAtLeast_pow hF n) hF

end

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

noncomputable def taylorKillW : K →+* MvPowerSeries Q.TaylorVar K := (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun i => Q.isWVar i = true)).comp Q.τ.toRingHom

theorem coeff_taylorKillW (f : K) (N : Q.TaylorVar →₀ ℕ) :
    coeff N (Q.taylorKillW f) = if (∀ i, Q.isWVar i = true → N i = 0) then coeff N (Q.τ f) else 0 := by
  rw [taylorKillW, RingHom.comp_apply, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_zeroVarsRingHom]; rfl

theorem taylorKillW_residueFieldPBasisLift (j : Fin Q.L.d) : Q.taylorKillW (Q.L.W j) = C (Q.L.W j) := by
  rw [taylorKillW, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.2 j, map_add, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, map_mul,
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_X]
  simp [isWVar]

theorem coeff_zero_taylorKillW (f : K) : coeff 0 (Q.taylorKillW f) = f := by
  have h : ∀ i, Q.isWVar i = true → (0 : Q.TaylorVar →₀ ℕ) i = 0 := fun _ _ => rfl
  rw [coeff_taylorKillW, if_pos h, coeff_zero_eq_constantCoeff_apply, Q.h0]

def IsApproxConstant (p s : ℕ) (l : K) : Prop := HasOrderAtLeast (p ^ s) (Q.taylorKillW l - C l)

theorem isApproxConstant_zero_exponent (p : ℕ) (l : K) : Q.IsApproxConstant p 0 l := by
  intro N hN
  rw [pow_zero] at hN
  have hN0 : N = 0 := (Finsupp.degree_eq_zero_iff N).1 (by omega)
  subst hN0
  rw [map_sub, coeff_zero_taylorKillW, coeff_zero_C, sub_self]

theorem isApproxConstant_of_taylorKillW_eq_C (p s : ℕ) {l : K} (h : Q.taylorKillW l = C l) : Q.IsApproxConstant p s l := by
  rw [IsApproxConstant, h, sub_self]; exact hasOrderAtLeast_zero_right _

theorem isApproxConstant_residueFieldPBasisLift (p s : ℕ) (j : Fin Q.L.d) : Q.IsApproxConstant p s (Q.L.W j) := Q.isApproxConstant_of_taylorKillW_eq_C p s (Q.taylorKillW_residueFieldPBasisLift j)

theorem isApproxConstant_one (p s : ℕ) : Q.IsApproxConstant p s 1 := Q.isApproxConstant_of_taylorKillW_eq_C p s (by rw [map_one, map_one])

theorem isApproxConstant_add {p s : ℕ} {f g : K} (hf : Q.IsApproxConstant p s f) (hg : Q.IsApproxConstant p s g) : Q.IsApproxConstant p s (f + g) := by
  have : Q.taylorKillW (f + g) - C (f + g) = (Q.taylorKillW f - C f) + (Q.taylorKillW g - C g) := by rw [map_add, map_add]; ring
  rw [IsApproxConstant, this]; exact hasOrderAtLeast_add hf hg

theorem isApproxConstant_mul {p s : ℕ} {f g : K} (hf : Q.IsApproxConstant p s f) (hg : Q.IsApproxConstant p s g) : Q.IsApproxConstant p s (f * g) := by
  have : Q.taylorKillW (f * g) - C (f * g) = (Q.taylorKillW f - C f) * Q.taylorKillW g + C f * (Q.taylorKillW g - C g) := by
    rw [map_mul, map_mul]; ring
  rw [IsApproxConstant, this]
  have h1 := hasOrderAtLeast_mul hf (hasOrderAtLeast_zero_left (Q.taylorKillW g))
  have h2 := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (C f : MvPowerSeries Q.TaylorVar K)) hg
  rw [Nat.add_zero] at h1; rw [Nat.zero_add] at h2
  exact hasOrderAtLeast_add h1 h2

theorem isApproxConstant_pow {p s : ℕ} {f : K} (hf : Q.IsApproxConstant p s f) : ∀ n : ℕ, Q.IsApproxConstant p s (f ^ n)
  | 0 => by rw [pow_zero]; exact Q.isApproxConstant_one p s
  | n + 1 => by rw [pow_succ]; exact Q.isApproxConstant_mul (isApproxConstant_pow hf n) hf

theorem isApproxConstant_sum {p s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, Q.IsApproxConstant p s (f i)) :
    Q.IsApproxConstant p s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Q.isApproxConstant_of_taylorKillW_eq_C p s (by rw [map_zero, map_zero])
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact Q.isApproxConstant_add (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isApproxConstant_prod {p s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, Q.IsApproxConstant p s (f i)) :
    Q.IsApproxConstant p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Q.isApproxConstant_one p s
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Q.isApproxConstant_mul (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isApproxConstant_pow_char_succ (p : ℕ) [Fact p.Prime] [CharP K p] {s : ℕ} {f : K} (hf : Q.IsApproxConstant p s f) : Q.IsApproxConstant p (s + 1) (f ^ p) := by
  have : CharP (MvPowerSeries Q.TaylorVar K) p := charP_of_injective_ringHom (f := C) MvPowerSeries.C_injective p
  have : Q.taylorKillW (f ^ p) - C (f ^ p) = (Q.taylorKillW f - C f) ^ p := by rw [map_pow, map_pow, sub_pow_char]
  rw [IsApproxConstant, this, pow_succ']
  exact hasOrderAtLeast_pow hf p

theorem residueFieldPBasisLift_mem (j : Fin Q.L.d) : Q.L.W j ∈ Q.R := Q.L.res.1 j

variable [IsLocalRing Q.R]

theorem mem_maximalIdeal_iff (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ Desingularization.LogRegularModels.nonUnits Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

theorem exists_isApproxConstant_lift (p : ℕ) [Fact p.Prime] [CharP K p] (hp : ringExpChar K = p) :
    ∀ s : ℕ, ∀ u : Q.R, ∃ l : Q.R, u - l ∈ maximalIdeal Q.R ∧ Q.IsApproxConstant p s (l : K) := by
  have hres := Q.L.res
  rw [hp] at hres
  intro s
  induction s with
  | zero => exact fun u => ⟨u, by rw [sub_self]; exact Ideal.zero_mem _, Q.isApproxConstant_zero_exponent p _⟩
  | succ s ih =>
    intro u
    obtain ⟨c, hcR, hc⟩ := hres.2.1 u u.2
    choose lf hlf using fun β => ih ⟨c β, hcR β⟩
    let wR : (Fin Q.L.d → Fin p) → Q.R := fun β => ∏ i, (⟨Q.L.W i, Q.residueFieldPBasisLift_mem i⟩ : Q.R) ^ (β i : ℕ)
    have hwR : ∀ β, ((wR β : Q.R) : K) = ∏ i, Q.L.W i ^ (β i : ℕ) := fun β => by
      simp only [wR]; push_cast; rfl
    refine ⟨∑ β, wR β * lf β ^ p, ?_, ?_⟩
    · have h1 : u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p ∈ maximalIdeal Q.R := by
        rw [mem_maximalIdeal_iff]
        have : ((u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p : Q.R) : K) =
            (u : K) - ∑ β, (∏ i, Q.L.W i ^ (β i : ℕ)) * c β ^ p := by
          push_cast
          refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
          rw [hwR]
        rw [this]; exact hc
      have h2 : ∀ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p - wR β * lf β ^ p ∈ maximalIdeal Q.R := by
        intro β
        rw [← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (⟨c β, hcR β⟩ : Q.R) (lf β) p
        rw [ht]
        exact Ideal.mul_mem_right _ _ (hlf β).1
      have : u - ∑ β, wR β * lf β ^ p = (u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p) +
          ∑ β, (wR β * (⟨c β, hcR β⟩ : Q.R) ^ p - wR β * lf β ^ p) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [this]
      exact Ideal.add_mem _ h1 (Ideal.sum_mem _ fun β _ => h2 β)
    · have : ((∑ β, wR β * lf β ^ p : Q.R) : K) = ∑ β, (∏ i, Q.L.W i ^ (β i : ℕ)) * ((lf β : Q.R) : K) ^ p := by
        push_cast
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hwR]
      rw [this]
      refine Q.isApproxConstant_sum _ _ fun β _ => Q.isApproxConstant_mul (Q.isApproxConstant_prod _ _ fun i _ => Q.isApproxConstant_pow (Q.isApproxConstant_residueFieldPBasisLift p _ i) _) ?_
      exact Q.isApproxConstant_pow_char_succ p (hlf β).2

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

end ApproxConstantLift

section HasseSystem

open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

def embedExponent (b : Fin Q.L.r → ℤ) : Q.TaylorVar → ℤ := Sum.elim b (fun _ => 0)

theorem embedExponent_add (a b : Fin Q.L.r → ℤ) : Q.embedExponent (a + b) = Q.embedExponent a + Q.embedExponent b := by
  funext i; rcases i with i | i <;> simp [embedExponent]

theorem isValidExponent_embedExponent {b : Fin Q.L.r → ℤ} (hb : b ∈ Q.L.Q) : Q.IsValidExponent (Q.embedExponent b) :=
  ⟨by simpa [embedExponent] using hb, fun _ => by simp [embedExponent], fun _ => by simp [embedExponent]⟩

theorem laurentMonomial_embedExponent (b : Fin Q.L.r → ℤ) : Q.laurentMonomial (Q.embedExponent b) = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e b := by
  rw [laurentMonomial_eq_mul_prod_parameters]; simp [embedExponent]

theorem laurentMonomial_single_eq_parameters (j : Fin Q.L.c) : Q.laurentMonomial (Pi.single (Sum.inr (Sum.inl j)) 1) = Q.L.y j := by
  rw [laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnit]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zpow_zero]
  · simp

variable [IsLocalRing Q.R]

theorem maximalIdeal_eq_span_monomial : maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsValidExponent p ∧ p ≠ 0 ∧ x = Q.monomial p} := by
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff, Q.L.maxl] at hx
    have key : ∀ z ∈ Submodule.span Q.R ({f | ∃ a ∈ Q.L.Q, a ≠ 0 ∧ f = ((∏ i, Q.L.e i ^ a i : Kˣ) : K)} ∪
        Set.range Q.L.y), ∃ w ∈ Ideal.span {x | ∃ p, Q.IsValidExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}, (w : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩
        · refine ⟨Q.monomial (Q.embedExponent a), Ideal.subset_span ⟨_, Q.isValidExponent_embedExponent ha, ?_, rfl⟩, ?_⟩
          · intro h; apply ha0; funext i; have := congrFun h (Sum.inl i); simpa [embedExponent] using this
          · rw [coe_monomial _ (Q.isValidExponent_embedExponent ha), laurentMonomial_embedExponent]; rfl
        · refine ⟨Q.monomial (Pi.single (Sum.inr (Sum.inl j)) 1),
            Ideal.subset_span ⟨_, Q.isValidExponent_single _ rfl, ?_, rfl⟩, ?_⟩
          · intro h; have := congrFun h (Sum.inr (Sum.inl j)); simp at this
          · rw [coe_monomial _ (Q.isValidExponent_single _ rfl), laurentMonomial_single_eq_parameters]
      | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, Ideal.mul_mem_left _ _ ha, rfl⟩
    obtain ⟨w, hw, hwx⟩ := key _ hx
    rwa [show x = w from Subtype.ext hwx.symm]
  · rw [Ideal.span_le]
    rintro x ⟨p, hp, hp0, rfl⟩
    by_cases hb : (fun i => p (Sum.inl i)) = 0
    · have : ∃ j, p (Sum.inr (Sum.inl j)) ≠ 0 := by
        by_contra h
        push_neg at h
        apply hp0; funext i
        rcases i with a | j | j
        · exact congrFun hb a
        · exact h j
        · exact hp.2.2 j
      obtain ⟨j, hj⟩ := this
      set s : Q.TaylorVar → ℤ := Pi.single (Sum.inr (Sum.inl j)) 1 with hs
      have hv : Q.IsValidExponent (p - s) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - s) (Sum.inl i)) = fun i => p (Sum.inl i) := by funext i; simp [hs]
          rw [this]; exact hp.1
        · have h1 := hp.2.1 j'
          by_cases hjj : j' = j
          · subst hjj; have := hp.2.1 j'; simp [hs]; omega
          · simp [hs, hjj, h1]
        · simp [hs, hp.2.2 j']
      have he : p = s + (p - s) := by abel
      rw [he, Q.monomial_add (Q.isValidExponent_single _ rfl) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff Q _).2 ?_)
      rw [coe_monomial _ (Q.isValidExponent_single _ rfl), laurentMonomial_single_eq_parameters, Q.L.maxl]
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · set b := fun i => p (Sum.inl i) with hbdef
      have hv : Q.IsValidExponent (p - Q.embedExponent b) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have : (fun i => (p - Q.embedExponent b) (Sum.inl i)) = 0 := by funext i; simp [embedExponent, hbdef]
          rw [this]; exact Q.L.Q.zero_mem
        · simp [embedExponent, hp.2.1 j']
        · simp [embedExponent, hp.2.2 j']
      have he : p = Q.embedExponent b + (p - Q.embedExponent b) := by abel
      rw [he, Q.monomial_add (Q.isValidExponent_embedExponent hp.1) hv]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_iff Q _).2 ?_)
      rw [coe_monomial _ (Q.isValidExponent_embedExponent hp.1), laurentMonomial_embedExponent]
      exact laurentMonomial_mem_nonUnits Q.L hp.1 hb

theorem exists_finset_isValidExponent_closure : ∃ G : Finset (Q.TaylorVar → ℤ), (∀ g ∈ G, Q.IsValidExponent g ∧ g ≠ 0) ∧
    ∀ p, Q.IsValidExponent p → p ∈ AddSubmonoid.closure (G : Set (Q.TaylorVar → ℤ)) := by
  classical
  obtain ⟨G0, hG0⟩ := AddSubmonoid.isAddFG_iff.mp Q.L.fg
  set G := (G0.filter (· ≠ 0)).image Q.embedExponent ∪ Finset.univ.image (fun j => (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVar → ℤ))
    with hG
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ha1, ha0⟩ := Finset.mem_filter.1 ha
      refine ⟨Q.isValidExponent_embedExponent (hG0 ▸ AddSubmonoid.subset_closure ha1), ?_⟩
      intro h0; apply ha0; funext i; have := congrFun h0 (Sum.inl i); simpa [embedExponent] using this
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      refine ⟨Q.isValidExponent_single _ rfl, ?_⟩
      intro h0; have := congrFun h0 (Sum.inr (Sum.inl j)); simp at this
  · intro p hp
    have hemb : ∀ b ∈ AddSubmonoid.closure (G0 : Set (Fin Q.L.r → ℤ)),
        Q.embedExponent b ∈ AddSubmonoid.closure (G : Set (Q.TaylorVar → ℤ)) := by
      intro b hb
      induction hb using AddSubmonoid.closure_induction with
      | mem g hg =>
        by_cases h0 : g = 0
        · subst h0
          have : Q.embedExponent 0 = 0 := by funext i; rcases i with i | i <;> simp [embedExponent]
          rw [this]; exact AddSubmonoid.zero_mem _
        · exact AddSubmonoid.subset_closure (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, h0⟩, rfl⟩))
      | zero =>
        have : Q.embedExponent 0 = 0 := by funext i; rcases i with i | i <;> simp [embedExponent]
        rw [this]; exact AddSubmonoid.zero_mem _
      | add x y _ _ hx hy => rw [embedExponent_add]; exact AddSubmonoid.add_mem _ hx hy
    have hsplit : p = Q.embedExponent (fun i => p (Sum.inl i)) +
        ∑ j, (p (Sum.inr (Sum.inl j))).toNat • (Pi.single (Sum.inr (Sum.inl j)) 1 : Q.TaylorVar → ℤ) := by
      funext i
      rcases i with a | j | j
      · simp [embedExponent]
      · simp only [Pi.add_apply, embedExponent, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Sum.inr.injEq, Sum.inl.injEq, zero_add]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp [Int.toNat_of_nonneg (hp.2.1 j)]
      · simp [embedExponent, hp.2.2 j]
    rw [hsplit]
    refine AddSubmonoid.add_mem _ (hemb _ (hG0 ▸ hp.1)) (AddSubmonoid.sum_mem _ fun j _ => ?_)
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))) _

noncomputable def hasseSystem : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.HasseMonomialData (Desingularization.LogResolution.primeSubfield k) Q.R Q.TaylorVar where
  D := Q.hasseDeriv
  D_zero := Q.hasseDeriv_zero
  leib := Q.hasseDeriv_mul
  isY := Q.isYVar
  isW := Q.isWVar
  Valid := Q.IsValidExponent
  mon := Q.monomial
  valid_add _ _ hp hq := Q.isValidExponent_add hp hq
  mon_add _ _ hp hq := Q.monomial_add hp hq
  valid_zero := Q.isValidExponent_zero
  mon_zero := Q.monomial_zero
  valid_single := Q.isValidExponent_single
  delta _ N hp := Q.monomial_mul_hasseDeriv_monomial hp N
  coeff_eq_zero_of_exists_isW _ N hp hN := Q.coeffProdOneAddXZPow_eq_zero_of_isWVar hp N hN
  ylead := Q.yExponent
  ylead_spec _ hp := Q.yExponent_spec hp
  m_span := Q.maximalIdeal_eq_span_monomial
  gens := Q.exists_finset_isValidExponent_closure

theorem hasseSystem_existsApproxConstantLift (p : ℕ) [Fact p.Prime] [CharP K p] (hp : ringExpChar K = p) : Q.hasseSystem.ExistsApproxConstantLift := by
  intro n u
  obtain ⟨l, hul, hl⟩ := Q.exists_isApproxConstant_lift p hp n u
  refine ⟨l, hul, fun N hNW hN0 => ?_⟩
  by_cases hdeg : N.degree < n
  · have hD : Q.hasseDeriv N l = 0 := by
      apply Subtype.ext
      rw [coe_hasseDeriv]
      have h1 := hl N (lt_trans hdeg (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
      have hExpZeroOnWVars : ∀ i, Q.isWVar i = true → N i = 0 := hNW
      rw [map_sub, coeff_taylorKillW, if_pos hExpZeroOnWVars, coeff_C, if_neg hN0, sub_zero] at h1
      rw [ZeroMemClass.coe_zero]; exact h1
    show Q.hasseDeriv N l ∈ _
    rw [hD]; exact Ideal.zero_mem _
  · rw [show n - N.degree = 0 by omega, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

end HasseSystem

end HasseSystem

open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

universe u

theorem laurentMonomial_eq_of_forall_isYVar_eq_zero {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K) {p : Q.TaylorVar → ℤ}
    (hp : ∀ i, Q.isYVar i = true → p i = 0) : Q.laurentMonomial p = laurentMonomial Q.L.e (fun i => p (Sum.inl i)) := by
  rw [TaylorChartData.laurentMonomial_eq_mul_prod_parameters]
  have hz : ∀ j, p (Sum.inr (Sum.inl j)) = 0 := fun j => hp _ rfl
  simp [hz]

theorem eq_spanIn_monomials_of_coeffsIn_taylor {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {πR : Set K} (L : LogCoordinatesFFinite R πR)
    (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (I : Set K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hTay : IsLogTaylorShape L 1 τ) (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f))
    (hIdealSubsetRing : I ⊆ R) (hspan : Desingularization.LogRegularModels.spanIn R I = I) (hIst : ∀ f ∈ I, CoeffsIn I (τ f)) :
    I = Desingularization.LogRegularModels.spanIn R (I ∩ {m | ∃ a ∈ L.Q, m = laurentMonomial L.e a}) := by
  have hy : ∀ j, L.y j ≠ 0 := fun j hj => by
    have h := hTay.2.1 j
    rw [hj, map_zero, map_zero, zero_add, map_one, one_mul] at h
    have h2 := congrArg (coeff (Finsupp.single (Sum.inr (Sum.inl j) : Fin L.r ⊕ Fin L.c ⊕ Fin L.d) 1)) h
    rw [map_zero, coeff_X, if_pos rfl] at h2
    exact zero_ne_one h2
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hp : ringExpChar K = p := ringExpChar.eq K p
  let Q : TaylorChartData k K := ⟨R, πR, L, τ, h0, hTay, hK, hy, fun x => hB.isU_iff x⟩
  let J : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have hJ : ∀ x : R, x ∈ J ↔ (x : K) ∈ I := by
    intro x
    show (x : K) ∈ (Submodule.span R I : Set K) ↔ _
    rw [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan]
  have hstab : ∀ N, ∀ f ∈ J, Q.hasseSystem.D N f ∈ J := by
    intro N f hf
    rw [hJ] at hf ⊢
    exact hIst f hf N
  have hEqSpanMonomial := Q.hasseSystem.eq_span_yFree_monomial_of_hasseDeriv_mem (Q.hasseSystem_existsApproxConstantLift p hp) J hstab
  apply Set.Subset.antisymm
  · intro f hf
    have hfJ : (⟨f, hIdealSubsetRing hf⟩ : R) ∈ J := (hJ _).2 hf
    rw [hEqSpanMonomial] at hfJ
    have key : ∀ x ∈ Ideal.span {x | ∃ p, Q.hasseSystem.Valid p ∧ (∀ i, Q.hasseSystem.isY i = true → p i = 0) ∧ Q.hasseSystem.mon p ∈ J ∧
        x = Q.hasseSystem.mon p}, (x : K) ∈ Submodule.span R (I ∩ {m | ∃ a ∈ L.Q, m = laurentMonomial L.e a}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, hpy, hpJ, rfl⟩ := hx
        refine Submodule.subset_span ⟨(hJ _).1 hpJ, fun i => p (Sum.inl i), hp.1, ?_⟩
        show ((Q.monomial p : R) : K) = _
        rw [TaylorChartData.coe_monomial _ hp, laurentMonomial_eq_of_forall_isYVar_eq_zero Q hpy]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    exact key _ hfJ
  · intro f hf
    have hf' : f ∈ (Submodule.span R I : Set K) :=
      Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan] at hf'

theorem isLocalRing_and_isNoetherianRing_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} (hA : A.FG)
    (hR : R ∈ Desingularization.LogRegularModels.spec A) : IsLocalRing R ∧ IsNoetherianRing R := by
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have h1 := hB.spec_iff.1 hR
  refine ⟨hB.loc_iff.1 h1.1, ?_⟩
  obtain ⟨P, _, _, _, hloc⟩ := hB.atPrime h1.2.1 hR
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact @IsLocalization.isNoetherianRing A _ P.primeCompl R _ (Subalgebra.inclusion h1.2.1).toRingHom.toAlgebra
    hloc inferInstance

theorem eq_spanIn_monomials_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A R : Subalgebra k K} (hA : A.FG) (hR : R ∈ Desingularization.LogRegularModels.spec A) {πR : Set K} (L : LogCoordinatesFFinite R πR)
    (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (I : Set K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hTay : IsLogTaylorShape L 1 τ) (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f))
    (hIdealSubsetRing : I ⊆ R) (hspan : Desingularization.LogRegularModels.spanIn R I = I) (hIst : ∀ f ∈ I, CoeffsIn I (τ f)) :
    I = Desingularization.LogRegularModels.spanIn R (I ∩ {m | ∃ a ∈ L.Q, m = laurentMonomial L.e a}) := by
  have h := isLocalRing_and_isNoetherianRing_of_mem_spec hA hR
  haveI := h.1
  haveI := h.2
  exact eq_spanIn_monomials_of_coeffsIn_taylor p L τ I h0 hTay hK hIdealSubsetRing hspan hIst

theorem taylorStableIdealIsMonomial_of_logCoordPBasisTaylorIntegral (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hA : LogChartRing.LogCoordPBasisTaylorIntegral k) :
    LogChartRing.TaylorStableIdealIsMonomial k := by
  intro K _ _ π R hR L τ I h0 hTay hIdealSubsetRing hspan hIst
  have hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f) := (hA K π R hR L).2.2 τ ⟨h0, hTay⟩
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have hpt := hB.pt hR
  haveI : IsLocalRing R := hB.loc_iff.1 hpt.1
  haveI : IsNoetherianRing R := hpt.2.2.2.1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact eq_spanIn_monomials_of_coeffsIn_taylor p L τ I h0 hTay hK hIdealSubsetRing hspan hIst

theorem taylorStableIdealIsMonomial_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] : LogChartRing.TaylorStableIdealIsMonomial k :=
  taylorStableIdealIsMonomial_of_logCoordPBasisTaylorIntegral k p (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p)

theorem taylorStableIdealIsMonomial_of_fFiniteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : LogChartRing.TaylorStableIdealIsMonomial k := by
  have h := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨h.1⟩
  haveI : CharP k (ringExpChar k) := h.2
  exact taylorStableIdealIsMonomial_of_frobeniusFinite k (ringExpChar k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
