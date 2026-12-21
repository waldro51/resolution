import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialMembership

section MonomialCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialUnits
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := MonomialNonUnits.laurentMonomial_add e a (-a)
  rw [add_neg_cancel, MonomialNonUnits.laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, MonomialNonUnits.laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

theorem isUnitIn_mul_div_mul {R : Subalgebra k K} {x y z w : K} (h1 : IsUnitIn R (x / y)) (h2 : IsUnitIn R (z / w)) :
    IsUnitIn R ((x * z) / (y * w)) := by
  have := isUnitIn_mul h1 h2
  rwa [div_mul_div_comm] at this

theorem isUnitIn_div_symm {R : Subalgebra k K} {x y : K} (h : IsUnitIn R (x / y)) : IsUnitIn R (y / x) := by
  have := isUnitIn_inv h
  rwa [inv_div] at this

theorem isUnitIn_div_trans {R : Subalgebra k K} {x y z : K} (hy : y ≠ 0) (h1 : IsUnitIn R (x / y)) (h2 : IsUnitIn R (y / z)) :
    IsUnitIn R (x / z) := by
  have := isUnitIn_mul h1 h2
  rwa [div_mul_div_cancel₀ hy] at this

def ofRadicalEq {R : Subalgebra k K} {S T : Set K} (C : LogCoordinates R S) (h : radicalIn R S = radicalIn R T) : LogCoordinates R T where
  r := C.r
  c := C.c
  d := C.d
  e := C.e
  Q := C.Q
  y := C.y
  W := C.W
  fg := C.fg
  sat := C.sat
  gen := C.gen
  maxl := C.maxl
  res := C.res
  dim := C.dim
  bdry := by
    obtain ⟨a₀, ha, hn, hr⟩ := C.bdry
    exact ⟨a₀, ha, hn, h.symm.trans hr⟩

def monomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem laurentMonomial_eq_monomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a = (monomialUnit e a : K) := rfl

theorem monomialUnit_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : monomialUnit e (a + b) = monomialUnit e a * monomialUnit e b := by
  unfold monomialUnit
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem monomialUnit_single {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : monomialUnit e (Pi.single j 1) = e j := by
  classical
  unfold monomialUnit
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

def monomialAddHom {r : ℕ} (e : Fin r → Kˣ) : (Fin r → ℤ) →+ Additive Kˣ where
  toFun a := Additive.ofMul (monomialUnit e a)
  map_zero' := by simp [monomialUnit]
  map_add' a b := by rw [monomialUnit_add]; rfl

def monomialCoords {r s : ℕ} (e : Fin r → Kˣ) (g : (Fin s → ℤ) →+ (Fin r → ℤ)) : Fin s → Kˣ :=
  fun j => monomialUnit e (g (Pi.single j 1))

theorem monomialUnit_monomialCoords {r s : ℕ} (e : Fin r → Kˣ) (g : (Fin s → ℤ) →+ (Fin r → ℤ)) (b : Fin s → ℤ) :
    monomialUnit (monomialCoords e g) b = monomialUnit e (g b) := by
  have h : monomialAddHom (monomialCoords e g) = (monomialAddHom e).comp g := by
    refine AddMonoidHom.functions_ext _ _ _ fun j x => ?_
    have hx : (Pi.single j x : Fin s → ℤ) = x • Pi.single j 1 := by
      rw [← Pi.single_smul]; simp
    rw [hx, map_zsmul, AddMonoidHom.comp_apply, map_zsmul, map_zsmul]
    congr 1
    show Additive.ofMul (monomialUnit (monomialCoords e g) (Pi.single j 1)) = Additive.ofMul (monomialUnit e (g (Pi.single j 1)))
    rw [monomialUnit_single]; rfl
  exact congrArg Additive.toMul (DFunLike.congr_fun h b)

theorem exists_logCoordinates_monoid_eq_orthant_of_addEquiv {R : Subalgebra k K} {S : Set K} (C : LogCoordinates R S) (f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ))
    (hf : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i) : ∃ C' : LogCoordinates R S, ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i := by
  have hmem : ∀ b, b ∈ C.Q.map f.toAddMonoidHom ↔ f.symm b ∈ C.Q := fun b => AddSubmonoid.mem_map_equiv
  have hmu : ∀ b, monomialUnit (monomialCoords C.e f.symm.toAddMonoidHom) b = monomialUnit C.e (f.symm b) :=
    fun b => monomialUnit_monomialCoords _ _ b
  obtain ⟨a₀, ha₀, hn, hr⟩ := C.bdry
  refine ⟨{ r := C.r
            c := C.c
            d := C.d
            e := monomialCoords C.e f.symm.toAddMonoidHom
            Q := C.Q.map f.toAddMonoidHom
            y := C.y
            W := C.W
            fg := C.fg.map _
            sat := ?_
            gen := ?_
            maxl := ?_
            res := C.res
            dim := C.dim
            bdry := ?_ }, ?_⟩
  · intro b n hn0 hb
    rw [hmem] at hb ⊢
    rw [map_nsmul] at hb
    exact C.sat _ n hn0 hb
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, C.gen]
    exact AddSubgroup.map_top_of_surjective _ f.surjective
  · rw [C.maxl]
    congr 1
    refine congrArg (· ∪ Set.range C.y) ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, h0, rfl⟩
      refine ⟨f a, (hmem _).2 (by simpa using ha), fun h => h0 (by simpa using congrArg f.symm h), ?_⟩
      show (monomialUnit C.e a : K) = (monomialUnit (monomialCoords C.e f.symm.toAddMonoidHom) (f a) : K)
      rw [hmu]; simp
    · rintro ⟨b, hb, h0, rfl⟩
      refine ⟨f.symm b, (hmem _).1 hb, fun h => h0 (by simpa using congrArg f h), ?_⟩
      show (monomialUnit (monomialCoords C.e f.symm.toAddMonoidHom) b : K) = (monomialUnit C.e (f.symm b) : K)
      rw [hmu]
  · refine ⟨f a₀, (hmem _).2 (by simpa using ha₀), fun b hb => ?_, ?_⟩
    · obtain ⟨n, hn'⟩ := hn _ ((hmem b).1 hb)
      refine ⟨n, (hmem _).2 ?_⟩
      rw [map_sub, map_nsmul, AddEquiv.symm_apply_apply]; exact hn'
    · rw [hr]
      show radicalIn R {(monomialUnit C.e a₀ : K)} = radicalIn R {(monomialUnit (monomialCoords C.e f.symm.toAddMonoidHom) (f a₀) : K)}
      rw [hmu]; simp
  · intro b
    show b ∈ C.Q.map f.toAddMonoidHom ↔ _
    rw [hmem, hf]; simp

end MonomialUnits
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end MonomialCoordinates

section MonoidOrthantEquiv

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialUnits
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hMonomialUnitExponentEqZero : MonomialUnitExponentEqZero k) {R : Subalgebra k K} (hR : IsPoint R)
  {T : Set K} (hT : T ⊆ R)
include hMonomialUnitExponentEqZero hR

theorem eq_of_isUnitIn_div_laurentMonomial (D : LogCoordinates R T) {b b' : Fin D.r → ℤ} (h : IsUnitIn R (laurentMonomial D.e b / laurentMonomial D.e b')) : b = b' :=
  sub_eq_zero.1 (hMonomialUnitExponentEqZero K (fun _ => T) R hR D _ (by rwa [laurentMonomial_sub]))

include hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hT

theorem exists_isUnitIn_div_laurentMonomial (C C' : LogCoordinates R T) (c : Fin C.r → ℤ) : ∃ b, IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e b) := by
  have hc : c ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := C.gen ▸ AddSubgroup.mem_top c
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨hM, -⟩ := hMonomialsMemMono K (fun _ => T) R hR hT C x hx
    obtain ⟨b, -, hu⟩ := hMonomialDivisorEqUnitMulMonomial K (fun _ => T) R hR C' _ hM
    exact ⟨b, hu⟩
  | zero => exact ⟨0, by rw [MonomialNonUnits.laurentMonomial_zero, MonomialNonUnits.laurentMonomial_zero, div_one]; exact MonomialNonUnits.isUnitIn_one R⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, h1⟩ := hx
    obtain ⟨b2, h2⟩ := hy
    exact ⟨b1 + b2, by rw [MonomialNonUnits.laurentMonomial_add, MonomialNonUnits.laurentMonomial_add]; exact isUnitIn_mul_div_mul h1 h2⟩
  | neg x _ hx =>
    obtain ⟨b, h⟩ := hx
    exact ⟨-b, by rw [laurentMonomial_neg, laurentMonomial_neg, inv_div_inv]; exact isUnitIn_div_symm h⟩

theorem exists_addMonoidHom_isUnitIn_div_laurentMonomial (C C' : LogCoordinates R T) :
    ∃ g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ), ∀ c, IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e (g c)) := by
  choose g hg using exists_isUnitIn_div_laurentMonomial hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C C'
  refine ⟨AddMonoidHom.mk' g fun c1 c2 => ?_, fun c => hg c⟩
  apply eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C'
  have h1 := isUnitIn_div_symm (hg (c1 + c2))
  have h2 := isUnitIn_mul_div_mul (hg c1) (hg c2)
  rw [← MonomialNonUnits.laurentMonomial_add, ← MonomialNonUnits.laurentMonomial_add] at h2
  exact isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) h1 h2

theorem map_mem_monoid_of_isUnitIn_div (C C' : LogCoordinates R T) (g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ))
    (hg : ∀ c, IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e (g c))) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : g a ∈ C'.Q := by
  obtain ⟨hM, -⟩ := hMonomialsMemMono K (fun _ => T) R hR hT C a ha
  obtain ⟨b, hb, hu⟩ := hMonomialDivisorEqUnitMulMonomial K (fun _ => T) R hR C' _ hM
  have : g a = b := eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C' (isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) (isUnitIn_div_symm (hg a)) hu)
  rw [this]; exact hb

theorem exists_addEquiv_monoid_iff (C C' : LogCoordinates R T) :
    ∃ φ : (Fin C.r → ℤ) ≃+ (Fin C'.r → ℤ), ∀ a, a ∈ C.Q ↔ φ a ∈ C'.Q := by
  obtain ⟨g, hg⟩ := exists_addMonoidHom_isUnitIn_div_laurentMonomial hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C C'
  obtain ⟨h, hh⟩ := exists_addMonoidHom_isUnitIn_div_laurentMonomial hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C' C
  have hgh : ∀ c, h (g c) = c := fun c =>
    (eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C (isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) (hg c) (hh (g c)))).symm
  have hhg : ∀ b, g (h b) = b := fun b =>
    (eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C' (isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) (hh b) (hg (h b)))).symm
  refine ⟨{ toFun := g, invFun := h, left_inv := hgh, right_inv := hhg, map_add' := g.map_add }, fun a => ?_⟩
  show a ∈ C.Q ↔ g a ∈ C'.Q
  refine ⟨map_mem_monoid_of_isUnitIn_div hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C C' g hg, fun ha => ?_⟩
  have := map_mem_monoid_of_isUnitIn_div hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C' C h hh ha
  rwa [hgh] at this

end

theorem exists_addEquiv_monoid_iff_nonneg_of_isPoint (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hMonomialUnitExponentEqZero : MonomialUnitExponentEqZero k) {R : Subalgebra k K} (hR : IsPoint R)
    {S : Set K} (C C' : LogCoordinates R S) (hC' : ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i := by
  obtain ⟨a₀, ha₀, -, hr⟩ := C.bdry
  have hT : ({laurentMonomial C.e a₀} : Set K) ⊆ R := by
    rintro x rfl; exact MonomialNonUnits.laurentMonomial_mem_of_mem_monoid C ha₀
  obtain ⟨φ, hφ⟩ := exists_addEquiv_monoid_iff hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT (ofRadicalEq C hr) (ofRadicalEq C' hr)
  have hrr : C'.r = C.r := by
    have := (φ.toIntLinearEquiv).finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin C.r ≃ Fin C'.r := finCongr hrr.symm
  let ψ : (Fin C'.r → ℤ) ≃+ (Fin C.r → ℤ) := (LinearEquiv.funCongrLeft ℤ ℤ e).toAddEquiv
  let φ' : (Fin C.r → ℤ) ≃+ (Fin C'.r → ℤ) := φ
  refine ⟨φ'.trans ψ, fun a => ?_⟩
  have h1 : a ∈ C.Q ↔ φ' a ∈ C'.Q := hφ a
  rw [h1, hC']
  have h2 : ∀ i, (φ'.trans ψ) a i = φ' a (e i) := fun i => rfl
  simp only [h2]
  exact ⟨fun h i => h _, fun h j => by simpa using h (e.symm j)⟩

end MonomialUnits
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end MonoidOrthantEquiv

section SimpleNormalCrossingsFreeMonoid

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem sncIffFreeMonoid (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hMonomialsMemMono : MonomialsMemMono k) (hMonomialUnitExpZero : MonomialUnitExponentEqZero k) : SncIffFreeMonoid k := by
  intro K _ _ π R hR C
  constructor
  · rintro ⟨C', hC'⟩
    exact MonomialUnits.exists_addEquiv_monoid_iff_nonneg_of_isPoint hMonomialDivEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExpZero hR C C' hC'
  · rintro ⟨f, hf⟩
    exact MonomialUnits.exists_logCoordinates_monoid_eq_orthant_of_addEquiv C f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end SimpleNormalCrossingsFreeMonoid
