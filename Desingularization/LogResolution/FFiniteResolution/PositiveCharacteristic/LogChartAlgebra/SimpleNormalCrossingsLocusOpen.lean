module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

section LogRegularLocusOpen

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

theorem exists_basicOpen_isLogRegular {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) {π : IdealSheaf k K} {A R : Subalgebra k K} (hA : IsAffineChart A)
    (hS : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) (hR : R ∈ spec A) (hg : IsLogRegular π R) :
    ∃ s ∈ A, IsUnitIn R s ∧ IsAffineChart (localizationAway A s) ∧ R ∈ spec (localizationAway A s) ∧
      ∀ R0 ∈ spec (localizationAway A s), R0 ∈ spec A ∧ IsLogRegular π R0 := by
  obtain ⟨C⟩ := hg
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K π A R hA hR hS C
  have hs0 : s ≠ 0 := hu.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hs0
  refine ⟨s, hs, hu, hc, ?_, fun R0 h0 => ⟨?_, ?_⟩⟩
  · rw [hsp]; exact ⟨hR, hu⟩
  · rw [hsp] at h0; exact h0.1
  · obtain ⟨C', -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0; exact ⟨C'⟩

theorem isOpenIn_setOf_isLogRegular {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hMo : ModelProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} (hW : F.IsNormalizedBlowup W) :
    IsOpenIn {R ∈ W | IsLogRegular (pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨s, -, -, hc, hRs, hall⟩ := exists_basicOpen_isLogRegular hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ hRA hR.2
  exact ⟨localizationAway A s, hc, hRs, fun R0 h0 => ⟨hAW (hall R0 h0).1, (hall R0 h0).2⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus

end LogRegularLocusOpen

section OrthantAutomorphism

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
universe u

theorem exists_addEquiv_map_orthant_eq_orthant {r r' : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hφ : Function.Surjective φ) (T : Set (Fin r))
    (hker : ∀ a, φ a = 0 ↔ ∀ i ∉ T, a i = 0) :
    ∃ f : (Fin r' → ℤ) ≃+ (Fin r' → ℤ), ∀ b, b ∈ Q.map φ ↔ ∀ i, 0 ≤ f b i := by
  classical
  let ρ : (Fin r → ℤ) →+ ({i // i ∉ T} → ℤ) :=
    { toFun := fun a i => a i.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hρ : Function.Surjective ρ := fun g =>
    ⟨fun i => if h : i ∈ T then 0 else g ⟨i, h⟩, funext fun i => by simp [ρ, i.2]⟩
  have hk : φ.ker = ρ.ker := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hker]
    constructor
    · intro h; funext i; exact h i.1 i.2
    · intro h i hi; exact congrFun h ⟨i, hi⟩
  let e1 : (Fin r' → ℤ) ≃+ ({i // i ∉ T} → ℤ) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hk).trans (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ))
  have he1 : ∀ a, e1 (φ a) = ρ a := by
    intro a
    have h0 : QuotientAddGroup.quotientKerEquivOfSurjective φ hφ (QuotientAddGroup.mk a) = φ a := rfl
    simp only [e1, AddEquiv.trans_apply]
    rw [← h0, AddEquiv.symm_apply_apply]
    rfl
  have hcard : Fintype.card {i // i ∉ T} = r' := by
    have h := (e1.toIntLinearEquiv).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h.symm
  let eT : {i // i ∉ T} ≃ Fin r' := Fintype.equivFinOfCardEq hcard
  let e2 : ({i // i ∉ T} → ℤ) ≃+ (Fin r' → ℤ) :=
    { toFun := fun x j => x (eT.symm j), invFun := fun y i => y (eT i),
      left_inv := fun x => funext fun i => by simp, right_inv := fun y => funext fun j => by simp,
      map_add' := fun _ _ => rfl }
  refine ⟨e1.trans e2, fun b => ?_⟩
  constructor
  · rintro ⟨a, ha, rfl⟩ i
    simp only [AddEquiv.trans_apply]
    show 0 ≤ e1 (φ a) (eT.symm i)
    rw [he1]; exact (hQ a).1 ha _
  · intro h
    have hg : ∀ i : {i // i ∉ T}, 0 ≤ e1 b i := by
      intro i
      have := h (eT i)
      simpa [e2] using this
    refine ⟨fun i => if hi : i ∈ T then 0 else e1 b ⟨i, hi⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, hQ]; intro i
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, dite_false]; exact hg _
    · apply e1.injective
      rw [he1]; funext i; simp [ρ, i.2]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus

end OrthantAutomorphism

section SimpleNormalCrossingsOfLogChart

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem isUnitIn_of_isUnitIn_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [this]; exact R.mul_mem hy hi

theorem isSimpleNormalCrossingsAt_of_isLogChart (hB : SubalgebraSpecProperties k) (hCG : LogChartPointHasLogCoord k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) {π : IdealSheaf k K}
    {A R0 : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : IsLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (h0 : R0 ∈ spec A) : IsSimpleNormalCrossingsAt π R0 := by
  classical
  obtain ⟨C', φ, hsurj, hQ', hface, hunit, -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0
  have hpt : IsPoint R0 := ⟨A, hL.1, h0⟩
  have hmem : ∀ a ∈ Q, laurentMonomial e a ∈ R0 := by
    obtain ⟨-, hle, -⟩ := hL.2.2.2.2.1
    intro a ha
    exact (hB.spec_iff.1 h0).2.1 (hle (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  let T : Set (Fin r) := {i | IsUnitIn R0 (laurentMonomial e (Pi.single i 1))}
  have hsQ : ∀ i, (Pi.single i 1 : Fin r → ℤ) ∈ Q := fun i => (hQ _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hker : ∀ a, φ a = 0 ↔ ∀ i ∉ T, a i = 0 := by
    intro a
    constructor
    · intro ha
      have hu : IsUnitIn R0 (laurentMonomial e a) := by simpa [ha, laurentMonomial_zero] using hunit a
      have hc := hUnitExponentMemUnitFace K π _ _ _ _ _ _ _ _ _ hL R0 h0 a hu
      let Z : AddSubgroup (Fin r → ℤ) :=
        { carrier := {a | ∀ i ∉ T, a i = 0}
          add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
          zero_mem' := fun i _ => rfl
          neg_mem' := fun {x} hx i hi => by simp [hx i hi] }
      have hle : AddSubgroup.closure {b | b ∈ Q ∧ IsUnitIn R0 (laurentMonomial e b)} ≤ Z := by
        rw [AddSubgroup.closure_le]
        rintro b ⟨hbQ, hbU⟩ i hi
        by_contra hne
        apply hi
        have hpos : 0 < b i := lt_of_le_of_ne ((hQ b).1 hbQ i) (Ne.symm hne)
        have hrest : b - Pi.single i 1 ∈ Q := (hQ _).2 fun j => by
          by_cases h : j = i
          · subst h; simp; omega
          · simp [h]; exact (hQ b).1 hbQ j
        have hb : b = Pi.single i 1 + (b - Pi.single i 1) := by abel
        rw [hb, laurentMonomial_add] at hbU
        exact isUnitIn_of_isUnitIn_mul_left (hmem _ (hsQ i)) (hmem _ hrest) hbU
      exact hle hc
    · intro ha
      rw [← Finset.univ_sum_single a, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ T
      · have hs : (Pi.single i (a i) : Fin r → ℤ) = a i • Pi.single i (1 : ℤ) := by
          ext j; by_cases h : j = i
          · subst h; simp
          · simp [h]
        rw [hs, map_zsmul, (hface _ (hsQ i)).2 hi, smul_zero]
      · rw [ha i hi, Pi.single_zero, map_zero]
  rw [hSI K π R0 hpt C', hQ']
  exact exists_addEquiv_map_orthant_eq_orthant Q hQ φ hsurj T hker

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus

end SimpleNormalCrossingsOfLogChart

section SimpleNormalCrossingsLocusOpen

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace OpennessOfLogRegularLocus
theorem isOpenIn_isSimpleNormalCrossingsAt {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) (hMo : ModelProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j}
    {W : BirationalSpace k K} (hW : F.IsNormalizedBlowup W) : IsOpenIn {R ∈ W | IsSimpleNormalCrossingsAt (pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨C, hCQ⟩ := hR.2
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K _ A R hA hRA ⟨S, hSf, hSA, hSp⟩ C
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hu.2.1
  refine ⟨localizationAway A s, hc, by rw [hsp]; exact ⟨hRA, hu⟩, fun R0 h0 => ⟨?_, isSimpleNormalCrossingsAt_of_isLogChart hB hCG hUnitExponentMemUnitFace hSI hL hCQ h0⟩⟩
  rw [hsp] at h0
  exact hAW h0.1
end OpennessOfLogRegularLocus

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end SimpleNormalCrossingsLocusOpen
