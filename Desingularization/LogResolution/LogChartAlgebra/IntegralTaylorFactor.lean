module

public import Desingularization.LogResolution.LogChartAlgebra.LinearCoeffDerivation
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

open MvPowerSeries
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffsIn_mul {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : CoeffsIn (R : Set K) F)
    (hG : CoeffsIn (R : Set K) G) : CoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem (fun p _ => R.mul_mem (hF _) (hG _))

theorem coeffsIn_sub {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : CoeffsIn (R : Set K) F)
    (hG : CoeffsIn (R : Set K) G) : CoeffsIn (R : Set K) (F - G) := fun d => by
  rw [map_sub]; exact R.sub_mem (hF d) (hG d)

theorem coeffsIn_C {σ : Type} (R : Subalgebra k K) {x : K} (hx : x ∈ R) :
    CoeffsIn (R : Set K) (C x : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact hx
  · exact R.zero_mem

theorem coeffsIn_of_mul_eq_one {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : CoeffsIn (R : Set K) F)
    (hu : (constantCoeff F)⁻¹ ∈ R) (hFG : F * G = 1) : CoeffsIn (R : Set K) G := by
  classical
  have hF0 : constantCoeff F ≠ 0 := by
    intro h0; have := congrArg constantCoeff hFG; simp [h0] at this
  have key : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → coeff d G ∈ R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hd
    have hcd := congrArg (coeff d) hFG
    rw [coeff_mul, coeff_one] at hcd
    rw [← Finset.add_sum_erase _ _ (by simp : ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d)] at hcd
    simp only [coeff_zero_eq_constantCoeff_apply] at hcd
    have hrest : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 F * coeff p.2 G) ∈ R := by
      refine R.sum_mem (fun p hp => R.mul_mem (hF _) ?_)
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hp2, hp1⟩ := hp
      have h1 : p.1 ≠ 0 := by
        intro h; apply hp2; ext1
        · exact h
        · simp [← hp1, h]
      refine ih p.2.degree ?_ p.2 rfl
      rw [← hd, ← hp1, map_add]
      have : p.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      omega
    have : coeff d G = (constantCoeff F)⁻¹ * ((if d = 0 then 1 else 0) -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 F * coeff p.2 G) := by
      rw [← hcd]; field_simp; ring
    rw [this]
    refine R.mul_mem hu (R.sub_mem ?_ hrest)
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  intro d
  exact key _ d rfl

theorem coeffsIn_mono {σ : Type} {R R' : Subalgebra k K} (h : R ≤ R') {F : MvPowerSeries σ K}
    (hF : CoeffsIn (R : Set K) F) : CoeffsIn (R' : Set K) F := fun d => h (hF d)

def unitsWithIntegralTaylorFactor {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) : Subgroup Kˣ where
  carrier := {x | ∃ G : MvPowerSeries σ ℤ, constantCoeff G = 1 ∧
    τ (x : K) = C (x : K) * MvPowerSeries.map (Int.castRingHom K) G}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨G, hG, hx⟩ ⟨H, hH, hy⟩
    refine ⟨G * H, by simp [hG, hH], ?_⟩
    rw [Units.val_mul, map_mul, hx, hy, map_mul, map_mul]; ring
  inv_mem' := by
    rintro x ⟨G, hG, hx⟩
    refine ⟨MvPowerSeries.invOfUnit G 1, by simp [MvPowerSeries.constantCoeff_invOfUnit], ?_⟩
    have h1 : G * MvPowerSeries.invOfUnit G 1 = 1 := MvPowerSeries.mul_invOfUnit G 1 (by simp [hG])
    have h2 : τ ((x⁻¹ : Kˣ) : K) * τ (x : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h3 : (C ((x⁻¹ : Kˣ) : K) * MvPowerSeries.map (Int.castRingHom K) (MvPowerSeries.invOfUnit G 1)) *
        τ (x : K) = 1 := by
      rw [hx, show ∀ a b c d : MvPowerSeries σ K, a * b * (c * d) = (a * c) * (d * b) by intros; ring,
        ← map_mul, ← map_mul, h1, Units.inv_mul, map_one, map_one, one_mul]
    have hu : IsUnit (τ (x : K)) := IsUnit.of_mul_eq_one (τ ((x⁻¹ : Kˣ) : K)) (by rw [mul_comm]; exact h2)
    exact (hu.mul_left_inj).1 (h2.trans h3.symm)

theorem prod_zpow_mem_unitsWithIntegralTaylorFactor {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (b : Fin r → ℤ) : (∏ i, e i ^ b i : Kˣ) ∈ unitsWithIntegralTaylorFactor τ := by
  refine Subgroup.prod_mem _ (fun i _ => Subgroup.zpow_mem _ ?_ _)
  refine ⟨1 + X (Sum.inl i), by simp, ?_⟩
  rw [hτ.2.1 i]; simp

theorem coeffsIn_mul_C_inv_sub_one {σ : Type} (R : Subalgebra k K) (τ : K →ₐ[k] MvPowerSeries σ K) {x : Kˣ}
    (hx : x ∈ unitsWithIntegralTaylorFactor τ) : CoeffsIn (R : Set K) (τ (x : K) * C ((x : K)⁻¹) - 1) := by
  obtain ⟨G, -, hG⟩ := hx
  rw [hG, show C (x : K) * MvPowerSeries.map (Int.castRingHom K) G * C ((x : K)⁻¹) =
    MvPowerSeries.map (Int.castRingHom K) G * (C ((x : K) * (x : K)⁻¹)) by rw [map_mul]; ring,
    mul_inv_cancel₀ x.ne_zero, map_one, mul_one, ← map_one (MvPowerSeries.map (Int.castRingHom K)), ← map_sub]
  intro d
  rw [MvPowerSeries.coeff_map]
  exact intCast_mem R _

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
