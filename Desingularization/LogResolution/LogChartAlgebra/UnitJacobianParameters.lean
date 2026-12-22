module

public import Desingularization.LogResolution.LogChartAlgebra.LogCharts
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Desingularization.LogResolution.LogChartAlgebra.LinearCoeffDerivation
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

section DifferenceSubgroup

namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts

variable {r : ℕ}

def differenceSubgroup (F : Set (Fin r → ℤ)) (hF0 : (0 : Fin r → ℤ) ∈ F) (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) :
    AddSubgroup (Fin r → ℤ) where
  carrier := {x | ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂}
  zero_mem' := ⟨0, hF0, 0, hF0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, hadd _ ha _ hc, b + d, hadd _ hb _ hd, by abel⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by abel⟩

theorem nsmul_mem_of_zero_mem_of_add_mem {F : Set (Fin r → ℤ)} (hF0 : (0 : Fin r → ℤ) ∈ F)
    (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) {f : Fin r → ℤ} (hf : f ∈ F) (n : ℕ) : n • f ∈ F := by
  induction n with
  | zero => simpa using hF0
  | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hf

theorem exists_free_quotient_of_face (Q : AddSubmonoid (Fin r → ℤ)) (hfg : Q.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (F : Set (Fin r → ℤ)) (hFQ : F ⊆ Q)
    (hF0 : (0 : Fin r → ℤ) ∈ F) (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F)
    (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) :
    ∃ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ),
      Function.Surjective φ ∧ (∀ j, φ (b j) = Pi.single j 1) ∧ (∀ a ∈ Q, φ a = 0 ↔ a ∈ F) ∧
      (∀ a, ∃ f₁ ∈ F, ∃ f₂ ∈ F, a - ∑ j, φ a j • b j = f₁ - f₂) ∧
      (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q.map φ → a ∈ Q.map φ) ∧
      AddSubgroup.closure (Q.map φ : Set (Fin r' → ℤ)) = ⊤ ∧ (Q.map φ).FG := by
  classical
  set G := differenceSubgroup F hF0 hadd with hG
  have hGmem : ∀ x, x ∈ G ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂ := fun x => Iff.rfl
  have htor : ∀ n : ℕ, 0 < n → ∀ x, n • x ∈ G → x ∈ G := by
    intro n hn x hx
    obtain ⟨f₁, h₁, f₂, h₂, hx⟩ := (hGmem _).1 hx
    have hz : n • (x + f₂) = f₁ + (n - 1) • f₂ := by
      rw [smul_add, hx]
      have : n • f₂ = (n - 1) • f₂ + f₂ := by
        rw [← succ_nsmul, Nat.sub_add_cancel hn]
      rw [this]; abel
    have hzF : n • (x + f₂) ∈ F := by rw [hz]; exact hadd _ h₁ _ (nsmul_mem_of_zero_mem_of_add_mem hF0 hadd h₂ _)
    have hzQ : x + f₂ ∈ Q := hsat _ n hn (hFQ hzF)
    have hzF' : x + f₂ ∈ F := by
      refine hface _ hzQ ((n - 1) • (x + f₂)) (AddSubmonoid.nsmul_mem _ hzQ _) ?_
      rw [← succ_nsmul', Nat.sub_add_cancel hn]; exact hzF
    exact (hGmem _).2 ⟨x + f₂, hzF', f₂, h₂, by abel⟩
  let N : Submodule ℤ (Fin r → ℤ) := AddSubgroup.toIntSubmodule G
  have hN : ∀ x, x ∈ N ↔ x ∈ G := fun x => by rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule]; rfl
  haveI : Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ N) := Module.IsTorsionFree.of_smul_eq_zero (fun z m hzm => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hN] at hzm
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    rw [Submodule.Quotient.mk_eq_zero, hN]
    refine htor z.natAbs (Int.natAbs_pos.2 hz) x ?_
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq z with h | h
    · rw [← h]; exact hzm
    · rw [show ((z.natAbs : ℤ)) = -z by omega, neg_smul]; exact G.neg_mem hzm)
  let B := Module.finBasis ℤ ((Fin r → ℤ) ⧸ N)
  let φ : (Fin r → ℤ) →+ (Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ N)) → ℤ) :=
    (B.equivFun.toLinearMap.comp N.mkQ).toAddMonoidHom
  have hφ : ∀ a, φ a = B.equivFun (Submodule.Quotient.mk a) := fun a => rfl
  have hφ0 : ∀ a, φ a = 0 ↔ a ∈ G := fun a => by
    rw [hφ, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, hN]
  have hGQ : ∀ a ∈ Q, a ∈ G ↔ a ∈ F := by
    intro a ha
    constructor
    · rintro ⟨f₁, h₁, f₂, h₂, rfl⟩
      exact hface _ ha _ (hFQ h₂) (by simpa using h₁)
    · intro h; exact ⟨a, h, 0, hF0, by simp⟩
  let b : Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ N)) → Fin r → ℤ := fun j =>
    (Submodule.Quotient.mk_surjective N (B j)).choose
  have hb : ∀ j, Submodule.Quotient.mk (p := N) (b j) = B j := fun j =>
    (Submodule.Quotient.mk_surjective N (B j)).choose_spec
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨m, hm⟩ := B.equivFun.surjective v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
    exact ⟨x, hm⟩
  have hbj : ∀ j, φ (b j) = Pi.single j 1 := fun j => by
    rw [hφ, hb]; funext i; rw [Module.Basis.equivFun_self]; simp [Pi.single_apply, eq_comm]
  have hdiff : ∀ a, a - ∑ j, φ a j • b j ∈ G := by
    intro a
    rw [← hφ0, map_sub, map_sum]
    simp only [map_zsmul]
    rw [sub_eq_zero]
    simp only [hbj]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨_, φ, b, hsurj, hbj, fun a ha => (hφ0 a).trans (hGQ a ha),
    fun a => hdiff a, ?_, ?_, hfg.map φ⟩
  · intro x n hn hx
    obtain ⟨q, hq, hqx⟩ := AddSubmonoid.mem_map.1 hx
    obtain ⟨z, rfl⟩ := hsurj x
    have : n • z - q ∈ G := by rw [← hφ0, map_sub, map_nsmul, hqx, sub_self]
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := this
    have hz : n • (z + f₂) = q + (f₁ + (n - 1) • f₂) := by
      have e2 : n • f₂ = (n - 1) • f₂ + f₂ := by rw [← succ_nsmul, Nat.sub_add_cancel hn]
      rw [smul_add, e2]
      have : n • z = q + f₁ - f₂ := by rw [sub_eq_iff_eq_add] at he; rw [he]; abel
      rw [this]; abel
    have hzQ : z + f₂ ∈ Q := hsat _ n hn (by
      rw [hz]; exact Q.add_mem hq (hFQ (hadd _ h₁ _ (nsmul_mem_of_zero_mem_of_add_mem hF0 hadd h₂ _))))
    refine AddSubmonoid.mem_map.2 ⟨z + f₂, hzQ, ?_⟩
    rw [map_add, (hφ0 f₂).2 ⟨f₂, h₂, 0, hF0, by simp⟩, add_zero]
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, hgen, ← AddMonoidHom.range_eq_map,
      AddMonoidHom.range_eq_top]
    exact hsurj

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts

end DifferenceSubgroup

section IntegralTaylorFactor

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

end IntegralTaylorFactor

open MvPowerSeries
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem prod_zpow_eq_zpow_sum {ι : Type} {G : Type u} [CommGroup G] (u : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ x ∈ s, u ^ f x = u ^ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem laurentMonomial_prod_zpow {r r' : ℕ} (e : Fin r → Kˣ) (b : Fin r' → Fin r → ℤ) (v : Fin r' → ℤ) :
    laurentMonomial (fun j => ∏ i, e i ^ b j i) v = laurentMonomial e (∑ j, v j • b j) := by
  unfold laurentMonomial
  congr 1
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  congr 1
  funext i
  rw [prod_zpow_eq_zpow_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm])

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) : Desingularization.LogRegularModels.IsUnitIn R x := by
  refine ⟨hx, left_ne_zero_of_mul h.2.1, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h.2.1), mul_one]
  rw [this]
  exact R.mul_mem hy h.2.2

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {u s : K} (hu : u ∈ R) (hs : s ∈ S) :
    u * s ∈ Desingularization.LogRegularModels.spanIn R S := by
  have : (⟨u, hu⟩ : R) • s = u * s := rfl
  rw [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, ← this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

theorem spanIn_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : ∀ s ∈ S, ∃ u ∈ R, ∃ t ∈ T, s = u * t) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  have hle : Submodule.span R S ≤ Submodule.span R T := by
    rw [Submodule.span_le]
    intro s hs
    obtain ⟨u, hu, t, ht, rfl⟩ := h s hs
    exact mul_mem_spanIn hu ht
  exact hle hx

theorem radical_unit_mul {R : Subalgebra k K} {x u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : Desingularization.LogRegularModels.radical R {u * x} = Desingularization.LogRegularModels.radical R {x} := by
  have h1 : Desingularization.LogRegularModels.spanIn R {u * x} = Desingularization.LogRegularModels.spanIn R {x} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn (fun s hs => ⟨u, hu.1, x, rfl, by rw [Set.mem_singleton_iff.1 hs]⟩)
    · refine spanIn_subset_spanIn (fun s hs => ⟨u⁻¹, hu.2.2, u * x, rfl, ?_⟩)
      rw [Set.mem_singleton_iff.1 hs, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  ext f
  simp only [Desingularization.LogRegularModels.radical, h1]

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
