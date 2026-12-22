module

public import Desingularization.LogResolution.TorusFamilies.GeneratorProducts
public import Desingularization.LogResolution.TorusFamilies.LaurentMonomialUnit
public import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.RegularLocalRingLogRegular
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree

@[expose] public section

section NonUnitsPolynomialExpansion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

section
variable {T : Type*} [CommRing T]

theorem sum_range_mul_eq_sum_sum (p N : ℕ) (F : ℕ → T) :
    ∑ n ∈ Finset.range (p * N), F n = ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range p, F (p * m + l) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

variable (p : ℕ) [hp : Fact p.Prime] [CharP T p]

theorem sum_mul_sum_pow_eq_sum_range_mul_pow {d : ℕ} (N : ℕ) (ν : T) (w : Fin d → T) (a : Fin p → (Fin d → Fin p) → ℕ → T) :
    ∑ l : Fin p, ∑ β : Fin d → Fin p, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) *
        (∑ m ∈ Finset.range N, a l β m * ν ^ m) ^ p =
      ∑ n ∈ Finset.range (p * N), (∑ β : Fin d → Fin p, (∏ j, w j ^ (β j : ℕ)) *
        a ⟨n % p, Nat.mod_lt _ hp.out.pos⟩ β (n / p) ^ p) * ν ^ n := by
  rw [sum_range_mul_eq_sum_sum]
  have h1 : ∀ m ∈ Finset.range N, ∑ l ∈ Finset.range p, (∑ β : Fin d → Fin p, (∏ j, w j ^ (β j : ℕ)) *
        a ⟨(p * m + l) % p, Nat.mod_lt _ hp.out.pos⟩ β ((p * m + l) / p) ^ p) * ν ^ (p * m + l) =
      ∑ l : Fin p, ∑ β : Fin d → Fin p, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) * (a l β m ^ p * ν ^ (p * m)) := by
    intro m _
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl1 : (p * m + (l : ℕ)) % p = l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]
    have hl2 : (p * m + (l : ℕ)) / p = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt l.2, zero_add]
    have hfin : (⟨(p * m + (l : ℕ)) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) = l := Fin.ext hl1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hfin, hl2, pow_add]
    ring
  rw [Finset.sum_congr rfl h1]
  have hL : ∀ l : Fin p, ∀ β : Fin d → Fin p, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) *
        (∑ m ∈ Finset.range N, a l β m * ν ^ m) ^ p =
      ∑ m ∈ Finset.range N, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) * (a l β m ^ p * ν ^ (p * m)) := by
    intro l β
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm m p]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => hL l β]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm)).symm
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_polynomial_eq_eval₂_of_mem_adjoin (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (ν : K') {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν})) :
    ∃ P : Polynomial K, (∀ n, P.coeff n ∈ R₀) ∧ x = P.eval₂ (i : K →+* K') ν := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · refine ⟨Polynomial.C r, fun n => ?_, by simp⟩
      rw [Polynomial.coeff_C]; split_ifs
      · exact hr
      · exact R₀.zero_mem
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨Polynomial.X, fun n => ?_, by simp⟩
      rw [Polynomial.coeff_X]; split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap c =>
    refine ⟨Polynomial.C (algebraMap k K c), fun n => ?_, by simp⟩
    rw [Polynomial.coeff_C]; split_ifs
    · exact R₀.algebraMap_mem c
    · exact R₀.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun n => by rw [Polynomial.coeff_add]; exact R₀.add_mem (hP n) (hQ n), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun n => ?_, by simp [Polynomial.eval₂_mul]⟩
    rw [Polynomial.coeff_mul]
    exact R₀.sum_mem fun x _ => R₀.mul_mem (hP _) (hQ _)

theorem eval₂_eq_sum_range_coeff (i : K →ₐ[k] K') (ν : K') (P : Polynomial K) (N : ℕ) (hN : P.natDegree < N) :
    P.eval₂ (i : K →+* K') ν = ∑ n ∈ Finset.range N, i (P.coeff n) * ν ^ n :=
  Polynomial.eval₂_eq_sum_range' _ hN _

theorem sum_mem_nonUnits (hb : LocalizationAxioms k) {S : Subalgebra k K'} (hloc : IsLocalSubring S) {ι : Type*} (s : Finset ι) (f : ι → K')
    (h : ∀ j ∈ s, f j ∈ Desingularization.LogRegularModels.nonUnits S) : ∑ j ∈ s, f j ∈ Desingularization.LogRegularModels.nonUnits S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HomogeneousLogCoords.zero_mem_nonUnits S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact HomogeneousLogCoords.add_mem_nonUnits hb hloc (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem prod_cons_pow {p d : ℕ} (ν : K') (w : Fin d → K') (γ : Fin (d + 1) → Fin p) :
    ∏ j, (Fin.cons ν w : Fin (d + 1) → K') j ^ (γ j : ℕ) = ν ^ (γ 0 : ℕ) * ∏ j : Fin d, w j ^ (γ j.succ : ℕ) := by
  rw [Fin.prod_univ_succ]; simp

theorem sum_eq_sum_sum_cons {p d : ℕ} (F : (Fin (d + 1) → Fin p) → K') :
    ∑ γ, F γ = ∑ l : Fin p, ∑ β : Fin d → Fin p, F (Fin.cons l β) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin p)) (fun x => F (Fin.cons x.1 x.2)) F
    (fun x => rfl)).symm

theorem isUnitIn_mul {S : Subalgebra k K'} {a b : K'} (ha : Desingularization.LogRegularModels.IsUnitIn S a) (hb : Desingularization.LogRegularModels.IsUnitIn S b) : Desingularization.LogRegularModels.IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (S : Subalgebra k K') : Desingularization.LogRegularModels.IsUnitIn S 1 := ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem isUnitIn_prod (S : Subalgebra k K') {ι : Type*} (s : Finset ι) (e : ι → K') (h : ∀ j ∈ s, Desingularization.LogRegularModels.IsUnitIn S (e j)) :
    Desingularization.LogRegularModels.IsUnitIn S (∏ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable (p : ℕ) [hp : Fact p.Prime] [CharP K' p] (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (R₀ : Subalgebra k K)
  (S : Subalgebra k K') (ν : K') {d : ℕ} (W : Fin d → K)
  (hloc0 : IsLocalSubring R₀) (hlocS : IsLocalSubring S) (hmap : R₀.map i ≤ S) (hν : Desingularization.LogRegularModels.IsUnitIn S ν)
  (hU : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
  (hgen : ∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S)
  (hW : IsResidueFieldPBasis p R₀ W)

include hmap in
theorem map_mem {a : K} (ha : a ∈ R₀) : i a ∈ S := hmap ⟨a, ha, rfl⟩

include hmap hU in
theorem map_mem_nonUnits {a : K} (ha : a ∈ Desingularization.LogRegularModels.nonUnits R₀) : i a ∈ Desingularization.LogRegularModels.nonUnits S := by
  refine ⟨map_mem i R₀ S hmap ha.1, fun h => ha.2 ?_⟩
  have h1 := (hU {0} (fun _ => a) (fun _ => ha.1)).1 (by simpa using h)
  obtain ⟨n, -, hn⟩ := h1
  exact hn

include hmap hU hb hlocS hν in
theorem sum_map_mul_pow_mem_nonUnits (s : Finset ℕ) (a : ℕ → K) (ha : ∀ n ∈ s, a n ∈ Desingularization.LogRegularModels.nonUnits R₀) :
    ∑ n ∈ s, i (a n) * ν ^ n ∈ Desingularization.LogRegularModels.nonUnits S := by
  refine sum_mem_nonUnits hb hlocS s _ fun n hn => ?_
  rw [mul_comm]
  exact HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (S.pow_mem hν.1 n) (map_mem_nonUnits i R₀ S ν hmap hU (ha n hn))

include hmap hν hW in
theorem prod_cons_pow_mem (γ : Fin (d + 1) → Fin p) :
    ∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ) ∈ S := by
  rw [prod_cons_pow]
  refine S.mul_mem (S.pow_mem hν.1 _) (S.prod_mem fun j _ => S.pow_mem ?_ _)
  exact map_mem i R₀ S hmap (hW.1 j)

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (p : ℕ) [hp : Fact p.Prime] [CharP K' p] (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (R₀ : Subalgebra k K)
  (S : Subalgebra k K') (ν : K') {d : ℕ} (W : Fin d → K)
  (hloc0 : IsLocalSubring R₀) (hlocS : IsLocalSubring S) (hmap : R₀.map i ≤ S) (hν : Desingularization.LogRegularModels.IsUnitIn S ν)
  (hU : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
  (hgen : ∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S)
  (hW : IsResidueFieldPBasis p R₀ W)

theorem sum_prod_cons_mul_pow_eq_pow_mul_sum_range (N : ℕ) (c : ℕ → (Fin d → Fin p) → K) (E : K') :
    ∑ γ : Fin (d + 1) → Fin p, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) *
        ((∑ m ∈ Finset.range N, i (c (p * m + (γ 0 : ℕ)) (Fin.tail γ)) * ν ^ m) * E) ^ p =
      E ^ p * ∑ n ∈ Finset.range (p * N),
        i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c n β ^ p) * ν ^ n := by
  rw [sum_eq_sum_sum_cons]
  have h1 : ∀ (l : Fin p) (β : Fin d → Fin p),
      (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ ((Fin.cons l β : Fin (d + 1) → Fin p) j : ℕ)) *
        ((∑ m ∈ Finset.range N, i (c (p * m + ((Fin.cons l β : Fin (d + 1) → Fin p) 0 : ℕ))
          (Fin.tail (Fin.cons l β : Fin (d + 1) → Fin p))) * ν ^ m) * E) ^ p =
      E ^ p * (ν ^ (l : ℕ) * (∏ j, i (W j) ^ (β j : ℕ)) *
        (∑ m ∈ Finset.range N, (fun l β m => i (c (p * m + (l : ℕ)) β)) l β m * ν ^ m) ^ p) := by
    intro l β
    rw [prod_cons_pow]
    simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
    ring
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => h1 l β]
  simp_rw [← Finset.mul_sum]
  rw [sum_mul_sum_pow_eq_sum_range_mul_pow p N ν (fun j => i (W j)) (fun l β m => i (c (p * m + (l : ℕ)) β))]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : p * (n / p) + n % p = n := Nat.div_add_mod n p
  simp only [hn, map_sum, map_mul, map_prod, map_pow]

include hb hlocS hmap hν hU hgen hW in
theorem exists_sub_sum_mul_pow_mem_nonUnits (f : K') (hf : f ∈ S) : ∃ c : (Fin (d + 1) → Fin p) → K', (∀ γ, c γ ∈ S) ∧
    f - ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p ∈ Desingularization.LogRegularModels.nonUnits S := by
  obtain ⟨n, hn, e, he, heU, hfe⟩ := hgen f hf
  have he0 : e ≠ 0 := heU.2.1
  have hx : n * e ^ (p - 1) ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}) :=
    Subalgebra.mul_mem _ hn (Subalgebra.pow_mem _ he _)
  obtain ⟨P, hP, hPx⟩ := exists_polynomial_eq_eval₂_of_mem_adjoin i R₀ ν hx
  choose c hc using fun m => hW.2.1 (P.coeff m) (hP m)
  set N := P.natDegree + 1 with hN
  refine ⟨fun γ => (∑ m ∈ Finset.range N, i (c (p * m + (γ 0 : ℕ)) (Fin.tail γ)) * ν ^ m) * e⁻¹,
    fun γ => ?_, ?_⟩
  · exact S.mul_mem (S.sum_mem fun m _ => S.mul_mem (map_mem i R₀ S hmap ((hc _).1 _)) (S.pow_mem hν.1 m))
      heU.2.2
  · rw [sum_prod_cons_mul_pow_eq_pow_mul_sum_range p i ν W N c e⁻¹]
    set T := ∑ n ∈ Finset.range (p * N), i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c n β ^ p) * ν ^ n
    have hpN : P.natDegree < p * N := by
      have : N ≤ p * N := Nat.le_mul_of_pos_left N hp.out.pos
      omega
    have hxs : n * e ^ (p - 1) = ∑ n ∈ Finset.range (p * N), i (P.coeff n) * ν ^ n :=
      hPx.trans (eval₂_eq_sum_range_coeff i ν P _ hpN)
    have herr : n * e ^ (p - 1) - T ∈ Desingularization.LogRegularModels.nonUnits S := by
      rw [hxs, ← Finset.sum_sub_distrib]
      have : ∀ m ∈ Finset.range (p * N), i (P.coeff m) * ν ^ m -
          i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c m β ^ p) * ν ^ m =
          i (P.coeff m - ∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c m β ^ p) * ν ^ m := by
        intro m _; rw [map_sub, sub_mul]
      rw [Finset.sum_congr rfl this]
      exact sum_map_mul_pow_mem_nonUnits hb i R₀ S ν hlocS hmap hν hU _ _ fun m _ => (hc m).2
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
    have h1 : e⁻¹ * e = 1 := inv_mul_cancel₀ he0
    have h3 : e⁻¹ ^ p * e ^ (p - 1) = e⁻¹ := by
      have : e⁻¹ ^ p = e⁻¹ ^ (p - 1) * e⁻¹ := by rw [← pow_succ, hp1]
      rw [this, mul_right_comm, ← mul_pow, h1, one_pow, one_mul]
    have key : f - e⁻¹ ^ p * T = e⁻¹ * (f * e - n) + e⁻¹ ^ p * (n * e ^ (p - 1) - T) := by
      linear_combination (-f) * h1 - n * h3
    rw [key]
    exact HomogeneousLogCoords.add_mem_nonUnits hb hlocS (HomogeneousLogCoords.mul_mem_nonUnits hb hlocS heU.2.2 hfe)
      (HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (S.pow_mem heU.2.2 p) herr)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis

end NonUnitsPolynomialExpansion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (p : ℕ) [hp : Fact p.Prime] [CharP K' p] (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (R₀ : Subalgebra k K)
  (S : Subalgebra k K') (ν : K') {d : ℕ} (W : Fin d → K)
  (hloc0 : IsLocalSubring R₀) (hlocS : IsLocalSubring S) (hmap : R₀.map i ≤ S) (hν : Desingularization.LogRegularModels.IsUnitIn S ν)
  (hU : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
  (hgen : ∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S)
  (hW : IsResidueFieldPBasis p R₀ W)

theorem pow_mem_nonUnits (hb' : LocalizationAxioms k) {S' : Subalgebra k K'} (hl : IsLocalSubring S') {x : K'} (hx : x ∈ Desingularization.LogRegularModels.nonUnits S') :
    x ^ p ∈ Desingularization.LogRegularModels.nonUnits S' := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  rw [← hp1, pow_succ]
  exact HomogeneousLogCoords.mul_mem_nonUnits hb' hl (S'.pow_mem hx.1 _) hx

include hb hlocS hmap hν hU hgen hW in
theorem mem_nonUnits_of_sum_mul_pow_mem_nonUnits (c : (Fin (d + 1) → Fin p) → K') (hcS : ∀ γ, c γ ∈ S)
    (hsum : ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p ∈ Desingularization.LogRegularModels.nonUnits S) :
    ∀ γ, c γ ∈ Desingularization.LogRegularModels.nonUnits S := by
  classical
  choose nn hnn ee hee heeU hce using fun γ => hgen (c γ) (hcS γ)
  set E := ∏ γ, ee γ with hE
  have hEU : Desingularization.LogRegularModels.IsUnitIn S E := isUnitIn_prod S _ _ fun γ _ => heeU γ
  set n' : (Fin (d + 1) → Fin p) → K' := fun γ => nn γ * ∏ γ' ∈ Finset.univ.erase γ, ee γ' with hn'
  have hn'Ad : ∀ γ, n' γ ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}) := fun γ =>
    Subalgebra.mul_mem _ (hnn γ) (Subalgebra.prod_mem _ fun γ' _ => hee γ')
  have hcl : ∀ γ, c γ * E - n' γ ∈ Desingularization.LogRegularModels.nonUnits S := by
    intro γ
    have : c γ * E - n' γ = (∏ γ' ∈ Finset.univ.erase γ, ee γ') * (c γ * ee γ - nn γ) := by
      rw [hE, ← Finset.mul_prod_erase Finset.univ ee (Finset.mem_univ γ)]; ring
    rw [this]
    exact HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (S.prod_mem fun γ' _ => (heeU γ').1) (hce γ)
  have hpm := prod_cons_pow_mem p i R₀ S ν W hmap hν hW
  have hsum2 : ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * n' γ ^ p ∈
      Desingularization.LogRegularModels.nonUnits S := by
    have hA := HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (S.pow_mem hEU.1 p) hsum
    have hB : E ^ p * ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p -
        ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * n' γ ^ p ∈ Desingularization.LogRegularModels.nonUnits S := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_mem_nonUnits hb hlocS _ _ fun γ _ => ?_
      have : E ^ p * ((∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p) -
          (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * n' γ ^ p =
          (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * (c γ * E - n' γ) ^ p := by
        rw [sub_pow_char, mul_pow]; ring
      rw [this]
      exact HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (hpm γ) (pow_mem_nonUnits p hb hlocS (hcl γ))
    have : ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * n' γ ^ p =
        E ^ p * ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p -
        (E ^ p * ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p -
        ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * n' γ ^ p) := by ring
    rw [this, sub_eq_add_neg]
    exact HomogeneousLogCoords.add_mem_nonUnits hb hlocS hA (HomogeneousLogCoords.neg_mem_nonUnits hb hlocS hB)
  choose P hP hPx using fun γ => exists_polynomial_eq_eval₂_of_mem_adjoin i R₀ ν (hn'Ad γ)
  set N := (Finset.univ.sup fun γ => (P γ).natDegree) + 1 with hN
  have hdeg : ∀ γ, (P γ).natDegree < N := fun γ =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun γ => (P γ).natDegree) (Finset.mem_univ γ))
  have hn'sum : ∀ γ, n' γ = ∑ m ∈ Finset.range N, i ((P γ).coeff m) * ν ^ m := fun γ =>
    (hPx γ).trans (eval₂_eq_sum_range_coeff i ν (P γ) N (hdeg γ))
  set c' : ℕ → (Fin d → Fin p) → K := fun n β =>
    (P (Fin.cons (⟨n % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) β)).coeff (n / p) with hc'def
  have hc' : ∀ γ m, c' (p * m + (γ 0 : ℕ)) (Fin.tail γ) = (P γ).coeff m := by
    intro γ m
    have h1 : (p * m + (γ 0 : ℕ)) % p = γ 0 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (γ 0).2]
    have h2 : (p * m + (γ 0 : ℕ)) / p = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (γ 0).2, zero_add]
    have hf : (⟨(p * m + (γ 0 : ℕ)) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) = γ 0 := Fin.ext h1
    simp only [hc'def, hf, h2, Fin.cons_self_tail]
  have hreg := sum_prod_cons_mul_pow_eq_pow_mul_sum_range p i ν W N c' 1
  simp only [mul_one, one_pow, one_mul] at hreg
  have hsum3 : ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * n' γ ^ p =
      ∑ n ∈ Finset.range (p * N), i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c' n β ^ p) * ν ^ n := by
    rw [← hreg]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hn'sum γ]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hc']
  rw [hsum3] at hsum2
  have hbR : ∀ n, (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c' n β ^ p) ∈ R₀ := fun n =>
    R₀.sum_mem fun β _ => R₀.mul_mem (R₀.prod_mem fun j _ => R₀.pow_mem (hW.1 j) _) (R₀.pow_mem (hP _ _) _)
  have hbU := (not_congr (hU _ _ hbR)).1 hsum2.2
  push Not at hbU
  have hcoef : ∀ γ, ∀ m ∈ Finset.range N, (P γ).coeff m ∈ Desingularization.LogRegularModels.nonUnits R₀ := by
    intro γ m hm
    have hn : p * m + (γ 0 : ℕ) ∈ Finset.range (p * N) := by
      rw [Finset.mem_range] at hm ⊢
      have := (γ 0).2
      nlinarith
    have := hW.2.2 (fun β => c' (p * m + (γ 0 : ℕ)) β) (fun β => hP _ _) ⟨hbR _, hbU _ hn⟩ (Fin.tail γ)
    rwa [hc'] at this
  intro γ
  have hn'N : n' γ ∈ Desingularization.LogRegularModels.nonUnits S := by
    rw [hn'sum γ]
    exact sum_map_mul_pow_mem_nonUnits hb i R₀ S ν hlocS hmap hν hU _ _ (hcoef γ)
  have hcE : c γ * E ∈ Desingularization.LogRegularModels.nonUnits S := by
    have : c γ * E = (c γ * E - n' γ) + n' γ := by ring
    rw [this]; exact HomogeneousLogCoords.add_mem_nonUnits hb hlocS (hcl γ) hn'N
  have : c γ = E⁻¹ * (c γ * E) := by field_simp [hEU.2.1]
  rw [this]
  exact HomogeneousLogCoords.mul_mem_nonUnits hb hlocS hEU.2.2 hcE

include hb hlocS hmap hν hU hgen hW in
theorem isResidueFieldPBasis_cons : IsResidueFieldPBasis p S (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') := by
  refine ⟨fun j => ?_, fun f hf => exists_sub_sum_mul_pow_mem_nonUnits p hb i R₀ S ν W hlocS hmap hν hU hgen hW f hf,
    fun c hc hs => mem_nonUnits_of_sum_mul_pow_mem_nonUnits p hb i R₀ S ν W hlocS hmap hν hU hgen hW c hc hs⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using hν.1
  · simpa using map_mem i R₀ S hmap (hW.1 j)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing IsLocalRing
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPBasis_residue_of_isResidueFieldPBasis (p : ℕ) [hp : Fact p.Prime] [CharP K p] (R : Subalgebra k K) [IsLocalRing R] {d : ℕ}
    (W : Fin d → K) (hW : IsResidueFieldPBasis p R W) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun j => residue R ⟨W j, hW.1 j⟩) := by
  have : CharP R p := (algebraMap R K).charP (fun _ _ h => Subtype.ext h) p
  set w : Fin d → R := fun j => ⟨W j, hW.1 j⟩ with hw
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨c, hcR, hc⟩ := hW.2.1 x x.2
  set cc : (Fin d → Fin p) → R := fun β => ⟨c β, hcR β⟩ with hcc
  have hx : residue R x = ∑ β, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun j => residue R (w j)) β * residue R (cc β) ^ p := by
    have e : (x : K) - ∑ β, (∏ j, W j ^ (β j : ℕ)) * c β ^ p =
        ((x - ∑ β, (∏ j, w j ^ (β j : ℕ)) * cc β ^ p : R) : K) := by
      push_cast; rfl
    rw [e, RegularPointGood.coe_mem_nonUnits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hc
    rw [hc, map_sum]
    simp only [map_mul, map_prod, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
  refine ⟨fun β => residue R (cc β), hx, fun a ha => ?_⟩
  choose A hA using fun β => residue_surjective (a β)
  set z : R := ∑ β, (∏ j, w j ^ (β j : ℕ)) * (A β - cc β) ^ p with hz
  have hz0 : residue R z = 0 := by
    have : residue R z = ∑ β, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun j => residue R (w j)) β * a β ^ p -
        ∑ β, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun j => residue R (w j)) β * residue R (cc β) ^ p := by
      rw [hz, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [sub_pow_char, map_mul, map_sub, map_pow, map_pow, hA, map_prod]
      simp only [map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
      ring
    rw [this, ← ha, ← hx, sub_self]
  rw [residue_eq_zero_iff, ← RegularPointGood.coe_mem_nonUnits_iff] at hz0
  have hzK : (z : K) = ∑ β, (∏ j, W j ^ (β j : ℕ)) * ((A β : K) - c β) ^ p := by
    rw [hz]; push_cast; rfl
  rw [hzK] at hz0
  funext β
  have h2 := hW.2.2 (fun β => (A β : K) - c β) (fun β => R.sub_mem (A β).2 (hcR β)) hz0 β
  have e4 : ((A β - cc β : R) : K) = (A β : K) - c β := rfl
  rw [← e4, RegularPointGood.coe_mem_nonUnits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero, hA] at h2
  exact h2
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem card_eq_of_isResidueFieldPBasis (p : ℕ) [hp : Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (hb : LocalizationAxioms k) (R : Subalgebra k K)
    (hR : IsPoint R) {d d' : ℕ} (W : Fin d → K) (W' : Fin d' → K) (hW : IsResidueFieldPBasis p R W)
    (hW' : IsResidueFieldPBasis p R W') : d = d' := by
  obtain ⟨A, hA, hRA⟩ := hR
  haveI : IsLocalRing R := hb.loc_iff.1 (hb.spec_iff.1 hRA).1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  haveI : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField R)).injective p
  have hFR := RegularPointGood.isFrobeniusFinite_of_isPoint p R ⟨A, hA, hRA⟩
  have hFk := RegularPointGood.isFrobeniusFinite_residueField p R hFR
  exact (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p (ResidueField R) hFk).2 d d' ⟨_, isPBasis_residue_of_isResidueFieldPBasis p R W hW⟩
    ⟨_, isPBasis_residue_of_isResidueFieldPBasis p R W' hW'⟩

theorem isFrobeniusFinite_of_ringEquiv (p : ℕ) {A B : Type u} [CommRing A] [CommRing B] [ExpChar A p] [ExpChar B p]
    (e : A ≃+* B) (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p A) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p B := by
  unfold Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite at *
  have hc : frobenius B p = e.toRingHom.comp ((frobenius A p).comp e.symm.toRingHom) := by
    ext x; simp [frobenius_def]
  rw [hc]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

theorem isPoint_top_of_isAffineChart (A : Subalgebra k K) (hA : Desingularization.LogRegularModels.IsAffineChart A) : IsPoint (⊤ : Subalgebra k K) := by
  refine ⟨A, hA, ⊥, Ideal.isPrime_bot, (eq_top_iff.2 fun x _ => ?_).symm⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  rw [div_eq_mul_inv]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩))
  rw [Ideal.mem_bot]
  intro h
  exact hb0 (congrArg Subtype.val h)

theorem isFrobeniusFinite_of_isAffineChart (p : ℕ) [hp : Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (A : Subalgebra k K)
    (hA : Desingularization.LogRegularModels.IsAffineChart A) : haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p K := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP (⊤ : Subalgebra k K) p :=
    charP_of_injective_algebraMap (algebraMap k (⊤ : Subalgebra k K)).injective p
  exact isFrobeniusFinite_of_ringEquiv p (Subalgebra.topEquiv (R := k) (A := K)).toRingEquiv
    (RegularPointGood.isFrobeniusFinite_of_isPoint p ⊤ (isPoint_top_of_isAffineChart A hA))

theorem transcendental_of_transcendental_fieldRange (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ) :
    letI : Algebra K K' := i.toRingHom.toAlgebra
    Transcendental K μ := by
  letI : Algebra K K' := i.toRingHom.toAlgebra
  rintro ⟨P, hP0, hP⟩
  apply ht
  let f : K →+* i.fieldRange := (i : K →+* K').codRestrict i.fieldRange.toSubfield (fun x => ⟨x, rfl⟩)
  have hf : Function.Injective f := fun a b h => i.toRingHom.injective (congrArg Subtype.val h)
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hP
  exact hP

theorem adjoin_singleton_eq_top (i : K →ₐ[k] K') (μ : K') (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) :
    letI : Algebra K K' := i.toRingHom.toAlgebra
    IntermediateField.adjoin K ({μ} : Set K') = ⊤ := by
  letI : Algebra K K' := i.toRingHom.toAlgebra
  haveI : IsScalarTower k K K' := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ {μ}) := by rw [htop]; trivial
  have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤
      (IntermediateField.adjoin K ({μ} : Set K')).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | hy)
    · exact IntermediateField.algebraMap_mem _ z
    · rw [Set.mem_singleton_iff.1 hy]; exact IntermediateField.mem_adjoin_simple_self K μ
  exact hle hx

theorem hasPDegree_of_hasPDegree_succ_of_transcendental (p : ℕ) [hp : Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (i : K →ₐ[k] K') (μ : K')
    (ht : Transcendental i.fieldRange μ) (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (A : Subalgebra k K) (hA : Desingularization.LogRegularModels.IsAffineChart A) (n : ℕ) (h : HasPDegree (ringExpChar K') K' (n + 1)) :
    HasPDegree (ringExpChar K) K n := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP K' p := charP_of_injective_algebraMap (algebraMap k K').injective p
  letI : Algebra K K' := i.toRingHom.toAlgebra
  rw [ringExpChar.eq K p]
  rw [ringExpChar.eq K' p] at h
  obtain ⟨m, hm⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p K (isFrobeniusFinite_of_isAffineChart p A hA)).1
  have h1 := Desingularization.LogResolution.PBasisDegree.PDegree.hasPDegree_adjoin_transcendental p μ (transcendental_of_transcendental_fieldRange i μ ht) m hm
  have htop' := adjoin_singleton_eq_top i μ htop
  haveI : CharP (IntermediateField.adjoin K ({μ} : Set K')) p :=
    charP_of_injective_algebraMap (algebraMap K (IntermediateField.adjoin K ({μ} : Set K'))).injective p
  obtain ⟨t, ht1⟩ := h1
  let e : IntermediateField.adjoin K ({μ} : Set K') ≃+* K' :=
    ((IntermediateField.equivOfEq htop').trans IntermediateField.topEquiv).toRingEquiv
  have h2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K' (m + 1) := ⟨_, RegularPointGood.isPBasis_map_ringEquiv p e t ht1⟩
  have hFK' := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p K' (m + 1) h2
  have h3 := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p K' hFK').2 (m + 1) (n + 1) h2 h
  have hmn : m = n := by omega
  rw [← hmn]
  exact hm
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
