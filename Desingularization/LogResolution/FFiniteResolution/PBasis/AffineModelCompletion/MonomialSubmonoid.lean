module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.MonomialDenominator
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions

@[expose] public section

section PBasisSpanAdjoin

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {k : Type u} [Field k] [Algebra k Ω]

def MemPBasisSpan (p : ℕ) (X : Set Ω) {N : ℕ} (τ : Fin N → Ω) (y : Ω) : Prop :=
  ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ X) ∧ y = ∑ I, pMonomial p τ I * c I ^ p

theorem memPBasisSpan_zero (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) : MemPBasisSpan p (X : Set Ω) τ 0 :=
  ⟨fun _ => 0, fun _ => X.zero_mem, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem memPBasisSpan_add (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) {y y' : Ω} (h : MemPBasisSpan p (X : Set Ω) τ y)
    (h' : MemPBasisSpan p (X : Set Ω) τ y') : MemPBasisSpan p (X : Set Ω) τ (y + y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨c + c', fun I => X.add_mem (hc I) (hc' I), ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem memPBasisSpan_sum (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, MemPBasisSpan p (X : Set Ω) τ (f i)) : MemPBasisSpan p (X : Set Ω) τ (∑ i ∈ s, f i) :=
  Finset.sum_induction f (MemPBasisSpan p (X : Set Ω) τ) (fun _ _ => memPBasisSpan_add X τ) (memPBasisSpan_zero X τ) h

theorem memPBasisSpan_mul_pow (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) {y z : Ω} (h : MemPBasisSpan p (X : Set Ω) τ y)
    (hz : z ∈ X) : MemPBasisSpan p (X : Set Ω) τ (y * z ^ p) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun I => c I * z, fun I => X.mul_mem (hc I) hz, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring

theorem pMonomial_conductor_mul_sup_adjoin_singleton (A : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) (J : Ω)
    (hJ : ∀ a ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A) ∧ J ^ p * a = ∑ I, pMonomial p τ I * c I ^ p)
    (q e : Ω) (he : e ∈ A) (heq : e * q ∈ A) :
    ∀ f ∈ A ⊔ Algebra.adjoin k ({q} : Set Ω), ∃ c : (Fin N → Fin p) → Ω,
      (∀ I, c I ∈ A ⊔ Algebra.adjoin k ({q} : Set Ω)) ∧ (J * e) ^ p * f = ∑ I, pMonomial p τ I * c I ^ p := by
  intro f hf
  set X := A ⊔ Algebra.adjoin k ({q} : Set Ω) with hX
  let P : Subalgebra k Ω :=
    { carrier := Set.range (fun P : Polynomial A => Polynomial.aeval q P)
      mul_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩; exact ⟨P * P', map_mul _ _ _⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩; exact ⟨P + P', map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap k A c), by simp⟩ }
  have hXP : X ≤ P := by
    refine sup_le ?_ ?_
    · intro a ha; exact ⟨Polynomial.C ⟨a, ha⟩, by simp⟩
    · rw [Algebra.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨Polynomial.X, by simp⟩
  obtain ⟨P0, rfl⟩ := hXP hf
  have hqX : q ∈ X := (le_sup_right : Algebra.adjoin k _ ≤ X) (Algebra.subset_adjoin rfl)
  show MemPBasisSpan p (X : Set Ω) τ ((J * e) ^ p * Polynomial.aeval q P0)
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  apply memPBasisSpan_sum
  intro i _
  have ha : ((P0.coeff i : A) : Ω) ∈ A := (P0.coeff i).2
  have hr : i % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
  have h1 : e ^ p = e ^ (p - i % p) * e ^ (i % p) := by rw [← pow_add, Nat.sub_add_cancel hr]
  have h2 : q ^ i = q ^ (i % p) * (q ^ (i / p)) ^ p := by
    rw [← pow_mul, ← pow_add, mul_comm (i / p) p, Nat.mod_add_div]
  have key : (J * e) ^ p * (P0.coeff i • q ^ i) =
      J ^ p * (e ^ (p - i % p) * (e * q) ^ (i % p) * ((P0.coeff i : A) : Ω)) * (q ^ (i / p)) ^ p := by
    rw [Subalgebra.smul_def, smul_eq_mul, h2, mul_pow, h1, mul_pow]
    ring
  rw [key]
  obtain ⟨c, hc, hce⟩ := hJ _ (A.mul_mem (A.mul_mem (A.pow_mem he _) (A.pow_mem heq _)) ha)
  exact memPBasisSpan_mul_pow X τ ⟨c, fun I => (le_sup_left : A ≤ X) (hc I), hce⟩ (X.pow_mem hqX _)

theorem exists_pMonomial_conductor_sup_adjoin (A : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) (_hτ : ∀ i, τ i ∈ A) (j : Ω)
    (hj : ∀ a ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A) ∧ j ^ p * a = ∑ I, pMonomial p τ I * c I ^ p)
    (Q : Finset Ω) (e : Ω → Ω) (he : ∀ q ∈ Q, e q ∈ A ∧ e q * q ∈ A) :
    ∃ J ∈ Submonoid.closure (insert j (e '' (Q : Set Ω))), ∀ f ∈ A ⊔ Algebra.adjoin k (Q : Set Ω),
      ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A ⊔ Algebra.adjoin k (Q : Set Ω)) ∧
        J ^ p * f = ∑ I, pMonomial p τ I * c I ^ p := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨j, Submonoid.subset_closure (Set.mem_insert _ _), ?_⟩
    intro f hf
    simp only [Finset.coe_empty, Algebra.adjoin_empty, sup_bot_eq] at hf ⊢
    exact hj f hf
  | insert q Q hq ih =>
    obtain ⟨J, hJm, hJ⟩ := ih (fun q' hq' => he q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨he1, he2⟩ := he q (Finset.mem_insert_self q Q)
    have hXeq : A ⊔ Algebra.adjoin k ((insert q Q : Finset Ω) : Set Ω) =
        (A ⊔ Algebra.adjoin k (Q : Set Ω)) ⊔ Algebra.adjoin k ({q} : Set Ω) := by
      rw [Finset.coe_insert, Set.insert_eq, Algebra.adjoin_union, sup_comm (Algebra.adjoin k {q}), sup_assoc]
    refine ⟨J * e q, Submonoid.mul_mem _ (Submonoid.closure_mono ?_ hJm) (Submonoid.subset_closure ?_), ?_⟩
    · refine Set.insert_subset_insert (Set.image_mono ?_)
      intro z hz; exact Finset.mem_insert_of_mem hz
    · exact Set.mem_insert_of_mem _ ⟨q, Finset.mem_insert_self q Q, rfl⟩
    · rw [hXeq]
      exact pMonomial_conductor_mul_sup_adjoin_singleton (A ⊔ Algebra.adjoin k (Q : Set Ω)) τ J hJ q (e q)
        ((le_sup_left : A ≤ _) he1) ((le_sup_left : A ≤ _) he2)

theorem exists_pow_prod_mul_mem_of_mem_sup_adjoin (A : Subalgebra k Ω) (Q : Finset Ω) (e : Ω → Ω) (he : ∀ q ∈ Q, e q ∈ A ∧ e q * q ∈ A) :
    ∀ f ∈ A ⊔ Algebra.adjoin k (Q : Set Ω), ∃ n : ℕ, (∏ q ∈ Q, e q) ^ n * f ∈ A := by
  classical
  set E := ∏ q ∈ Q, e q with hE
  have hEA : E ∈ A := A.prod_mem fun q hq => (he q hq).1
  let T : Subalgebra k Ω :=
    { carrier := {f | ∃ n : ℕ, E ^ n * f ∈ A}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : E ^ (n + m) * (a * b) = (E ^ n * a) * (E ^ m * b) := by rw [pow_add]; ring
        rw [this]; exact A.mul_mem hn hm
      one_mem' := ⟨0, by simp [A.one_mem]⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : E ^ (n + m) * (a + b) = E ^ m * (E ^ n * a) + E ^ n * (E ^ m * b) := by rw [pow_add]; ring
        rw [this]; exact A.add_mem (A.mul_mem (A.pow_mem hEA _) hn) (A.mul_mem (A.pow_mem hEA _) hm)
      zero_mem' := ⟨0, by simp [A.zero_mem]⟩
      algebraMap_mem' := fun c => ⟨0, by simp [A.algebraMap_mem c]⟩ }
  have hle : A ⊔ Algebra.adjoin k (Q : Set Ω) ≤ T := by
    refine sup_le (fun a ha => ⟨0, by simpa using ha⟩) ?_
    rw [Algebra.adjoin_le_iff]
    intro q hq
    refine ⟨1, ?_⟩
    have : E ^ 1 * q = (∏ q' ∈ Q.erase q, e q') * (e q * q) := by
      rw [pow_one, hE, ← Finset.prod_erase_mul Q e hq]; ring
    rw [this]
    exact A.mul_mem (A.prod_mem fun q' hq' => (he q' (Finset.mem_of_mem_erase hq')).1) (he q hq).2
  exact fun f hf => hle hf

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end PBasisSpanAdjoin

section FullSupport

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem prod_zpow_eq_zpow_sum {ι : Type*} {y : ℝ≥0} (hy : y ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ j ∈ s, y ^ e j = y ^ (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hy]

theorem hasFullSupport : HasFullSupport.{u} := by
  intro Ω _ w r x z g a hx hz hg hza i
  classical
  by_contra hcon
  push Not at hcon
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of a
  have hdet : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i (fun j => hcon j)
  obtain ⟨c, hc0, hcA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hc0
  apply hz.2 c
  have hx0 : ∀ i', w (x i') ≠ 0 := fun i' => (map_ne_zero w).mpr (hx.1 i')
  have hz' : ∀ j, w (z j) = ∏ i', w (x i') ^ a j i' := by
    intro j
    rw [hza j, map_mul, hg j, one_mul, map_prod]
    simp_rw [map_zpow₀]
  simp_rw [hz', ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro i' _
  rw [prod_zpow_eq_zpow_sum (hx0 i')]
  have h1 : (∑ j, a j i' * c j) = Matrix.vecMul c A i' := by
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, hcA, Pi.zero_apply, zpow_zero]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end FullSupport

section LaurentMonomialUnits

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {k : Type u} [Field k] [Algebra k Ω] (S : Subalgebra k Ω)
  {r : ℕ} (x : Fin r → S)

theorem isUnitMulLaurentMonomial_of_inv_mem {g : Ω} (hg : g ∈ S) (hg0 : g ≠ 0) (hginv : g⁻¹ ∈ S) :
    IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) g :=
  ⟨g, hg, hg0, hginv, fun _ => 0, by simp⟩

theorem valuation_eq_one_of_inv_mem (hS1 : ∀ s : S, w (s : Ω) ≤ 1) {g : Ω} (hg : g ∈ S) (hg0 : g ≠ 0) (hginv : g⁻¹ ∈ S) :
    w g = 1 := by
  have h1 : w g ≤ 1 := hS1 ⟨g, hg⟩
  have h2 : w g⁻¹ ≤ 1 := hS1 ⟨g⁻¹, hginv⟩
  rw [map_inv₀] at h2
  have hpos : 0 < w g := pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hg0)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

theorem prod_zpow_single {M : Type*} [CommGroupWithZero M] (y : Fin r → M) (i : Fin r) :
    ∏ j, y j ^ ((Pi.single i 1 : Fin r → ℤ) j) = y i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

theorem not_associated_of_ne (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1) {i k : Fin r} (hik : k ≠ i)
    {t : S} (ht : IsUnit t) (he : x k = x i * t) : False := by
  obtain ⟨u, rfl⟩ := ht
  have hu1 : w ((u : S) : Ω) = 1 := by
    have hinv : ((u : S) : Ω)⁻¹ = (((u⁻¹ : Sˣ) : S) : Ω) := by
      have h : ((u : S) : Ω) * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      exact (eq_inv_of_mul_eq_one_right h).symm
    have hu0 : ((u : S) : Ω) ≠ 0 := by
      intro h0
      have : ((u : S) : Ω) * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      rw [h0, zero_mul] at this; exact zero_ne_one this
    exact valuation_eq_one_of_inv_mem w S hS1 (u : S).2 hu0 (hinv ▸ ((u⁻¹ : Sˣ) : S).2)
  have hw : w (x k : Ω) = w (x i : Ω) := by
    rw [he, Subalgebra.coe_mul, map_mul, hu1, mul_one]
  have hxi : w (x i : Ω) ≠ 0 := (map_ne_zero w).mpr (hv.1 i)
  have := hv.2 ((Pi.single k 1 : Fin r → ℤ) - (Pi.single i 1 : Fin r → ℤ)) (by
    simp_rw [Pi.sub_apply]
    have e : ∀ j, w (x j : Ω) ^ ((Pi.single k 1 : Fin r → ℤ) j - (Pi.single i 1 : Fin r → ℤ) j) =
        w (x j : Ω) ^ ((Pi.single k 1 : Fin r → ℤ) j) / w (x j : Ω) ^ ((Pi.single i 1 : Fin r → ℤ) j) := fun j => by
      have h0 : w (x j : Ω) ≠ 0 := (map_ne_zero w).mpr (hv.1 j)
      exact zpow_sub₀ h0 ((Pi.single k 1 : Fin r → ℤ) j) ((Pi.single i 1 : Fin r → ℤ) j)
    simp_rw [e, Finset.prod_div_distrib, prod_zpow_single (fun j => w (x j : Ω)), hw]
    exact div_self hxi)
  have h2 := congrFun this k
  simp [hik] at h2

theorem nonneg_of_mul_prod_zpow_mem (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    {g : Ω} (hg : g ∈ S) (hg0 : g ≠ 0) (hginv : g⁻¹ ∈ S) (a : Fin r → ℤ) (hmem : g * ∏ i, (x i : Ω) ^ a i ∈ S) :
    ∀ i, 0 ≤ a i := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨i, hi⟩ := hneg
  have hx0 : ∀ j, (x j : Ω) ≠ 0 := hv.1
  set ap : Fin r → ℕ := fun j => (a j).toNat
  set am : Fin r → ℕ := fun j => (-a j).toNat
  have hsplit : ∀ j, a j + (am j : ℤ) = (ap j : ℤ) := by
    intro j; simp only [ap, am]; omega
  let s : S := ⟨g * ∏ j, (x j : Ω) ^ a j, hmem⟩
  let gS : S := ⟨g, hg⟩
  have heq : s * ∏ j, x j ^ am j = gS * ∏ j, x j ^ ap j := by
    apply Subtype.ext
    simp only [s, gS, Subalgebra.coe_mul]
    push_cast
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 j), hsplit j]
  have hdvd : x i ∣ gS * ∏ j, x j ^ ap j := by
    rw [← heq]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    apply dvd_pow_self
    simp only [am]; omega
  have hgu : IsUnit gS := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨g⁻¹, hginv⟩, ?_⟩
    apply Subtype.ext
    simp [gS, hg0]
  rcases (hx i).dvd_or_dvd hdvd with h1 | h1
  · exact (hx i).not_isUnit (isUnit_of_dvd_unit h1 hgu)
  · obtain ⟨k, -, hk⟩ := (Prime.dvd_finsetProd_iff (hx i) _).mp h1
    have hk0 : ap k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk
      exact (hx i).not_isUnit (isUnit_of_dvd_one hk)
    have hki : k ≠ i := by
      rintro rfl; apply hk0; simp only [ap]; omega
    obtain ⟨t, ht⟩ := (hx i).dvd_of_dvd_pow hk
    rcases (hx k).irreducible.isUnit_or_isUnit ht with h2 | h2
    · exact (hx i).not_isUnit h2
    · exact not_associated_of_ne w S x hv hS1 hki h2 ht

theorem mul_prod_zpow_mem_of_nonneg {g : Ω} (hg : g ∈ S) (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) :
    g * ∏ i, (x i : Ω) ^ b i ∈ S := by
  apply S.mul_mem hg
  apply S.prod_mem
  intro i _
  rw [← Int.toNat_of_nonneg (hb i), zpow_natCast]
  exact S.pow_mem (x i).2 _

theorem exists_eq_mul_prod_pow_of_isUnitMulLaurentMonomial (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    {h : Ω} (hh : h ∈ S) (hm : IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) h) :
    ∃ g ∈ S, w g = 1 ∧ g⁻¹ ∈ S ∧ ∃ a : Fin r → ℕ, h = g * ∏ i, (x i : Ω) ^ a i := by
  obtain ⟨g, hg, hg0, hginv, a, rfl⟩ := hm
  have hnn := nonneg_of_mul_prod_zpow_mem w S x hx hv hS1 hg hg0 hginv a hh
  refine ⟨g, hg, valuation_eq_one_of_inv_mem w S hS1 hg hg0 hginv, hginv, fun i => (a i).toNat, ?_⟩
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, Int.toNat_of_nonneg (hnn i)]

theorem prod_div_mem_of_multiplicativelyIndependentValues (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    (z : Fin r → Ω) (hz : Desingularization.MultiplicativelyIndependentValues w z) (hzS : ∀ j, z j ∈ S)
    (hzm : ∀ j, IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) (z j)) : ∀ i, (∏ j, z j) / (x i : Ω) ∈ S := by
  classical
  choose g hg hg0 hginv a ha using hzm
  have hnn : ∀ j, ∀ i, 0 ≤ a j i := fun j => nonneg_of_mul_prod_zpow_mem w S x hx hv hS1 (hg j) (hg0 j) (hginv j) (a j) (ha j ▸ hzS j)
  have hw1 : ∀ j, w (g j) = 1 := fun j => valuation_eq_one_of_inv_mem w S hS1 (hg j) (hg0 j) (hginv j)
  intro i
  obtain ⟨j0, hj0⟩ := hasFullSupport.{u} Ω w (fun i => (x i : Ω)) z g a hv hz hw1 ha i
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j0), mul_div_right_comm]
  apply S.mul_mem _ (S.prod_mem (fun j _ => hzS j))
  have hx0 : ∀ k, (x k : Ω) ≠ 0 := hv.1
  have e : z j0 / (x i : Ω) = g j0 * ∏ k, (x k : Ω) ^ (a j0 - (Pi.single i 1 : Fin r → ℤ)) k := by
    rw [ha j0, mul_div_assoc]
    congr 1
    simp_rw [Pi.sub_apply, zpow_sub₀ (hx0 _), Finset.prod_div_distrib,
      prod_zpow_single (fun k => (x k : Ω))]
  rw [e]
  apply mul_prod_zpow_mem_of_nonneg S x (hg j0)
  intro k
  simp only [Pi.sub_apply, Pi.single_apply]
  split_ifs with hk
  · subst hk; have := hnn j0 k; omega
  · simpa using hnn j0 k

theorem exists_pow_div_mem_of_isUnitMulLaurentMonomial (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    {ζ β : Ω} (hζ : ζ ∈ S) (hdiv : ∀ i, ζ / (x i : Ω) ∈ S) (hβ : β ∈ S)
    (hβm : IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) β) : ∃ n : ℕ, ζ ^ n / β ∈ S := by
  obtain ⟨g, hg, hg1, hginv, a, rfl⟩ := exists_eq_mul_prod_pow_of_isUnitMulLaurentMonomial w S x hx hv hS1 hβ hβm
  refine ⟨∑ i, a i, ?_⟩
  have hx0 : ∀ k, (x k : Ω) ≠ 0 := hv.1
  have e : ζ ^ (∑ i, a i) / (g * ∏ i, (x i : Ω) ^ a i) = g⁻¹ * ∏ i, (ζ / (x i : Ω)) ^ a i := by
    rw [← Finset.prod_pow_eq_pow_sum, div_mul_eq_div_div_swap, div_eq_mul_inv _ g, mul_comm]
    congr 1
    rw [← Finset.prod_div_distrib]
    simp_rw [div_pow]
  rw [e]
  exact S.mul_mem hginv (S.prod_mem (fun i _ => S.pow_mem (hdiv i) _))

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end LaurentMonomialUnits

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_of_isAffineModel {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k Ω} {A : Subalgebra k Ω}
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) {f : Ω} (hf : f ∈ A) : f ∈ L :=
  (hA.2.2 f).2 ⟨f, hf, 1, A.one_mem, by simp⟩

theorem valuation_le_one_of_mem_centerLocalization_of_le_one {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) (hA : ∀ f ∈ A, w f ≤ 1) :
    ∀ f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A, w f ≤ 1 := by
  rintro f ⟨g, hg, h, hh, hw, rfl⟩
  rw [map_div₀, hw, div_one]
  exact hA g hg

theorem mem_valuationClosure_of_forall_eq_add_pow_mul {X Y : Set Ω} (hY : ∀ y ∈ Y, w y ≤ 1) {ζ a : Ω} (hζ : w ζ < 1)
    (h : ∀ n : ℕ, ∃ c ∈ X, ∃ d ∈ valuationClosure w Y, a = c + ζ ^ n * d) : a ∈ valuationClosure w X := by
  apply mem_valuationClosure_of_forall_pow_approx w hζ
  intro n
  obtain ⟨c, hc, d, hd, rfl⟩ := h n
  refine ⟨c, hc, ?_⟩
  rw [add_sub_cancel_left, map_mul, map_pow]
  exact mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_valuationClosure_of_le_one w hY hd)

theorem inv_mem_map_of_valuation_eq_one {κ : Subfield Ω} (L : IntermediateField κ Ω) (R : Subalgebra κ L) [IsLocalRing R]
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔ Desingularization.restrict w L x < 1) :
    ∀ a ∈ R.map L.val, w a = 1 → a⁻¹ ∈ R.map L.val := by
  intro a ha h1
  obtain ⟨r, hr, hra⟩ := ha
  have hn : (⟨r, hr⟩ : R) ∉ maximalIdeal R := by
    rw [hmax]
    simp only [not_lt]
    show 1 ≤ w (r : Ω)
    have : (r : Ω) = a := hra
    rw [this, h1]
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hn
  have hmul : ((((u : R) : L) : Ω)) * ((((u⁻¹ : Rˣ) : R) : L) : Ω) = 1 := by
    have h0 : ((u : R) * ((u⁻¹ : Rˣ) : R)) = 1 := Units.mul_inv u
    have h2 := congrArg (fun t : R => ((t : L) : Ω)) h0
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using h2
  have hu' : (((u : R) : L) : Ω) = a := by
    rw [hu]
    exact hra
  rw [hu'] at hmul
  rw [← eq_inv_of_mul_eq_one_right hmul]
  exact ⟨(((u⁻¹ : Rˣ) : R) : L), (((u⁻¹ : Rˣ) : R)).2, rfl⟩

end

section
variable {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {r : ℕ} (X : Fin r → Ω)

def monomialSubmonoid (hX : ∀ i, X i ≠ 0) : Submonoid Ω where
  carrier := {b | b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X b}
  mul_mem' := fun ha hb => ⟨mul_ne_zero ha.1 hb.1, isUnitMulLaurentMonomial_mul S X hX ha.2 hb.2⟩
  one_mem' := ⟨one_ne_zero, isUnitMulLaurentMonomial_one S X⟩

theorem isUnitMulLaurentMonomial_of_mem_submonoidClosure (hX : ∀ i, X i ≠ 0) {T : Set Ω} (hT : ∀ t ∈ T, t ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X t) {J : Ω}
    (hJ : J ∈ Submonoid.closure T) : J ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X J :=
  (Submonoid.closure_le (S := monomialSubmonoid S X hX)).2 hT hJ

theorem mem_of_mem_submonoidClosure {k' : Type u} [Field k'] [Algebra k' Ω] (P : Subalgebra k' Ω) {T : Set Ω} (hT : T ⊆ P) {J : Ω}
    (hJ : J ∈ Submonoid.closure T) : J ∈ P :=
  (Submonoid.closure_le (S := P.toSubmonoid)).2 hT hJ

theorem isUnitMulLaurentMonomial_prod (hX : ∀ i, X i ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X (f i)) : (∏ i ∈ s, f i) ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X (∏ i ∈ s, f i) :=
  (monomialSubmonoid S X hX).prod_mem hf

def HasMonomialDenominators (baseRing : Set Ω) (P : Set Ω) : Prop :=
  ∀ f ∈ P, ∃ b ∈ baseRing, b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X b ∧ f * b ∈ baseRing

theorem hasMonomialDenominators_sup_adjoin (hX : ∀ i, X i ≠ 0) {k' : Type u} [Field k'] [Algebra k' Ω] (baseRing : Subalgebra k' Ω)
    {k : Type u} [Field k] [Algebra k Ω] (P : Subalgebra k Ω) (hP : HasMonomialDenominators S X baseRing P) (Q : Finset Ω) (e : Ω → Ω)
    (he : ∀ q ∈ Q, e q ∈ P ∧ e q * q ∈ P ∧ e q ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X (e q)) :
    HasMonomialDenominators S X baseRing (P ⊔ Algebra.adjoin k (Q : Set Ω) : Subalgebra k Ω) := by
  intro f hf
  obtain ⟨n, hn⟩ := exists_pow_prod_mul_mem_of_mem_sup_adjoin P Q e (fun q hq => ⟨(he q hq).1, (he q hq).2.1⟩) f hf
  have hE := isUnitMulLaurentMonomial_prod S X hX Q e (fun q hq => ⟨(he q hq).2.2.1, (he q hq).2.2.2⟩)
  have hEn : (∏ q ∈ Q, e q) ^ n ∈ P := P.pow_mem (P.prod_mem fun q hq => (he q hq).1) n
  obtain ⟨b₁, hb₁, hb₁0, hb₁m, hfb₁⟩ := hP _ hn
  obtain ⟨b₂, hb₂, hb₂0, hb₂m, hEb₂⟩ := hP _ hEn
  refine ⟨(∏ q ∈ Q, e q) ^ n * b₂ * b₁, baseRing.mul_mem hEb₂ hb₁, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hE.1) hb₂0) hb₁0
  · exact isUnitMulLaurentMonomial_mul S X hX (isUnitMulLaurentMonomial_mul S X hX (isUnitMulLaurentMonomial_pow S X hX hE.2 n) hb₂m) hb₁m
  · have : f * ((∏ q ∈ Q, e q) ^ n * b₂ * b₁) = ((∏ q ∈ Q, e q) ^ n * f * b₁) * b₂ := by ring
    rw [this]
    exact baseRing.mul_mem hfb₁ hb₂

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
