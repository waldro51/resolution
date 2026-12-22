module

public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
public import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesSeparable
public import Desingularization.LogResolution.AbhyankarInequality.IntegralSeparableSup
public import Desingularization.LogResolution.AbhyankarInequality.RootCoefficientBounds

@[expose] public section

section PrimeToPRootsOfTerms

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def separableClosureRestrictScalars (κ₀ : IntermediateField k Ω) : IntermediateField k Ω :=
  (separableClosure κ₀ Ω).restrictScalars k

theorem mem_separableClosureRestrictScalars_iff {κ₀ : IntermediateField k Ω} {a : Ω} : a ∈ separableClosureRestrictScalars κ₀ ↔ IsSeparable κ₀ a := by
  unfold separableClosureRestrictScalars
  rw [mem_restrictScalars, mem_separableClosure_iff]

theorem le_separableClosureRestrictScalars (κ₀ : IntermediateField k Ω) : κ₀ ≤ separableClosureRestrictScalars κ₀ := fun a ha =>
  mem_separableClosureRestrictScalars_iff.2 (HenselizationField.isSeparable_of_mem κ₀ ha)

theorem mem_separableClosureRestrictScalars_of_isSeparable {κ₀ : IntermediateField k Ω} {a : Ω} (h : IsSeparable (separableClosureRestrictScalars κ₀) a) : a ∈ separableClosureRestrictScalars κ₀ := by
  have h' : IsSeparable (separableClosure κ₀ Ω) a := h
  exact mem_separableClosureRestrictScalars_iff.2 (IsSeparable.of_algebra_isSeparable_of_isSeparable (F := κ₀) h')

variable {w : Valuation Ω ℝ≥0}

theorem valuation_eq_one_of_mem_separableClosureRestrictScalars {κ₀ : IntermediateField k Ω} (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) :
    ∀ c ∈ separableClosureRestrictScalars κ₀, c ≠ 0 → w c = 1 := fun c hc hc0 =>
  IsometricConjugates.eq_one_of_isIntegral hκ₀ (mem_separableClosureRestrictScalars_iff.1 hc).isIntegral hc0

theorem prod_zpow_ne_zero {r : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) (a : Fin r → ℤ) :
    ∏ i, x i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)

theorem valuation_prod_zpow {r : ℕ} (x : Fin r → Ω) (a : Fin r → ℤ) :
    w (∏ i, x i ^ a i) = ∏ i, w (x i) ^ a i := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ w _ _

theorem eq_zero_of_valuation_mul_prod_zpow_eq_one {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) {c : Ω} (hc : w c = 1)
    {a : Fin r → ℤ} (h : w (c * ∏ i, x i ^ a i) = 1) : a = 0 := by
  rw [map_mul, hc, one_mul, valuation_prod_zpow] at h
  exact hx.2 a h

def primeToPRootsOfTerms (κ₀ : IntermediateField k Ω) (p : ℕ) {r : ℕ} (x : Fin r → Ω) : Set Ω :=
  {t | ∃ N : ℕ, ¬ p ∣ N ∧ ∃ c ∈ separableClosureRestrictScalars κ₀, c ≠ 0 ∧ ∃ a : Fin r → ℤ, t ^ N = c * ∏ i, x i ^ a i}

variable {κ₀ : IntermediateField k Ω} {p : ℕ} {r : ℕ} {x : Fin r → Ω}

theorem mem_primeToPRootsOfTerms_of_mem_separableClosure {c : Ω} (hp : p ≠ 1) (hc : c ∈ separableClosureRestrictScalars κ₀) (hc0 : c ≠ 0) : c ∈ primeToPRootsOfTerms κ₀ p x :=
  ⟨1, fun h => hp (Nat.dvd_one.1 h), c, hc, hc0, 0, by simp⟩

theorem monomialTerms_subset_primeToPRootsOfTerms (hp : p ≠ 1) : monomialTerms κ₀ x ⊆ primeToPRootsOfTerms κ₀ p x := by
  rintro t ⟨c, hc, hc0, a, rfl⟩
  exact ⟨1, fun h => hp (Nat.dvd_one.1 h), c, le_separableClosureRestrictScalars κ₀ hc, hc0, a, by simp⟩

theorem apply_mem_primeToPRootsOfTerms (hp : p ≠ 1) (i : Fin r) : x i ∈ primeToPRootsOfTerms κ₀ p x := by
  refine ⟨1, fun h => hp (Nat.dvd_one.1 h), 1, one_mem _, one_ne_zero, Pi.single i 1, ?_⟩
  rw [pow_one, one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem ne_zero_of_mem_primeToPRootsOfTerms (hx : ∀ i, x i ≠ 0) {t : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : t ≠ 0 := by
  rintro rfl
  obtain ⟨N, hN, c, _, hc0, a, h⟩ := ht
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (dvd_zero p)
  rw [zero_pow hN0] at h
  exact mul_ne_zero hc0 (prod_zpow_ne_zero hx a) h.symm

theorem mul_mem_primeToPRootsOfTerms (hpp : p.Prime) (hx : ∀ i, x i ≠ 0) {s t : Ω} (hs : s ∈ primeToPRootsOfTerms κ₀ p x)
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : s * t ∈ primeToPRootsOfTerms κ₀ p x := by
  obtain ⟨N, hN, c, hc, hc0, a, hsa⟩ := hs
  obtain ⟨M, hM, d, hd, hd0, b, htb⟩ := ht
  refine ⟨N * M, fun h => (hpp.dvd_mul.1 h).elim hN hM, c ^ M * d ^ N,
    mul_mem (pow_mem hc _) (pow_mem hd _), mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hd0),
    fun i => a i * M + b i * N, ?_⟩
  have e1 : ∏ i, x i ^ (a i * (M : ℤ) + b i * (N : ℤ)) =
      (∏ i, x i ^ a i) ^ M * (∏ i, x i ^ b i) ^ N := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_add₀ (hx i), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [e1, mul_pow, pow_mul, pow_mul', hsa, htb]
  ring

theorem inv_mem_primeToPRootsOfTerms {t : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : t⁻¹ ∈ primeToPRootsOfTerms κ₀ p x := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  refine ⟨N, hN, c⁻¹, inv_mem hc, inv_ne_zero hc0, fun i => - a i, ?_⟩
  rw [inv_pow, h, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_neg]

theorem mem_primeToPRootsOfTerms_of_pow_eq {n : ℕ} (hpp : p.Prime) (hn : ¬ p ∣ n) {t s : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x)
    (hs : s ^ n = t) : s ∈ primeToPRootsOfTerms κ₀ p x := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  exact ⟨n * N, fun h' => (hpp.dvd_mul.1 h').elim hn hN, c, hc, hc0, a, by rw [pow_mul, hs, h]⟩

end Desingularization.LogResolution.Henselization.PrimeToPRoots

end PrimeToPRootsOfTerms

section SeparableClosureSimpleRoot

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p]

theorem charP_separableClosureRestrictScalars : CharP (separableClosureRestrictScalars κ₀) p :=
  charP_of_injective_algebraMap (algebraMap k (separableClosureRestrictScalars κ₀)).injective p

theorem mem_separableClosureRestrictScalars_of_simple_root (Q : Polynomial Ω) (hm : Q.Monic) (hQ : ∀ i, Q.coeff i ∈ separableClosureRestrictScalars κ₀) {θ : Ω}
    (hθ : Q.eval θ = 0) (hD : (derivative Q).eval θ ≠ 0) : θ ∈ separableClosureRestrictScalars κ₀ := by
  have hl : Q ∈ lifts (algebraMap (separableClosureRestrictScalars κ₀) Ω) :=
    (lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hQ n⟩, rfl⟩
  obtain ⟨Q₁, hQ₁, -, hm₁⟩ := lifts_and_degree_eq_and_monic hl hm
  have hroot : aeval θ Q₁ = 0 := by rw [aeval_def, eval₂_eq_eval_map, hQ₁, hθ]
  have hint : IsIntegral (separableClosureRestrictScalars κ₀) θ := ⟨Q₁, hm₁, by rw [← aeval_def, hroot]⟩
  apply mem_separableClosureRestrictScalars_of_isSeparable
  obtain ⟨q, hq⟩ := minpoly.dvd (separableClosureRestrictScalars κ₀) θ hroot
  have hmp : aeval θ (minpoly (separableClosureRestrictScalars κ₀) θ) = 0 := minpoly.aeval _ _
  unfold IsSeparable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro h0
  apply hD
  rw [← hQ₁, hq, Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_mul,
    Polynomial.derivative_map, h0, Polynomial.map_zero, eval_zero, zero_mul, eval_map (p := minpoly _ θ),
    ← aeval_def, hmp, zero_mul, zero_add]

theorem exists_pow_sub_eq_of_mem_separableClosureRestrictScalars (c : Ω) (hc : c ∈ separableClosureRestrictScalars κ₀) [IsAlgClosed Ω] : ∃ d ∈ separableClosureRestrictScalars κ₀, d ^ p - d = c := by
  have := charP_separableClosureRestrictScalars (κ₀ := κ₀) (p := p)
  have hp := hpf.out
  let P : Polynomial Ω := X ^ p - X - C c
  have hdeg : P.natDegree = p := by
    have h1 : (X ^ p - X : Polynomial Ω).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
    rw [natDegree_sub_C, h1]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hdeg; exact hp.ne_zero hdeg.symm),
      hdeg]; exact_mod_cast hp.ne_zero)
  have hdc : d ^ p - d = c := by
    have := hd; simp only [P, IsRoot, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.1 this
  refine ⟨d, mem_separableClosureRestrictScalars_of_simple_root P ?_ ?_ hd ?_, hdc⟩
  · have e : P = X ^ p - (X + C c) := by simp only [P]; ring
    rw [e]; exact monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hp.one_lt)
  · intro i
    simp only [P, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    refine sub_mem (sub_mem ?_ ?_) ?_ <;> split_ifs <;> simp [hc]
  · have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
    simp [P, derivative_X_pow]

end Desingularization.LogResolution.Henselization.PrimeToPRoots

end SeparableClosureSimpleRoot

section MonomialTermSystem

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem mem_separableClosureRestrictScalars_of_valuation_eq_one (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (h1 : w t = 1) : t ∈ separableClosureRestrictScalars κ₀ := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
  have ha : a = 0 := eq_zero_of_valuation_mul_prod_zpow_eq_one hx (valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ c hc hc0) (by rw [← h, map_pow, h1, one_pow])
  subst ha
  have htc : t ^ N = c := by simpa using h
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  refine mem_separableClosureRestrictScalars_of_simple_root (X ^ N - C c) (monic_X_pow_sub_C c hN0) ?_ (by simp [htc]) ?_
  · intro i; simp only [coeff_sub, coeff_X_pow, coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> simp [hc]
  · have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hN0] at htc; exact hc0 htc.symm
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow,
      eval_X, eval_natCast]
    exact mul_ne_zero (fun h => hN ((CharP.cast_eq_zero_iff Ω p N).1 h)) (pow_ne_zero _ ht0)

theorem isTermSystem_primeToPRootsOfTerms (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) :
    IsTermSystem w (separableClosureRestrictScalars κ₀) (primeToPRootsOfTerms κ₀ p x) :=
  ⟨fun c hc hc0 => ⟨valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ c hc hc0, mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one hc hc0⟩,
    fun h => ne_zero_of_mem_primeToPRootsOfTerms hx.1 h rfl, fun _ hs _ ht => mul_mem_primeToPRootsOfTerms hpf.out hx.1 hs ht, fun _ ht => inv_mem_primeToPRootsOfTerms ht,
    fun _ ht h1 => mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx ht h1⟩

theorem isTermSystem_monomialTerms (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) :
    IsTermSystem w κ₀ (monomialTerms κ₀ x) := by
  refine ⟨fun c hc hc0 => ⟨hκ₀ c hc hc0, c, hc, hc0, 0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, _, hc0, a, h⟩; exact mul_ne_zero hc0 (prod_zpow_ne_zero hx.1 a) h.symm
  · rintro s ⟨c, hc, hc0, a, rfl⟩ t ⟨d, hd, hd0, b, rfl⟩
    refine ⟨c * d, mul_mem hc hd, mul_ne_zero hc0 hd0, a + b, ?_⟩
    have : ∏ i, x i ^ (a + b) i = (∏ i, x i ^ a i) * ∏ i, x i ^ b i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hx.1 i)]
    rw [this]; ring
  · rintro t ⟨c, hc, hc0, a, rfl⟩
    refine ⟨c⁻¹, inv_mem hc, inv_ne_zero hc0, -a, ?_⟩
    rw [mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]
  · rintro t ⟨c, hc, hc0, a, rfl⟩ h1
    have ha : a = 0 := eq_zero_of_valuation_mul_prod_zpow_eq_one hx (hκ₀ c hc hc0) h1
    subst ha; simpa using hc

theorem neg_mem_monomialTerms {t : Ω} (ht : t ∈ monomialTerms κ₀ x) : -t ∈ monomialTerms κ₀ x := by
  obtain ⟨c, hc, hc0, a, rfl⟩ := ht
  exact ⟨-c, neg_mem hc, neg_ne_zero.2 hc0, a, by ring⟩

theorem one_mem_primeToPRootsOfTerms : (1 : Ω) ∈ primeToPRootsOfTerms κ₀ p x := mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one (one_mem _) one_ne_zero

theorem mem_span_of_mem_sup_adjoin {L' : IntermediateField k Ω} {S : Set Ω} (h1 : (1 : Ω) ∈ S)
    (hmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (hint : ∀ t ∈ S, IsIntegral L' t) {a : Ω}
    (ha : a ∈ L' ⊔ adjoin k S) : a ∈ Submodule.span L' S := by
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at ha
  have h2 : a ∈ (adjoin L' S).toSubalgebra := ha
  rw [adjoin_toSubalgebra_of_isAlgebraic fun t ht => (hint t ht).isAlgebraic] at h2
  have h3 : a ∈ Subalgebra.toSubmodule (Algebra.adjoin L' S) := h2
  rw [Algebra.adjoin_eq_span] at h3
  let M : Submonoid Ω := { carrier := S, mul_mem' := fun {a b} ha hb => hmul a ha b hb, one_mem' := h1 }
  have hcl : Submonoid.closure S ≤ M := Submonoid.closure_le.2 le_rfl
  exact Submodule.span_mono hcl h3

theorem henselization_subset_sup_adjoin {F : IntermediateField k Ω} {S : Set Ω} (hIsoF : HasIsometricConjugates w F)
    (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hint : ∀ t ∈ S, IsIntegral F t) :
    Desingularization.henselization w (adjoin k S) ⊆ ((F ⊔ adjoin k S : IntermediateField k Ω) : Set Ω) := by
  set A : IntermediateField k Ω := F ⊔ adjoin k S with hAdef
  have hA : ∀ a ∈ A, IsIntegral F a := by
    intro a ha
    have hle : A ≤ (algebraicClosure F Ω).restrictScalars k :=
      sup_le (fun y hy => (mem_algebraicClosure_iff').2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : F))))
        (adjoin_le_iff.2 fun y hy => (mem_algebraicClosure_iff').2 (hint y hy))
    exact (mem_algebraicClosure_iff').1 (hle ha)
  have hIsoA := (hIsoUp F hIsoF).2 A le_sup_left hA
  have hhA := (hIsoUp A hIsoA).1
  rw [← hhA]
  exact HenselizationField.henselization_subset_of_subset w A fun y hy => HenselizationField.self_subset_henselization w A (le_sup_right (a := F) hy)

end Desingularization.LogResolution.Henselization.PrimeToPRoots

end MonomialTermSystem

section SupAdjoinApproximation

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem valuation_sub_lt_of_lt {a s : Ω} (h : w (a - s) < w s) : w (a - s) < w a := by
  rwa [Valuation.map_eq_of_sub_lt w h]

variable {F L : IntermediateField k Ω}

theorem exists_valuation_sub_lt_of_mem_sup_adjoin (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) (hFL : F ≤ L)
    (hT₀F : monomialTerms κ₀ x ⊆ F) (hLead : HasLeadingTerms w (monomialTerms κ₀ x) L) (hTA : TermSpanBestApproximation k Ω w)
    (hint : ∀ t ∈ primeToPRootsOfTerms κ₀ p x, IsIntegral F t) :
    ∀ a ∈ L ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x), a ≠ 0 → ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w (a - s) < w a := by
  intro a ha ha0
  have hIT := isTermSystem_primeToPRootsOfTerms (p := p) hκ₀ hx
  have hIT₀ := isTermSystem_monomialTerms hκ₀ hx
  have hsub : monomialTerms κ₀ x ⊆ primeToPRootsOfTerms κ₀ p x := monomialTerms_subset_primeToPRootsOfTerms hpf.out.ne_one
  have hspan := mem_span_of_mem_sup_adjoin (L' := L) one_mem_primeToPRootsOfTerms (fun s hs t ht => mul_mem_primeToPRootsOfTerms hpf.out hx.1 hs ht)
    (fun t ht => SeparableClosureField.isIntegral_of_le hFL (hint t ht)) ha
  obtain ⟨l, hl, hcase⟩ := hTA κ₀ (separableClosureRestrictScalars κ₀) L (monomialTerms κ₀ x) (primeToPRootsOfTerms κ₀ p x) hIT₀ hIT hsub
    (fun t ht => hFL (hT₀F ht)) hLead a hspan
  rcases hcase with rfl | ⟨t, ht, htn, hlt⟩
  · obtain ⟨t₀, ht₀, h⟩ := hLead a hl ha0
    exact ⟨t₀, hsub ht₀, h⟩
  by_cases hl0 : l = 0
  · subst hl0; rw [sub_zero] at hlt; exact ⟨t, ht, valuation_sub_lt_of_lt hlt⟩
  obtain ⟨t₀, ht₀, hl₀⟩ := hLead l hl hl0
  have hwt₀ : w t₀ = w l := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  have hl₀' : w (l - t₀) < w t₀ := by rwa [hwt₀]
  rcases lt_trichotomy (w t) (w t₀) with h | h | h
  · refine ⟨t₀, hsub ht₀, valuation_sub_lt_of_lt ?_⟩
    have e : a - t₀ = (l - t₀) + ((a - l - t) + t) := by ring
    rw [e]; exact w.map_add_lt hl₀' (w.map_add_lt (hlt.trans h) h)
  · have ht₀0 : t₀ ≠ 0 := fun h0 => hIT₀.2.1 (h0 ▸ ht₀)
    have hne : t₀ + t ≠ 0 := by
      intro h0
      have : t = -t₀ := by linear_combination h0
      exact htn (this ▸ neg_mem_monomialTerms ht₀)
    have hu : t * t₀⁻¹ ∈ primeToPRootsOfTerms κ₀ p x := mul_mem_primeToPRootsOfTerms hpf.out hx.1 ht (inv_mem_primeToPRootsOfTerms (hsub ht₀))
    have hwu : w (t * t₀⁻¹) = 1 := by
      rw [map_mul, map_inv₀, h, mul_inv_cancel₀ ((Valuation.ne_zero_iff w).2 ht₀0)]
    have hu' := mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx hu hwu
    have h1u : 1 + t * t₀⁻¹ ∈ separableClosureRestrictScalars κ₀ := add_mem (one_mem _) hu'
    have he : t₀ * (1 + t * t₀⁻¹) = t₀ + t := by field_simp
    have h1u0 : 1 + t * t₀⁻¹ ≠ 0 := fun h0 => hne (by rw [← he, h0, mul_zero])
    have hs : t₀ + t ∈ primeToPRootsOfTerms κ₀ p x := he ▸ mul_mem_primeToPRootsOfTerms hpf.out hx.1 (hsub ht₀) (mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one h1u h1u0)
    have hws : w (t₀ + t) = w t₀ := by rw [← he, map_mul, valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ _ h1u h1u0, mul_one]
    refine ⟨t₀ + t, hs, valuation_sub_lt_of_lt ?_⟩
    have e : a - (t₀ + t) = (l - t₀) + (a - l - t) := by ring
    rw [e, hws]; exact w.map_add_lt hl₀' (h ▸ hlt)
  · refine ⟨t, ht, valuation_sub_lt_of_lt ?_⟩
    have e : a - t = (l - t₀) + (t₀ + (a - l - t)) := by ring
    rw [e]; exact w.map_add_lt (hl₀'.trans h) (w.map_add_lt h hlt)

theorem mem_of_mem_sup_adjoin (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) (hFL : F ≤ L)
    (hT₀F : monomialTerms κ₀ x ⊆ F) (hLead : HasLeadingTerms w (monomialTerms κ₀ x) L) (hTA : TermSpanBestApproximation k Ω w)
    (hint : ∀ t ∈ primeToPRootsOfTerms κ₀ p x, IsIntegral F t) {a : Ω} (haL : a ∈ L)
    (haE : a ∈ F ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x)) : a ∈ F := by
  have hIT := isTermSystem_primeToPRootsOfTerms (p := p) hκ₀ hx
  have hIT₀ := isTermSystem_monomialTerms hκ₀ hx
  have hsub : monomialTerms κ₀ x ⊆ primeToPRootsOfTerms κ₀ p x := monomialTerms_subset_primeToPRootsOfTerms hpf.out.ne_one
  have hspan := mem_span_of_mem_sup_adjoin (L' := F) one_mem_primeToPRootsOfTerms (fun s hs t ht => mul_mem_primeToPRootsOfTerms hpf.out hx.1 hs ht) hint haE
  have hLeadF : HasLeadingTerms w (monomialTerms κ₀ x) F := fun b hb hb0 => hLead b (hFL hb) hb0
  obtain ⟨f, hf, hcase⟩ := hTA κ₀ (separableClosureRestrictScalars κ₀) F _ _ hIT₀ hIT hsub hT₀F hLeadF a hspan
  rcases hcase with rfl | ⟨t, ht, htn, hlt⟩
  · exact hf
  exfalso
  have hb : a - f ∈ L := sub_mem haL (hFL hf)
  have hb0 : a - f ≠ 0 := by
    intro h0; rw [h0, zero_sub, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
  obtain ⟨t₀, ht₀, h₀⟩ := hLead _ hb hb0
  have hwt : w (a - f) = w t := Valuation.map_eq_of_sub_lt w hlt
  rw [hwt] at h₀
  have hd : w (t₀ - t) < w t := by
    have e : t₀ - t = (a - f - t) - (a - f - t₀) := by ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hlt h₀)
  have ht0 : t ≠ 0 := ne_zero_of_mem_primeToPRootsOfTerms hx.1 ht
  have hu : t₀ * t⁻¹ ∈ primeToPRootsOfTerms κ₀ p x := mul_mem_primeToPRootsOfTerms hpf.out hx.1 (hsub ht₀) (inv_mem_primeToPRootsOfTerms ht)
  have e2 : (t₀ * t⁻¹ - 1) * t = t₀ - t := by field_simp
  have hlt1 : w (t₀ * t⁻¹ - 1) < 1 := by
    have : w (t₀ * t⁻¹ - 1) * w t < 1 * w t := by rw [← map_mul, one_mul, e2]; exact hd
    exact lt_of_mul_lt_mul_right this zero_le
  have hwu : w (t₀ * t⁻¹) = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : Ω)) (y := t₀ * t⁻¹) (by rwa [map_one])
    rwa [map_one] at this
  have hu' := mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx hu hwu
  have hm : t₀ * t⁻¹ - 1 ∈ separableClosureRestrictScalars κ₀ := sub_mem hu' (one_mem _)
  have hz : t₀ * t⁻¹ - 1 = 0 := by
    by_contra hz
    exact (lt_irrefl (1 : ℝ≥0)) (valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ _ hm hz ▸ hlt1)
  have : t₀ = t := by
    have := e2; rw [hz, zero_mul] at this; exact (sub_eq_zero.1 this.symm)
  exact htn (this ▸ ht₀)

end Desingularization.LogResolution.Henselization.PrimeToPRoots

end SupAdjoinApproximation

section NearSeparableClosure

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem pow_mem_primeToPRootsOfTerms (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (n : ℕ) : t ^ n ∈ primeToPRootsOfTerms κ₀ p x := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_primeToPRootsOfTerms
  | succ n ih => rw [pow_succ]; exact mul_mem_primeToPRootsOfTerms hpf.out hx.1 ih ht

theorem isIntegral_of_mem_primeToPRootsOfTerms {F : IntermediateField k Ω} (hκF : κ₀ ≤ F) (hxF : ∀ i, x i ∈ F) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : IsIntegral F t := by
  obtain ⟨N, hN, c, hc, _, a, h⟩ := ht
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
  have hm : ∏ i, x i ^ a i ∈ F := prod_mem fun i _ => zpow_mem (hxF i) _
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) ?_
  rw [h]
  exact IsIntegral.mul (SeparableClosureField.isIntegral_of_le hκF (mem_separableClosureRestrictScalars_iff.1 hc).isIntegral)
    (isIntegral_algebraMap (x := (⟨_, hm⟩ : F)))

theorem exists_valuation_pow_eq_of_not_dvd [IsAlgClosed Ω] {E : IntermediateField k Ω}
    (hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a) (hRootsSubE : primeToPRootsOfTerms κ₀ p x ⊆ E) :
    ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a := by
  intro n hn a ha
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  by_cases ha0 : a = 0
  · exact ⟨0, zero_mem _, by simp [ha0, hn0]⟩
  obtain ⟨t, ht, hlt⟩ := hLeadE a ha ha0
  have hwt : w t = w a := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero hn0)
  exact ⟨s, hRootsSubE (mem_primeToPRootsOfTerms_of_pow_eq hpf.out hn ht hs), by rw [← map_pow, hs, hwt]⟩

theorem exists_valuation_sub_lt_one_of_valuation_le_one (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {E : IntermediateField k Ω}
    (hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a) {b : Ω} (hb : b ∈ E)
    (hb1 : w b ≤ 1) : ∃ c ∈ separableClosureRestrictScalars κ₀, w (b - c) < 1 := by
  rcases lt_or_eq_of_le hb1 with h | h
  · exact ⟨0, zero_mem _, by rwa [sub_zero]⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  obtain ⟨t, ht, hlt⟩ := hLeadE b hb hb0
  have hwt : w t = w b := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  exact ⟨t, mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx ht (hwt.trans h), h ▸ hlt⟩

theorem exists_near_separableClosureRestrictScalars_of_simple_root [IsAlgClosed Ω] : ∀ G : Polynomial Ω, G.Monic →
    (∀ i, G.coeff i ∈ separableClosureRestrictScalars κ₀ ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
    w ((derivative G).eval θ) = 1 → ∃ c ∈ separableClosureRestrictScalars κ₀, w (θ - c) < 1 := by
  intro G hm hG θ hθ hD
  refine ⟨θ, mem_separableClosureRestrictScalars_of_simple_root G hm (fun i => (hG i).1) hθ ?_, by simp⟩
  intro h0; simp [h0] at hD

end Desingularization.LogResolution.Henselization.PrimeToPRoots

end NearSeparableClosure

section PDepth

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem exists_near_of_simple_root_of_leading_terms [IsAlgClosed Ω] (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    {E : IntermediateField k Ω} (hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a)
    (hkE : separableClosureRestrictScalars κ₀ ≤ E) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) :
    ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1 := by
  classical
  intro G hm hG θ hθ hD
  have hch : ∀ i, ∃ c ∈ separableClosureRestrictScalars κ₀, w (G.coeff i - c) < 1 := fun i =>
    exists_valuation_sub_lt_one_of_valuation_le_one hκ₀ hx hLeadE (hG i).1 (hG i).2
  choose cf hcf hcfw using hch
  let n := G.natDegree
  let cf' : ℕ → Ω := fun i => if i = n then 1 else cf i
  let G₀ : Polynomial Ω := ∑ i ∈ Finset.range (n + 1), monomial i (cf' i)
  have hc : ∀ j, G₀.coeff j = if j ≤ n then cf' j else 0 := by
    intro j
    simp only [G₀, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_iff]
  have hcf' : ∀ i, cf' i ∈ separableClosureRestrictScalars κ₀ := fun i => by
    simp only [cf']; split_ifs
    · exact one_mem _
    · exact hcf i
  have hcoef₀ : ∀ i, G₀.coeff i ∈ separableClosureRestrictScalars κ₀ ∧ w (G₀.coeff i) ≤ 1 := by
    intro i
    have hm' : G₀.coeff i ∈ separableClosureRestrictScalars κ₀ := by rw [hc]; split_ifs; exacts [hcf' i, zero_mem _]
    refine ⟨hm', ?_⟩
    by_cases h0 : G₀.coeff i = 0
    · rw [h0, map_zero]; exact zero_le
    · rw [valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ _ hm' h0]
  have hm₀ : G₀.Monic := (PGroupGalois.monic_and_natDegree_eq_of_coeff G₀ n (by rw [hc]; simp [cf'])
    (fun i hi => by rw [hc, if_neg (by omega)])).1
  have hdiff : ∀ i, w ((G - G₀).coeff i) < 1 := by
    intro i
    rw [coeff_sub, hc]
    split_ifs with h1
    · by_cases h2 : i = n
      · subst h2; simp only [cf', if_true]; rw [hm.coeff_natDegree, sub_self, map_zero]
        exact zero_lt_one
      · simp only [cf', if_neg h2]; exact hcfw i
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, map_zero]; exact zero_lt_one
  have hθ1 : w θ ≤ 1 := SeparableClosureField.valuation_root_le_one_of_monic hm (fun i => (hG i).2) hθ
  have hev : w (G₀.eval θ) < 1 := by
    have e : G₀.eval θ = -(G - G₀).eval θ := by rw [eval_sub, hθ]; ring
    rw [e, Valuation.map_neg]; exact PGroupGalois.valuation_eval_lt_one _ hdiff hθ1
  have hD0 : w ((derivative G₀).eval θ) = 1 := by
    rw [← hD]
    apply Valuation.map_eq_of_sub_lt
    rw [hD]
    have e : (derivative G₀).eval θ - (derivative G).eval θ = -(derivative (G - G₀)).eval θ := by
      rw [derivative_sub, eval_sub]; ring
    rw [e, Valuation.map_neg]
    refine PGroupGalois.valuation_eval_lt_one _ (fun i => ?_) hθ1
    rw [coeff_derivative, map_mul]
    have h2 : w ((i : Ω) + 1) ≤ 1 := by
      have : ((i : Ω) + 1) = ((i + 1 : ℕ) : Ω) := by push_cast; ring
      rw [this]; exact hnat _
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hdiff _) h2
  obtain ⟨c, hc', hwc⟩ := PGroupGalois.exists_mem_valuation_sub_lt_one_of_approx_root (separableClosureRestrictScalars κ₀) hnat exists_near_separableClosureRestrictScalars_of_simple_root G₀ hm₀ hcoef₀ θ hθ1 hev hD0
  exact ⟨c, hkE hc', hwc⟩

noncomputable def pDepth (w : Valuation Ω ℝ≥0) (κ₀ : IntermediateField k Ω) (p : ℕ) {r : ℕ}
    (x : Fin r → Ω) (v : ℝ≥0) : ℕ :=
  sSup {j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = v}

theorem bddAbove_exponents_of_valuation_ne_one (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (h1 : w t ≠ 1) :
    BddAbove {j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = w t} := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
  have hA : w t ^ N = ∏ i, w (x i) ^ a i := by
    rw [← map_pow, h, map_mul, valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ c hc hc0, one_mul, valuation_prod_zpow]
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply h1
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one] at hA
    exact (pow_eq_one_iff_of_nonneg zero_le hN0).1 hA
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  refine ⟨(a i).natAbs, ?_⟩
  rintro j ⟨s, ⟨M, hM, d, hd, hd0, b, hs⟩, hsj⟩
  have hB : w s ^ M = ∏ i, w (x i) ^ b i := by
    rw [← map_pow, hs, map_mul, valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ d hd hd0, one_mul, valuation_prod_zpow]
  have hx0 : ∀ i, w (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hx.1 i)
  have hBne : (∏ i, w (x i) ^ b i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  have hAB : (∏ i, w (x i) ^ a i) ^ M = (∏ i, w (x i) ^ b i) ^ (p ^ j * N) := by
    rw [← hA, ← hB, ← hsj]; ring
  have hprod : ∏ i, w (x i) ^ (a i * (M : ℤ) - b i * ((p ^ j * N : ℕ) : ℤ)) = 1 := by
    have : ∏ i, w (x i) ^ (a i * (M : ℤ) - b i * ((p ^ j * N : ℕ) : ℤ)) =
        (∏ i, w (x i) ^ a i) ^ M * ((∏ i, w (x i) ^ b i) ^ (p ^ j * N))⁻¹ := by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hx0 i), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [this, hAB, mul_inv_cancel₀ (pow_ne_zero _ hBne)]
  have hz : a i * (M : ℤ) - b i * ((p ^ j * N : ℕ) : ℤ) = 0 := congr_fun (hx.2 _ hprod) i
  have heq : (a i).natAbs * M = (b i).natAbs * (p ^ j * N) := by
    have := congr_arg Int.natAbs (sub_eq_zero.1 hz)
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime (p ^ j) M :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hpf.out).2 hM)
  have hdvd : p ^ j ∣ (a i).natAbs :=
    hcop.dvd_of_dvd_mul_right ⟨(b i).natAbs * N, by rw [heq]; ring⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hi) hdvd
  exact (Nat.lt_pow_self hpf.out.one_lt).le.trans hle

theorem pDepth_lt_pDepth_pow (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (h1 : w t ≠ 1) :
    pDepth w κ₀ p x (w t) < pDepth w κ₀ p x (w t ^ p) := by
  have hb1 := bddAbove_exponents_of_valuation_ne_one hκ₀ hx ht h1
  have htp : t ^ p ∈ primeToPRootsOfTerms κ₀ p x := pow_mem_primeToPRootsOfTerms hx ht p
  have h1p : w (t ^ p) ≠ 1 := by
    rw [map_pow]; exact fun h => h1 ((pow_eq_one_iff_of_nonneg zero_le hpf.out.ne_zero).1 h)
  have hb2 := bddAbove_exponents_of_valuation_ne_one hκ₀ hx htp h1p
  rw [map_pow] at hb2
  have hne : ({j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = w t} : Set ℕ).Nonempty := ⟨0, t, ht, by simp⟩
  obtain ⟨s, hs, hsj⟩ := Nat.sSup_mem hne hb1
  have hmem : pDepth w κ₀ p x (w t) + 1 ∈ {j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = w t ^ p} :=
    ⟨s, hs, by rw [pow_succ, pow_mul]; exact congrArg (· ^ p) hsj⟩
  exact Nat.lt_of_succ_le (le_csSup hb2 hmem)

end Desingularization.LogResolution.Henselization.PrimeToPRoots

end PDepth

section MonomialNoImmediateSeparable

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.PrimeToPRoots

theorem monomialHenselizationNoImmediateSeparable_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w)
    (hHIso : HenselizationHasIsometricConjugates k Ω w) (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hTermApprox : TermSpanBestApproximation k Ω w)
    (hNoImmediateArtinSchreier : NoImmediateArtinSchreierExtension k Ω w p) (hPGrp : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p) : MonomialHenselizationNoImmediateSeparable k Ω w := by
  intro κ₀ F L r x hx hκ₀ hF hFL hLead hsep
  classical
  have hFsub : ((κ₀ ⊔ adjoin k (Set.range x) : IntermediateField k Ω) : Set Ω) ⊆ F := by
    rw [hF]; exact HenselizationField.self_subset_henselization w _
  have hκF : κ₀ ≤ F := fun a ha => hFsub (le_sup_left (b := adjoin k (Set.range x)) ha)
  have hxF : ∀ i, x i ∈ F := fun i =>
    hFsub (le_sup_right (a := κ₀) (subset_adjoin k (Set.range x) ⟨i, rfl⟩))
  have hT₀F : monomialTerms κ₀ x ⊆ F := by
    rintro t ⟨c, hc, -, a, rfl⟩; exact mul_mem (hκF hc) (prod_mem fun i _ => zpow_mem (hxF i) _)
  have hint : ∀ t ∈ primeToPRootsOfTerms κ₀ p x, IsIntegral F t := fun t ht => isIntegral_of_mem_primeToPRootsOfTerms hκF hxF ht
  have hIsoF : HasIsometricConjugates w F := hHIso _ F hF
  let E : IntermediateField k Ω := HenselizationField.henselizationField w (adjoin k (primeToPRootsOfTerms κ₀ p x))
  have hE : (E : Set Ω) = Desingularization.henselization w (adjoin k (primeToPRootsOfTerms κ₀ p x)) := rfl
  have hESubSupAdjoin : (E : Set Ω) ⊆ ((F ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x) : IntermediateField k Ω) : Set Ω) :=
    henselization_subset_sup_adjoin hIsoF hIsoUp hint
  have hRootsSubE : primeToPRootsOfTerms κ₀ p x ⊆ E := fun t ht =>
    HenselizationField.self_subset_henselization w (adjoin k (primeToPRootsOfTerms κ₀ p x)) (subset_adjoin k _ ht)
  have hkE : separableClosureRestrictScalars κ₀ ≤ E := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0]; exact zero_mem _
    · exact hRootsSubE (mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one hc hc0)
  have hSupLeAdjoinRootTerms : κ₀ ⊔ adjoin k (Set.range x) ≤ adjoin k (primeToPRootsOfTerms κ₀ p x) := by
    refine sup_le (fun c hc => ?_) (adjoin_le_iff.2 ?_)
    · by_cases hc0 : c = 0
      · rw [hc0]; exact zero_mem _
      · exact subset_adjoin k _ (mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one (le_separableClosureRestrictScalars κ₀ hc) hc0)
    · rintro _ ⟨i, rfl⟩; exact subset_adjoin k _ (apply_mem_primeToPRootsOfTerms hpf.out.ne_one i)
  have hFE : F ≤ E := by
    intro a ha
    have ha' : a ∈ (F : Set Ω) := ha
    rw [hF] at ha'
    exact HenselizationField.henselization_subset_of_subset w (adjoin k (primeToPRootsOfTerms κ₀ p x))
      (fun b hb => HenselizationField.self_subset_henselization w _ (hSupLeAdjoinRootTerms hb)) ha'
  have hIsoE : HasIsometricConjugates w E := hHIso _ E hE
  have hLA : L ⊔ E ≤ L ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x) :=
    sup_le le_sup_left fun a ha =>
      (sup_le (hFL.trans le_sup_left) le_sup_right :
        F ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x) ≤ L ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x)) (hESubSupAdjoin ha)
  have hLeadL' : HasLeadingTerms w (primeToPRootsOfTerms κ₀ p x) (L ⊔ E) := fun a ha ha0 =>
    exists_valuation_sub_lt_of_mem_sup_adjoin hκ₀ hx hFL hT₀F hLead hTermApprox hint a (hLA ha) ha0
  have hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a := fun a ha =>
    hLeadL' a (le_sup_right (a := L) ha)
  by_contra hne
  obtain ⟨a, haL, haF⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hFL (Ne.symm hne))
  have haE : a ∉ E := fun h =>
    haF (mem_of_mem_sup_adjoin hκ₀ hx hFL hT₀F hLead hTermApprox hint haL (hESubSupAdjoin h))
  have hEne : E ≠ L ⊔ E := fun h => haE (by rw [h]; exact le_sup_left (b := E) haL)
  have hsepL' : ∀ b ∈ L ⊔ E, IsSeparable E b := by
    have hle : L ⊔ E ≤ (separableClosure E Ω).restrictScalars k :=
      sup_le (fun b hb => (mem_separableClosure_iff).2 (SeparableClosureField.isSeparable_of_le hFE (hsep b hb)))
        (fun b hb => (mem_separableClosure_iff).2 (HenselizationField.isSeparable_of_mem E hb))
    exact fun b hb => (mem_separableClosure_iff).1 (hle hb)
  have hnat : ∀ n : ℕ, w (n : Ω) ≤ 1 := by
    intro n
    have e : (n : Ω) = algebraMap k Ω (n : k) := by simp
    by_cases h : (n : k) = 0
    · rw [e, h, map_zero, map_zero]; exact zero_le
    · rw [e, hw _ h]
  obtain ⟨y, hyL', hyE, hyAS⟩ := hPGrp E (L ⊔ E) hIsoE le_sup_right hsepL' hEne
    (exists_valuation_pow_eq_of_not_dvd hLeadE hRootsSubE) (exists_near_of_simple_root_of_leading_terms hκ₀ hx hLeadE hkE hnat)
  exact hyE (hNoImmediateArtinSchreier (separableClosureRestrictScalars κ₀) E (L ⊔ E) (primeToPRootsOfTerms κ₀ p x) (pDepth w κ₀ p x) (isTermSystem_primeToPRootsOfTerms hκ₀ hx) hE
    (fun c hc => exists_pow_sub_eq_of_mem_separableClosureRestrictScalars c hc) (fun t ht h1 => pDepth_lt_pDepth_pow hκ₀ hx ht h1) le_sup_right hLeadL' y hyL' hyAS)

end Desingularization.LogResolution.Henselization

end MonomialNoImmediateSeparable
