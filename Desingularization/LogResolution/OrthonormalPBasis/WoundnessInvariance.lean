module

public import Desingularization.LogResolution.OrthonormalPBasis.AnisotropicCharacterSplitting
public import Desingularization.LogResolution.OrthonormalPBasis.AdditiveNormalForm
public import Desingularization.LogResolution.OrthonormalPBasis.CoeffPowRoot
public import Mathlib.Algebra.BigOperators.Field
public import Desingularization.LogResolution.OrthonormalPBasis.UnipotentTowerProperties
public import Desingularization.LogResolution.OrthonormalPBasis.IntegralCharacterExistence
public import Desingularization.LogResolution.OrthonormalPBasis.UnitBallPoints
public import Desingularization.LogResolution.OrthonormalPBasis.AnisotropicSystemBound
public import Desingularization.LogResolution.OrthonormalPBasis.WoundnessInvarianceAnisotropicSplitting
public import Desingularization.LogResolution.OrthonormalPBasis.FrameDistanceBound
public import Desingularization.LogResolution.OrthonormalPBasis.RescaledUltralimitExistence
public import Desingularization.LogResolution.OrthonormalPBasis.OrthonormalPBasis

@[expose] public section

section PowAdditivityDefect

section AdditivityDefect

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

noncomputable def powAdditivityDefect (κ : Type u) [Field κ] (n : ℕ) : MvPolynomial (Fin 2) κ :=
  (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n

noncomputable def additivityDefect (γ : Polynomial κ) : MvPolynomial (Fin 2) κ :=
  Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) γ - Polynomial.aeval (X 0) γ -
    Polynomial.aeval (X 1) γ

omit [CharP κ p] hp in
lemma isHomogeneous_powAdditivityDefect (n : ℕ) : (powAdditivityDefect κ n).IsHomogeneous n := by
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) κ).IsHomogeneous 1 :=
    (isHomogeneous_X κ 0).add (isHomogeneous_X κ 1)
  have h2 := h1.pow n
  have h3 := (isHomogeneous_X κ (0 : Fin 2)).pow n
  have h4 := (isHomogeneous_X κ (1 : Fin 2)).pow n
  simp only [one_mul, mul_one] at h2 h3 h4
  exact (h2.sub h3).sub h4

omit [CharP κ p] hp in
lemma constantCoeff_powAdditivityDefect (n : ℕ) (hn : 1 ≤ n) : constantCoeff (powAdditivityDefect κ n) = 0 := by
  simp [powAdditivityDefect, zero_pow (by omega : n ≠ 0)]

lemma powAdditivityDefect_pow_prime_pow (n k : ℕ) : powAdditivityDefect κ n ^ p ^ k = powAdditivityDefect κ (n * p ^ k) := by
  simp only [powAdditivityDefect, sub_pow_char_pow, add_pow_char_pow, pow_mul]

omit [CharP κ p] hp in
lemma powAdditivityDefect_eq_map_int (n : ℕ) : powAdditivityDefect κ n = map (Int.castRingHom κ)
    ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ^ n - X 0 ^ n - X 1 ^ n) := by
  simp [powAdditivityDefect]

lemma coeff_powAdditivityDefect_pow_prime_pow (n k : ℕ) (m : Fin 2 →₀ ℕ) : AddMonoidAlgebra.coeff (powAdditivityDefect κ n) m ^ p ^ k = AddMonoidAlgebra.coeff (powAdditivityDefect κ n) m := by
  have : ExpChar κ p := ExpChar.prime hp.out
  rw [powAdditivityDefect_eq_map_int, coeff_map, ← iterateFrobenius_def, eq_intCast (Int.castRingHom κ), map_intCast]

omit [CharP κ p] hp in
lemma additivityDefect_eq_sum_range (γ : Polynomial κ) (n : ℕ) (hn : γ.natDegree < n) :
    additivityDefect γ = ∑ i ∈ Finset.range n, C (γ.coeff i) * powAdditivityDefect κ i := by
  unfold additivityDefect powAdditivityDefect
  rw [Polynomial.aeval_eq_sum_range' hn, Polynomial.aeval_eq_sum_range' hn,
    Polynomial.aeval_eq_sum_range' hn]
  simp only [Algebra.smul_def, algebraMap_eq, ← Finset.sum_sub_distrib, mul_sub]

omit [CharP κ p] hp in
lemma coeff_additivityDefect (γ : Polynomial κ) (N : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree = N) :
    AddMonoidAlgebra.coeff (additivityDefect γ) m = γ.coeff N * AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m := by
  rw [additivityDefect_eq_sum_range γ (max (γ.natDegree + 1) (N + 1)) (by omega), coeff_sum,
    Finset.sum_eq_single N, coeff_C_mul]
  · intro i _ hi
    rw [coeff_C_mul, (isHomogeneous_powAdditivityDefect i).coeff_eq_zero (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

omit [CharP κ p] hp in
lemma additivityDefect_add (γ ρ : Polynomial κ) : additivityDefect (γ + ρ) = additivityDefect γ + additivityDefect ρ := by
  simp only [additivityDefect, map_add]; ring

omit [CharP κ p] hp in
lemma additivityDefect_sub (γ ρ : Polynomial κ) : additivityDefect (γ - ρ) = additivityDefect γ - additivityDefect ρ := by
  simp only [additivityDefect, map_sub]; ring

omit [CharP κ p] hp in
lemma additivityDefect_zero : additivityDefect (0 : Polynomial κ) = 0 := by simp [additivityDefect]

omit [CharP κ p] hp in
lemma additivityDefect_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial κ) :
    additivityDefect (∑ i ∈ s, f i) = ∑ i ∈ s, additivityDefect (f i) := by
  simp only [additivityDefect, map_sum, Finset.sum_sub_distrib]

omit [CharP κ p] hp in
lemma additivityDefect_C_mul_X_pow (a : κ) (k : ℕ) :
    additivityDefect (Polynomial.C a * Polynomial.X ^ k) = C a * powAdditivityDefect κ k := by
  simp only [additivityDefect, powAdditivityDefect, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  ring

lemma evalAdditivePolynomial_sub {σ : Type} {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (f g : Fin r → MvPolynomial σ κ) : evalAdditivePolynomial p d α (f - g) = evalAdditivePolynomial p d α f - evalAdditivePolynomial p d α g := by
  simp only [evalAdditivePolynomial, Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end AdditivityDefect

section PowAdditivityDefect

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}

lemma exists_eq_smul_of_coeffPowRoot_ne_zero {σ : Type} (k : ℕ) (g : MvPolynomial σ κ) (m : σ →₀ ℕ) (h : coeffPowRoot p k g m ≠ 0) :
    ∃ n, m = p ^ k • n ∧ AddMonoidAlgebra.coeff g n ≠ 0 := by
  unfold coeffPowRoot at h
  split_ifs at h with hd
  · exact ⟨divExponents (p ^ k) m, (smul_divExponents_of_dvd _ m hd).symm, h⟩
  · exact absurd rfl h

lemma exists_coeffPowRoot_eq_coeff_powAdditivityDefect_mul (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (hA : IsAnisotropicPrincipalPart p d α)
    (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ) (h0 : ∀ l, constantCoeff (f l) = 0)
    (N : ℕ) (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N) (heq : evalAdditivePolynomial p d α f = additivityDefect γ) :
    ∃ e : Fin r → κ, (∀ l m, m.degree = N → coeffPowRoot p (d l) (f l) m = AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m * e l) ∧
      ∀ l, e l ≠ 0 → ∃ m, m.degree = N ∧ coeffPowRoot p (d l) (f l) m ≠ 0 := by
  have key : ∀ m : Fin 2 →₀ ℕ, m.degree = N →
      ∑ l, α l (d l) * coeffPowRoot p (d l) (f l) m ^ p ^ d l = γ.coeff N * AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m := by
    intro m hm
    rw [← coeff_evalAdditivePolynomial_of_le_degree d α f h0 N hN m hm.ge, heq, coeff_additivityDefect γ N m hm]
  by_cases hb : ∃ m₁ : Fin 2 →₀ ℕ, m₁.degree = N ∧ AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m₁ ≠ 0
  · obtain ⟨m₁, hm₁, hb1⟩ := hb
    set b₁ := AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m₁ with hb₁
    have hse : ∑ l, α l (d l) * (coeffPowRoot p (d l) (f l) m₁ / b₁) ^ p ^ d l = γ.coeff N := by
      simp_rw [div_pow, hb₁, coeff_powAdditivityDefect_pow_prime_pow, ← mul_div_assoc]
      rw [← Finset.sum_div, key m₁ hm₁, mul_div_cancel_right₀ _ hb1]
    refine ⟨fun l => coeffPowRoot p (d l) (f l) m₁ / b₁, ?_, ?_⟩
    · intro l m hm
      have hA' := hA (fun l => coeffPowRoot p (d l) (f l) m - AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m * (coeffPowRoot p (d l) (f l) m₁ / b₁)) (by
        simp_rw [sub_pow_char_pow, mul_pow, coeff_powAdditivityDefect_pow_prime_pow, mul_sub]
        rw [Finset.sum_sub_distrib, key m hm]
        have : ∑ l, α l (d l) * (AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m * (coeffPowRoot p (d l) (f l) m₁ / b₁) ^ p ^ d l) =
            AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m * ∑ l, α l (d l) * (coeffPowRoot p (d l) (f l) m₁ / b₁) ^ p ^ d l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [this, hse]; ring)
      exact sub_eq_zero.1 (congrFun hA' l)
    · intro l hl
      refine ⟨m₁, hm₁, fun h => hl ?_⟩
      simp [h]
  · push Not at hb
    refine ⟨0, fun l m hm => ?_, fun l hl => absurd rfl hl⟩
    rw [Pi.zero_apply, mul_zero]
    have := hA _ ((key m hm).trans (by rw [hb m hm, mul_zero]))
    exact congrFun this l

lemma prime_pow_mul_div_eq_of_coeffPowRoot_ne_zero (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (h0 : ∀ l, constantCoeff (f l) = 0)
    (N : ℕ) (l : Fin r) (m : Fin 2 →₀ ℕ) (hm : m.degree = N) (hx : coeffPowRoot p (d l) (f l) m ≠ 0) :
    p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l := by
  obtain ⟨n, rfl, hn⟩ := exists_eq_smul_of_coeffPowRoot_ne_zero (d l) (f l) m hx
  have hpos : 0 < p ^ d l := pow_pos hp.out.pos _
  rw [map_nsmul, smul_eq_mul] at hm
  subst hm
  rw [Nat.mul_div_cancel_left _ hpos]
  refine ⟨rfl, Nat.one_le_iff_ne_zero.2 fun h => hn ?_⟩
  rw [(Finsupp.degree_eq_zero_iff n).1 h, ← constantCoeff_eq, h0 l]

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end PowAdditivityDefect

end PowAdditivityDefect

section AnisotropicKernel

open MvPolynomial Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

lemma exists_mem_support_degree_eq_totalDegree {σ : Type} {κ : Type u} [Field κ] (g : MvPolynomial σ κ)
    (hg : g ≠ 0) : ∃ n ∈ g.support, n.degree = g.totalDegree := by
  have hs : g.support.Nonempty := support_nonempty.2 hg
  obtain ⟨n, hn, h⟩ := Finset.exists_mem_eq_sup g.support hs (fun s => s.sum fun _ e => e)
  exact ⟨n, hn, by rw [totalDegree, h]; rfl⟩

theorem polyMapToAnisotropicKernelEqZero {p : ℕ} [hp : Fact p.Prime] : PolyMapToAnisotropicKernelEqZero.{u} p := by
  intro κ _ _ r d α hA σ f hf h0
  by_contra hne
  set N := Finset.univ.sup (fun l => p ^ d l * (f l).totalDegree) with hNdef
  have hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => p ^ d l * (f l).totalDegree) (Finset.mem_univ l)
  obtain ⟨l₀, hl₀⟩ : ∃ l, f l ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨l₁, -, hl₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩
    (fun l => p ^ d l * (f l).totalDegree)
  have hpos0 : 0 < p ^ d l₀ * (f l₀).totalDegree :=
    Nat.mul_pos (pow_pos hp.out.pos _) (totalDegree_pos_of_constantCoeff_eq_zero _ (h0 l₀) hl₀)
  have hN1 : N = p ^ d l₁ * (f l₁).totalDegree := hl₁
  have hf1 : f l₁ ≠ 0 := by
    intro h; rw [h, totalDegree_zero, mul_zero] at hN1; have := hN l₀; omega
  obtain ⟨n, hn, hdeg⟩ := exists_mem_support_degree_eq_totalDegree (f l₁) hf1
  have hm : (p ^ d l₁ • n).degree = N := by rw [map_nsmul, hdeg, hN1, smul_eq_mul]
  have key := coeff_evalAdditivePolynomial_of_le_degree d α f h0 N hN (p ^ d l₁ • n) hm.ge
  rw [hf, MvPolynomial.coeff_zero, Finsupp.zero_apply] at key
  have hx := congrFun (hA _ key.symm) l₁
  rw [coeffPowRoot_prime_pow_smul] at hx
  exact (mem_support_iff.1 hn) hx

end Desingularization.LogResolution.AdditivePolynomials

end AnisotropicKernel

section AnisotropicCoboundary

section SubLeadingAdditivityDefect

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}

noncomputable def subLeadingAdditivityDefect (p : ℕ) (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ)
    (N : ℕ) (l : Fin r) : MvPolynomial (Fin 2) κ :=
  f l - C (e l) * powAdditivityDefect κ (N / p ^ d l)

variable (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ) (N : ℕ)

lemma constantCoeff_subLeadingAdditivityDefect (h0 : ∀ l, constantCoeff (f l) = 0)
    (hE : ∀ l, e l ≠ 0 → p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l) (l : Fin r) :
    constantCoeff (subLeadingAdditivityDefect p d f e N l) = 0 := by
  unfold subLeadingAdditivityDefect
  by_cases he : e l = 0
  · simp [he, h0 l]
  · rw [map_sub, map_mul, constantCoeff_powAdditivityDefect _ (hE l he).2, h0 l, mul_zero, sub_zero]

lemma coeff_subLeadingAdditivityDefect_eq_zero (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → coeffPowRoot p (d l) (f l) m = AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m * e l)
    (l : Fin r) (n : Fin 2 →₀ ℕ) (hn : N ≤ p ^ d l * n.degree) : AddMonoidAlgebra.coeff (subLeadingAdditivityDefect p d f e N l) n = 0 := by
  have hpos : 0 < p ^ d l := pow_pos hp.out.pos _
  unfold subLeadingAdditivityDefect
  rw [MvPolynomial.coeff_sub, coeff_C_mul]
  rcases lt_or_eq_of_le hn with hlt | heqn
  · have h1 : AddMonoidAlgebra.coeff (f l) n = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change (f l).totalDegree < n.degree
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hN l) hlt)
    have h2 : AddMonoidAlgebra.coeff (powAdditivityDefect κ (N / p ^ d l)) n = 0 := by
      apply (isHomogeneous_powAdditivityDefect _).coeff_eq_zero
      have := Nat.mul_div_le N (p ^ d l)
      intro h; rw [h] at hlt; exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
    rw [h1, h2, mul_zero, sub_zero]
  · have hm : (p ^ d l • n).degree = N := by rw [map_nsmul, smul_eq_mul, heqn]
    have hx := hxe l _ hm
    rw [coeffPowRoot_prime_pow_smul] at hx
    rw [hx]
    by_cases he : e l = 0
    · rw [he]; ring
    · have hNd : N / p ^ d l = n.degree := by rw [heqn, Nat.mul_div_cancel_left _ hpos]
      have : AddMonoidAlgebra.coeff (powAdditivityDefect κ N) (p ^ d l • n) = AddMonoidAlgebra.coeff (powAdditivityDefect κ n.degree) n := by
        rw [heqn, show p ^ d l * n.degree = n.degree * p ^ d l from mul_comm _ _, ← powAdditivityDefect_pow_prime_pow,
          ← coeffPowRoot_pow, coeffPowRoot_prime_pow_smul, coeff_powAdditivityDefect_pow_prime_pow]
      rw [hNd, this]; ring

lemma totalDegree_subLeadingAdditivityDefect_le (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → coeffPowRoot p (d l) (f l) m = AddMonoidAlgebra.coeff (powAdditivityDefect κ N) m * e l) (l : Fin r) :
    p ^ d l * (subLeadingAdditivityDefect p d f e N l).totalDegree ≤ N - 1 := by
  by_cases hg : subLeadingAdditivityDefect p d f e N l = 0
  · rw [hg, totalDegree_zero, mul_zero]; exact Nat.zero_le _
  · obtain ⟨n, hn, hdeg⟩ := Desingularization.LogResolution.AdditivePolynomials.exists_mem_support_degree_eq_totalDegree _ hg
    by_contra hc
    exact (mem_support_iff.1 hn) (coeff_subLeadingAdditivityDefect_eq_zero d f e N hN hxe l n (by rw [hdeg]; omega))

variable (α : Fin r → ℕ → κ)

noncomputable def additiveCorrection (p : ℕ) : Polynomial κ :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1),
    Polynomial.C (α l i * e l ^ p ^ i) * Polynomial.X ^ (N / p ^ d l * p ^ i)

lemma evalAdditivePolynomial_subLeadingAdditivityDefect (γ : Polynomial κ) (heq : evalAdditivePolynomial p d α f = additivityDefect γ) :
    evalAdditivePolynomial p d α (subLeadingAdditivityDefect p d f e N) = additivityDefect (γ - additiveCorrection d e N α p) := by
  have hs : subLeadingAdditivityDefect p d f e N = f - fun l => C (e l) * powAdditivityDefect κ (N / p ^ d l) := rfl
  rw [hs, evalAdditivePolynomial_sub, heq, additivityDefect_sub]
  congr 1
  unfold evalAdditivePolynomial additiveCorrection
  rw [additivityDefect_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [additivityDefect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [additivityDefect_C_mul_X_pow, mul_pow, powAdditivityDefect_pow_prime_pow, algebraMap_eq, C_mul, C_pow]
  ring

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

end SubLeadingAdditivityDefect

section AnisotropicCoboundary

open MvPolynomial Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

namespace AdditiveNormalForm

lemma exists_eq_additivityDefect_of_evalAdditivePolynomial_eq {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}
    (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (hA : IsAnisotropicPrincipalPart p d α) :
    ∀ (N : ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ),
      (∀ l, p ^ d l * (f l).totalDegree ≤ N) → evalAdditivePolynomial p d α f = additivityDefect γ →
      (∀ l, constantCoeff (f l) = 0) →
      ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l, f l = additivityDefect (e l) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f γ hN heq h0
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · refine ⟨0, fun l => by simp, fun l => ?_⟩
    have ht : (f l).totalDegree = 0 := by
      have := hN l; rw [hN0] at this
      exact (Nat.mul_eq_zero.1 (Nat.le_zero.1 this)).resolve_left (pow_ne_zero _ hp.out.ne_zero)
    rw [totalDegree_eq_zero_iff_eq_C, ← constantCoeff_eq, h0 l, C_0] at ht
    rw [ht, Pi.zero_apply, additivityDefect_zero]
  · obtain ⟨e, hxe, hne⟩ := exists_coeffPowRoot_eq_coeff_powAdditivityDefect_mul d α hA f γ h0 N hN heq
    have hE : ∀ l, e l ≠ 0 → p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l := by
      intro l hl
      obtain ⟨m, hm, hx⟩ := hne l hl
      exact prime_pow_mul_div_eq_of_coeffPowRoot_ne_zero d f h0 N l m hm hx
    obtain ⟨e', he'0, he'⟩ := ih (N - 1) (by omega) (subLeadingAdditivityDefect p d f e N) (γ - additiveCorrection d e N α p)
      (totalDegree_subLeadingAdditivityDefect_le d f e N hN hxe) (evalAdditivePolynomial_subLeadingAdditivityDefect d f e N α γ heq) (constantCoeff_subLeadingAdditivityDefect d f e N h0 hE)
    refine ⟨fun l => e' l + Polynomial.C (e l) * Polynomial.X ^ (N / p ^ d l), fun l => ?_,
      fun l => ?_⟩
    · rw [Polynomial.coeff_add, he'0, Polynomial.coeff_C_mul_X_pow, zero_add]
      split_ifs with h
      · by_contra hl
        have := (hE l hl).2; omega
      · rfl
    · rw [additivityDefect_add, additivityDefect_C_mul_X_pow, ← he' l, subLeadingAdditivityDefect, sub_add_cancel]

end AdditiveNormalForm

theorem coboundaryOfAnisotropicImageCoboundary {p : ℕ} [Fact p.Prime] : CoboundaryOfAnisotropicImageCoboundary.{u} p := by
  intro κ _ _ r d α hA f γ heq h0
  exact exists_eq_additivityDefect_of_evalAdditivePolynomial_eq d α hA _ f γ (fun l => Finset.le_sup (f := fun l => p ^ d l * (f l).totalDegree)
    (Finset.mem_univ l)) heq h0

end Desingularization.LogResolution.AdditivePolynomials

end AnisotropicCoboundary

end AnisotropicCoboundary

section AnisotropicPrincipalPartNorm

open Finset Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem anisotropicPrincipalPartNormBound {p : ℕ} [Fact p.Prime] : AnisotropicPrincipalPartNormBound.{u} p := by
  intro κ _ _ j r u d α hu ha E _ _ φ e b hφ hob y l₀
  have : CharP E p := charP_of_injective_ringHom φ.injective p
  have hN : AnisotropicDescent.IsUltrametricAbsValue (fun x : E => ‖x‖) :=
    ⟨norm_nonneg, norm_zero, norm_one, IsUltrametricDist.norm_add_le_max, norm_mul⟩
  have hφ' : ∀ c, ‖φ c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hφ c hc).le
  obtain ⟨hexp, hon⟩ := hob
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hw := (hon 0 (fun _ => ⟨0, hp0⟩)).2
  refine AnisotropicDescent.pow_pow_le_of_isAnisotropicSystem φ hN hφ' hu b hexp (fun a Q => (hon a Q).1) hw (∑ l, d l) (Fin r) Unit d
    (fun l _ => α l (d l)) (fun l => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
    (fun x hx => ha x (hx ())) y _ (norm_nonneg _) (fun _ => le_rfl) l₀

end Desingularization.LogResolution.AdditivePolynomials

end AnisotropicPrincipalPartNorm

section AdditivePolynomialNorm

open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma norm_sum_lt_of_forall_norm_lt {E : Type u} [NormedField E] [IsUltrametricDist E] {ι : Type*} (s : Finset ι)
    (f : ι → E) (M : ℝ) (hM : 0 < M) (h : ∀ i ∈ s, ‖f i‖ < M) : ‖∑ i ∈ s, f i‖ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi)))

lemma norm_le_one_of_norm_evalAdditivePolynomial_le_one {p : ℕ} (hp : 1 < p) {κ E : Type u} [Field κ] [NormedField E] [IsUltrametricDist E]
    [Algebra κ E] {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (hφ : ∀ c, ‖algebraMap κ E c‖ ≤ 1)
    (hAN : ∀ (y : Fin r → E) l₀, ‖y l₀‖ ^ p ^ d l₀ ≤
      ‖∑ l, algebraMap κ E (α l (d l)) * y l ^ p ^ d l‖)
    (y : Fin r → E) (hy : ‖evalAdditivePolynomial p d α y‖ ≤ 1) : ∀ l, ‖y l‖ ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨l₁, hl₁⟩ := hcon
  set P := ∑ l, algebraMap κ E (α l (d l)) * y l ^ p ^ d l with hPdef
  set R := ∑ l, ∑ i ∈ range (d l), algebraMap κ E (α l i) * y l ^ p ^ i with hRdef
  have hs : evalAdditivePolynomial p d α y = R + P := by
    simp only [evalAdditivePolynomial, R, P, ← sum_add_distrib, sum_range_succ]
  have hP1 : 1 < ‖P‖ :=
    lt_of_lt_of_le (one_lt_pow₀ hl₁ (pow_ne_zero _ (by omega))) (hAN y l₁)
  have hR : ‖R‖ < ‖P‖ := by
    refine norm_sum_lt_of_forall_norm_lt _ _ _ (by linarith) fun l _ => norm_sum_lt_of_forall_norm_lt _ _ _ (by linarith) fun i hi => ?_
    have ht : ‖algebraMap κ E (α l i) * y l ^ p ^ i‖ ≤ ‖y l‖ ^ p ^ i := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hφ _)
    refine lt_of_le_of_lt ht ?_
    by_cases hyl : ‖y l‖ ≤ 1
    · exact lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hyl) hP1
    · push_neg at hyl
      exact lt_of_lt_of_le (pow_lt_pow_right₀ hyl (Nat.pow_lt_pow_right hp (mem_range.mp hi)))
        (hAN y l)
  have hRP : ‖R + P‖ = ‖P‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hR.ne, max_eq_right hR.le]
  rw [hs, hRP] at hy
  linarith

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end AdditivePolynomialNorm

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
variable {p : ℕ} [Fact p.Prime]

theorem characterSplitsAnisotropically_of_prime : CharacterSplitsAnisotropically.{u} p :=
  characterSplitsAnisotropically polyMapToAnisotropicKernelEqZero additivePolynomialNormalForm coboundaryOfAnisotropicImageCoboundary unipotentCoordinateTower_properties

theorem woundnessInvariance : WoundFrames.WoundnessInvariance.{u} p :=
  woundnessInvariance_of_characterSplitsAnisotropically unipotentCoordinateTower_properties existsIntegralCharacterVanishingOnStabilizer characterSplitsAnisotropically_of_prime polyMapToAnisotropicKernelEqZero

end Desingularization.LogResolution.AdditivePolynomials
