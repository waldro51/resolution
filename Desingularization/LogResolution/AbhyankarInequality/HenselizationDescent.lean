module

public import Desingularization.LogResolution.AbhyankarInequality.HenselizationAndAbhyankar
public import Desingularization.LogResolution.AbhyankarInequality.DerivationCoeffPolynomial
public import Desingularization.LogResolution.AbhyankarInequality.CloseApproximation
public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Desingularization.LogResolution.AbhyankarInequality.ArtinSchreierTypeFourPoint
public import Desingularization.LogResolution.ValuationCharts.ChartProperties

@[expose] public section

section DerivationExtension

section DerivationBounds

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DerivationExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem aeval_mem_of_le (C E : IntermediateField k Ω) (hCE : C ≤ E) (T : Ω) (hT : T ∈ E)
    (P : Polynomial C) : aeval T P ∈ E := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]; exact mul_mem (hCE c.2) (pow_mem hT n)

theorem exists_eq_div_of_mem_sup_adjoin (C : IntermediateField k Ω) (T x : Ω) (hx : x ∈ C ⊔ k⟮T⟯) :
    ∃ P Q : Polynomial C, x = aeval T P / aeval T Q := by
  rw [← restrictScalars_adjoin_eq_sup] at hx
  exact (mem_adjoin_simple_iff C x).1 hx

theorem transcendental_of_not_mem (C : IntermediateField k Ω) [IsAlgClosed C] (T : Ω) (hT : T ∉ C) :
    Transcendental C T := by
  intro halg
  have hi := halg.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C T h1
  exact hT (hc ▸ c.2)

theorem valuation_aeval_derivative_mul_le (w : Valuation Ω ℝ≥0) (C : IntermediateField k Ω) [IsAlgClosed C] (T : Ω)
    (ρ : ℝ≥0) (hρ : ∀ c ∈ C, ρ ≤ w (T - c)) (P : Polynomial C) :
    w (aeval T (derivative P)) * ρ ≤ w (aeval T P) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0]; simp
  have hdeg : P.degree ≠ 0 := by
    intro hd; exact h0 (natDegree_eq_of_degree_eq_some hd)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root P hdeg
  set Q := P /ₘ (X - Polynomial.C τ)
  have hPQ : (X - Polynomial.C τ) * Q = P := mul_divByMonic_eq_iff_isRoot.2 hτ
  have hQd : Q.natDegree < n := by
    rw [natDegree_divByMonic P (monic_X_sub_C τ), natDegree_X_sub_C]; omega
  have ihQ := ih _ hQd Q rfl
  rw [← hPQ, derivative_mul]
  simp only [derivative_X, derivative_C, sub_zero, one_mul, map_add, map_mul,
    map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
  have hτρ := hρ τ τ.2
  set A := aeval T Q
  set B := (T - (τ : Ω)) * aeval T (derivative Q)
  have hA : w A * ρ ≤ w (T - τ) * w A := by rw [mul_comm]; exact mul_le_mul' hτρ le_rfl
  have hB : w B * ρ ≤ w (T - τ) * w A := by
    simp only [B, map_mul, mul_assoc]; exact mul_le_mul' le_rfl ihQ
  calc w (A + B) * ρ ≤ max (w A) (w B) * ρ := mul_le_mul' (w.map_add _ _) le_rfl
    _ ≤ w (T - τ) * w A := by
      rcases le_total (w A) (w B) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem valuation_derivation_mul_le (w : Valuation Ω ℝ≥0) (C K : IntermediateField k Ω) [IsAlgClosed C]
    (hCK : C ≤ K) (T : Ω) (hTK : T ∈ K) (ρ : ℝ≥0) (hρ : ∀ c ∈ C, ρ ≤ w (T - c))
    (hgen : ∀ x ∈ K, ∃ P Q : Polynomial C, x = aeval T P / aeval T Q)
    (δ : Derivation k K Ω)
    (hδ : ∀ (x : K) (P : Polynomial C), (x : Ω) = aeval T P → δ x = aeval T (derivative P))
    (a : K) : w (δ a) * ρ ≤ w (a : Ω) := by
  obtain ⟨P, Q, ha⟩ := hgen a a.2
  by_cases hq : aeval T Q = 0
  · have : a = 0 := Subtype.ext (by rw [ha, hq, div_zero]; rfl)
    subst this; simp
  let pK : K := ⟨aeval T P, aeval_mem_of_le C K hCK T hTK P⟩
  let qK : K := ⟨aeval T Q, aeval_mem_of_le C K hCK T hTK Q⟩
  have hapq : a * qK = pK := Subtype.ext (by
    simp only [MulMemClass.coe_mul, pK, qK]; rw [ha]; field_simp)
  have e := congrArg δ hapq
  rw [δ.leibniz, hδ qK Q rfl, hδ pK P rfl] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  have hPa : aeval T P = (a : Ω) * aeval T Q := by rw [ha]; field_simp
  have key : aeval T Q * δ a = aeval T (derivative P) - a * aeval T (derivative Q) := by
    simp only [qK] at e; linear_combination e
  have hqpos : 0 < w (aeval T Q) := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hq)
  refine le_of_mul_le_mul_left ?_ hqpos
  calc w (aeval T Q) * (w (δ a) * ρ) = w (aeval T Q * δ a) * ρ := by rw [map_mul]; ring
    _ = w (aeval T (derivative P) - a * aeval T (derivative Q)) * ρ := by rw [key]
    _ ≤ max (w (aeval T (derivative P))) (w (a * aeval T (derivative Q))) * ρ :=
        mul_le_mul' (w.map_sub _ _) le_rfl
    _ ≤ w (aeval T Q) * w (a : Ω) := by
      have h1 := valuation_aeval_derivative_mul_le w C T ρ hρ P
      have h2 := valuation_aeval_derivative_mul_le w C T ρ hρ Q
      rw [hPa, map_mul] at h1
      rcases le_total (w (aeval T (derivative P))) (w (a * aeval T (derivative Q))) with h | h
      · rw [max_eq_right h, map_mul, mul_assoc, mul_comm (w (aeval T Q))]
        exact mul_le_mul' le_rfl h2
      · rw [max_eq_left h, mul_comm (w (aeval T Q))]; exact h1

theorem exists_derivation_eq_derivative_aeval (C K : IntermediateField k Ω) (hCK : C ≤ K) (T : Ω) (hTK : T ∈ K)
    (hT : Transcendental C T) (hgen : ∀ x ∈ K, ∃ P Q : Polynomial C, x = aeval T P / aeval T Q) :
    ∃ δ : Derivation k K Ω, (∀ c : K, (c : Ω) ∈ C → δ c = 0) ∧ (∀ x : K, δ x ∈ K) ∧
      (∀ (x : K) (P : Polynomial C), (x : Ω) = aeval T P → δ x = aeval T (derivative P)) := by
  let _ : Algebra C K := (inclusion hCK).toRingHom.toAlgebra
  have tkCK : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tCKΩ : IsScalarTower C K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T' : K := ⟨T, hTK⟩
  have hcoe : ∀ P : Polynomial C, ((aeval T' P : K) : Ω) = aeval T P := fun P => by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply]; rfl
  let _ : Algebra (Polynomial C) K := (aeval T' : Polynomial C →ₐ[C] K).toRingHom.toAlgebra
  have hpol : ∀ P : Polynomial C, algebraMap (Polynomial C) K P = aeval T' P := fun _ => rfl
  have tCPK : IsScalarTower C (Polynomial C) K :=
    IsScalarTower.of_algebraMap_eq fun c => by rw [hpol]; exact ((aeval T').commutes c).symm
  have hinj : Function.Injective (algebraMap (Polynomial C) K) := by
    intro P Q hPQ
    apply (transcendental_iff_injective.1 hT)
    rw [← hcoe, ← hcoe]; exact congrArg Subtype.val hPQ
  have : FaithfulSMul (Polynomial C) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing (Polynomial C) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨P, Q, h⟩ := hgen z z.2
    exact ⟨P, Q, Subtype.ext (by rw [IntermediateField.coe_div, hpol, hpol, hcoe, hcoe]; exact h)⟩
  have : Algebra.FormallyEtale (Polynomial C) K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial C))
  let D₀ : Derivation C (Polynomial C) K := Polynomial.mkDerivation C (1 : K)
  obtain ⟨D₁, hD₁⟩ := exists_derivation_extend_of_formallyEtale (R := C) (S := Polynomial C) (T := K) (M := K) D₀
  let δ : Derivation k K Ω := (Algebra.linearMap K Ω).compDer (D₁.restrictScalars k)
  have hδ : ∀ x, δ x = ((D₁ x : K) : Ω) := fun _ => rfl
  have hval : ∀ P : Polynomial C, D₁ (aeval T' P) = aeval T' (derivative P) := fun P => by
    rw [← hpol, hD₁, Polynomial.mkDerivation_apply, Algebra.smul_def, mul_one]; rfl
  refine ⟨δ, fun c hc => ?_, fun x => by rw [hδ]; exact (D₁ x).2, fun x P hx => ?_⟩
  · have : c = algebraMap C K ⟨c, hc⟩ := Subtype.ext rfl
    rw [hδ, this, D₁.map_algebraMap]; rfl
  · have : x = aeval T' P := Subtype.ext (by rw [hcoe]; exact hx)
    rw [hδ, this, hval, hcoe]

end Desingularization.LogResolution.Henselization.DerivationExtension

end DerivationBounds

section DerivationSeparability

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DerivationExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable (C F : IntermediateField k Ω) (hCF : C ≤ F) (D : Derivation k F Ω) (S : F)
  (hDC : ∀ a : F, (a : Ω) ∈ C → D a = 0)
include hCF hDC

theorem derivation_apply_eq_aeval_derivative_mul (P : Polynomial C) (x : F) (hx : (x : Ω) = aeval (S : Ω) P) :
    D x = aeval (S : Ω) (derivative P) * D S := by
  induction P using Polynomial.induction_on' generalizing x with
  | add p q hp hq =>
    let x₁ : F := ⟨aeval (S : Ω) p, aeval_mem_of_le C F hCF S S.2 p⟩
    let x₂ : F := ⟨aeval (S : Ω) q, aeval_mem_of_le C F hCF S S.2 q⟩
    have : x = x₁ + x₂ := Subtype.ext (by rw [hx, map_add]; rfl)
    rw [this, map_add, hp x₁ rfl, hq x₂ rfl, derivative_add, map_add, add_mul]
  | monomial n c =>
    let c' : F := ⟨c, hCF c.2⟩
    have : x = c' * S ^ n := Subtype.ext (by rw [hx, aeval_monomial]; rfl)
    rw [this, D.leibniz, D.leibniz_pow, hDC c' c.2, smul_zero, add_zero, derivative_monomial,
      aeval_monomial]
    rcases n with _ | n
    · simp
    · simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      push_cast
      ring

theorem exists_derivation_apply_eq_mul (a : F) (ha : (a : Ω) ∈ C ⊔ k⟮(S : Ω)⟯) :
    ∃ r ∈ C ⊔ k⟮(S : Ω)⟯, D a = r * D S := by
  set K := C ⊔ k⟮(S : Ω)⟯
  have hCK : C ≤ K := le_sup_left
  have hSK : (S : Ω) ∈ K := (le_sup_right : k⟮(S : Ω)⟯ ≤ K) (mem_adjoin_simple_self k _)
  obtain ⟨P, Q, hPQ⟩ := exists_eq_div_of_mem_sup_adjoin C S a ha
  by_cases hq : aeval (S : Ω) Q = 0
  · refine ⟨0, zero_mem _, ?_⟩
    have : a = 0 := Subtype.ext (by rw [hPQ, hq, div_zero]; rfl)
    rw [this]; simp
  let pF : F := ⟨aeval (S : Ω) P, aeval_mem_of_le C F hCF S S.2 P⟩
  let qF : F := ⟨aeval (S : Ω) Q, aeval_mem_of_le C F hCF S S.2 Q⟩
  have hapq : a * qF = pF := Subtype.ext (by
    simp only [MulMemClass.coe_mul, pF, qF]; rw [hPQ]; field_simp)
  have e := congrArg D hapq
  rw [D.leibniz, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC Q qF rfl, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC P pF rfl] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  refine ⟨(aeval (S : Ω) (derivative P) - a * aeval (S : Ω) (derivative Q)) / aeval (S : Ω) Q,
    div_mem (sub_mem (aeval_mem_of_le C K hCK _ hSK _) (mul_mem ha (aeval_mem_of_le C K hCK _ hSK _)))
      (aeval_mem_of_le C K hCK _ hSK _), ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hq]
  simp only [qF] at e
  linear_combination e

theorem exists_eq_pow_of_derivation_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed C] (a : F)
    (ha : (a : Ω) ∈ C ⊔ k⟮(S : Ω)⟯) (hDa : D a = 0) (hDS : D S ≠ 0) :
    ∃ b ∈ C ⊔ k⟮(S : Ω)⟯, (a : Ω) = b ^ p := by
  set K := C ⊔ k⟮(S : Ω)⟯
  have hCK : C ≤ K := le_sup_left
  have hSK : (S : Ω) ∈ K := (le_sup_right : k⟮(S : Ω)⟯ ≤ K) (mem_adjoin_simple_self k _)
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨P, Q, hPQ⟩ := exists_eq_div_of_mem_sup_adjoin C S a ha
  by_cases hq : aeval (S : Ω) Q = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hPQ, hq, div_zero, zero_pow hp0]
  let pF : F := ⟨aeval (S : Ω) P, aeval_mem_of_le C F hCF S S.2 P⟩
  let qF : F := ⟨aeval (S : Ω) Q, aeval_mem_of_le C F hCF S S.2 Q⟩
  have hapq : a * qF = pF := Subtype.ext (by
    simp only [MulMemClass.coe_mul, pF, qF]; rw [hPQ]; field_simp)
  have e := congrArg D hapq
  rw [D.leibniz, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC Q qF rfl, derivation_apply_eq_aeval_derivative_mul C F hCF D S hDC P pF rfl, hDa] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_zero, add_zero] at e
  have hPa : aeval (S : Ω) P = (a : Ω) * aeval (S : Ω) Q := by rw [hPQ]; field_simp
  have h2 : aeval (S : Ω) (derivative P) - a * aeval (S : Ω) (derivative Q) = 0 := by
    have : (aeval (S : Ω) (derivative P) - a * aeval (S : Ω) (derivative Q)) * D S = 0 := by
      linear_combination -e
    exact (mul_eq_zero.1 this).resolve_right hDS
  have hSC : (S : Ω) ∉ C := fun h => hDS (hDC S h)
  have hTr := transcendental_of_not_mem C (S : Ω) hSC
  have hzero : derivative P * Q - P * derivative Q = 0 := by
    apply transcendental_iff_injective.1 hTr
    rw [map_zero]
    simp only [map_sub, map_mul]
    linear_combination (aeval (S : Ω) Q) * h2 - (aeval (S : Ω) (derivative Q)) * hPa
  haveI : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  set R := P * Q ^ (m + 1)
  have hQ0 : Q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have hcast : ((m : C) + 1) = -1 := by
    have := CharP.cast_eq_zero C (m + 2); push_cast at this; linear_combination this
  have hR : derivative R = 0 := by
    have : Q * derivative R = 0 := by
      calc Q * derivative R = Q * (derivative P * Q ^ (m + 1) +
            P * (Polynomial.C ((m : C) + 1) * Q ^ m * derivative Q)) := by
            simp only [R, derivative_mul, derivative_pow_succ]
        _ = Q ^ (m + 1) * (derivative P * Q - P * derivative Q) := by
            rw [hcast, map_neg, map_one]; ring
        _ = 0 := by rw [hzero, mul_zero]
    exact (mul_eq_zero.1 this).resolve_left hQ0
  have hexp : expand C (m + 2) (contract (m + 2) R) = R := expand_contract (m + 2) hR hp0
  set R₁ := (contract (m + 2) R).map ((frobeniusEquiv C (m + 2)).symm : C →+* C)
  have hR1 : R = R₁ ^ (m + 2) := by rw [← hexp]; exact polynomial_expand_eq C (m + 2) _
  refine ⟨aeval (S : Ω) R₁ / aeval (S : Ω) Q,
    div_mem (aeval_mem_of_le C K hCK _ hSK _) (aeval_mem_of_le C K hCK _ hSK _), ?_⟩
  calc (a : Ω) = aeval (S : Ω) P / aeval (S : Ω) Q := hPQ
    _ = aeval (S : Ω) R / aeval (S : Ω) Q ^ (m + 2) := by
        simp only [R, map_mul, map_pow]; field_simp; ring
    _ = _ := by rw [hR1, map_pow, div_pow]

end

theorem isSeparable_sup_adjoin_of_derivation_ne_zero (p : ℕ) [Fact p.Prime] [CharP k p] (C F : IntermediateField k Ω)
    (D : Derivation k F Ω) (S T : F) (hC : IsAlgClosed C) (hCF : C ≤ F)
    (hDC : ∀ a : F, (a : Ω) ∈ C → D a = 0) (hDS : D S ≠ 0)
    (hint : IsIntegral (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω)) :
    IsSeparable (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω) := by
  set K : IntermediateField k Ω := C ⊔ k⟮(S : Ω)⟯
  have hKF : K ≤ F := sup_le hCF (adjoin_simple_le_iff.2 S.2)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_contra hns
  set m := minpoly K (T : Ω)
  have hirr := minpoly.irreducible hint
  have hmon : m.Monic := minpoly.monic hint
  have hm' : derivative m = 0 := by
    by_contra h; exact hns ((separable_iff_derivative_ne_zero hirr).2 h)
  set φ : K →+* F := (inclusion hKF).toRingHom
  set pF := m.map φ
  set N := m.natDegree
  have hpT : eval T pF = 0 := Subtype.ext (by rw [coe_eval_map_inclusion]; simp [m])
  have hpF' : derivative pF = 0 := by rw [derivative_map, hm', Polynomial.map_zero]
  have hPd : eval (T : Ω) (derivationCoeffPolynomial D pF) = 0 := by
    have := derivation_apply_eval D pF T
    rw [hpT, hpF', eval_zero, map_zero] at this
    simpa using this.symm
  have hr : ∀ n, ∃ r : K, D (pF.coeff n) = (r : Ω) * D S := fun n => by
    obtain ⟨r, hrK, hr⟩ := exists_derivation_apply_eq_mul C F hCF D S hDC (pF.coeff n)
      (by rw [coeff_map]; exact (m.coeff n).2)
    exact ⟨⟨r, hrK⟩, hr⟩
  choose r hr using hr
  have hdegF : pF.natDegree = N := natDegree_map_eq_of_injective φ.injective m
  have htop : D (pF.coeff N) = 0 := by
    rw [coeff_map, hmon.coeff_natDegree, map_one, D.map_one_eq_zero]
  have hsum : eval (T : Ω) (derivationCoeffPolynomial D pF) = (∑ n ∈ Finset.range N, (r n : Ω) * (T : Ω) ^ n) * D S := by
    unfold derivationCoeffPolynomial
    rw [Polynomial.sum_over_range' _ (fun n => by simp) (N + 1) (by omega), eval_finsetSum,
      Finset.sum_range_succ, Finset.sum_mul]
    simp only [eval_monomial, htop, zero_mul, add_zero, hr]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hrsum : ∑ n ∈ Finset.range N, (r n : Ω) * (T : Ω) ^ n = 0 := by
    rw [hPd] at hsum; exact (mul_eq_zero.1 hsum.symm).resolve_right hDS
  set q : Polynomial K := ∑ n ∈ Finset.range N, monomial n (r n)
  have hqa : aeval (T : Ω) q = 0 := by
    simp only [q, map_sum, aeval_monomial, IntermediateField.algebraMap_apply]; exact hrsum
  have hqc : ∀ j, q.coeff j = if j < N then r j else 0 := by
    intro j; simp only [q, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
  have hqdeg : q.degree < N := (degree_lt_iff_coeff_zero q N).2 fun j hj => by
    rw [hqc, if_neg (by omega)]
  have hq0 : q = 0 := by
    by_contra hne
    have := minpoly.degree_le_of_ne_zero K (T : Ω) hne hqa
    rw [degree_eq_natDegree hmon.ne_zero] at this
    exact lt_irrefl _ (this.trans_lt hqdeg)
  have hD0 : ∀ j, D (pF.coeff j) = 0 := by
    intro j
    rcases lt_trichotomy j N with h | h | h
    · have := congrArg (fun f => AddMonoidAlgebra.coeff f j) hq0
      simp only [hqc, if_pos h, coeff_zero] at this
      rw [hr j, this]; simp
    · rw [h]; exact htop
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hpow : ∀ j, ∃ b : K, m.coeff j = b ^ p := by
    intro j
    obtain ⟨b, hbK, hb⟩ := exists_eq_pow_of_derivation_eq_zero C F hCF D S hDC p (pF.coeff j)
      (by rw [coeff_map]; exact (m.coeff j).2) (hD0 j) hDS
    refine ⟨⟨b, hbK⟩, Subtype.ext ?_⟩
    rw [coeff_map] at hb
    exact hb
  have hlift : contract p m ∈ lifts (frobenius K p) := (lifts_iff_coeff_lifts _).2 fun j => by
    rw [coeff_contract hp0]
    obtain ⟨b, hb⟩ := hpow (j * p)
    exact ⟨b, by rw [frobenius_def, hb]⟩
  obtain ⟨g, hg⟩ := (mem_lifts _).1 hlift
  have hmg : m = g ^ p := by
    calc m = expand K p (contract p m) := (expand_contract p hm' hp0).symm
      _ = expand K p (map (frobenius K p) g) := by rw [hg]
      _ = map (frobenius K p) (expand K p g) := map_expand.symm
      _ = g ^ p := map_frobenius_expand p g
  have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hsplit : m = g ^ (p - 1) * g := by
    rw [hmg, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hgu : IsUnit g := by
    rcases hirr.isUnit_or_isUnit hsplit with h | h
    · exact (isUnit_pow_iff (by omega)).1 h
    · exact h
  exact hirr.not_isUnit (show IsUnit m by rw [hmg]; exact hgu.pow p)

end Desingularization.LogResolution.Henselization.DerivationExtension

end DerivationSeparability

section DerivationExtension

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization

theorem existsDerivationByCoordinate_of_henselizationBasicProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOn k Ω w) (hHBasic : HenselizationBasicProperties k Ω w) :
    ExistsDerivationByCoordinate k Ω w := by
  intro C F T hC hF hρ
  set K : IntermediateField k Ω := C ⊔ k⟮T⟯
  set ρ := LocalMonomialization.valDist w T C
  have hKF : K ≤ F := fun x hx => by
    rw [← SetLike.mem_coe, hF]; exact (hHBasic K).2.1 hx
  have hsep : ∀ a ∈ F, IsSeparable K a := fun a ha => by
    rw [← SetLike.mem_coe, hF] at ha; exact ha.1
  have hcl : ∀ a ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K, w (a - c) < ε := fun a ha => by
    rw [← SetLike.mem_coe, hF] at ha; exact ha.2
  have hρle : ∀ c ∈ C, ρ ≤ w (T - c) := fun c hc =>
    ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : C)
  have hTC : T ∉ C := fun h => by
    have := hρle T h; rw [sub_self, map_zero] at this; exact hρ.ne' (le_antisymm this zero_le)
  have hTr := DerivationExtension.transcendental_of_not_mem C T hTC
  have hCK : C ≤ K := le_sup_left
  have hTK : T ∈ K := (le_sup_right : k⟮T⟯ ≤ K) (mem_adjoin_simple_self k T)
  have hgen : ∀ x ∈ K, ∃ P Q : Polynomial C, x = aeval T P / aeval T Q :=
    fun x hx => DerivationExtension.exists_eq_div_of_mem_sup_adjoin C T x hx
  obtain ⟨δ, hδC, hδK, hδP⟩ := DerivationExtension.exists_derivation_eq_derivative_aeval C K hCK T hTK hTr hgen
  obtain ⟨hex, -⟩ := DerivationExtension.derivation_extends_unique_of_isSeparable hKF hsep
  obtain ⟨D, hD⟩ := hex δ
  have hbK : ∀ a : K, w (δ a) * ρ ≤ w (a : Ω) :=
    DerivationExtension.valuation_derivation_mul_le w C K hCK T hTK ρ hρle hgen δ hδP
  refine ⟨D, fun a ha => ?_, fun a ha => ?_, fun a => ?_, fun a => ?_⟩
  · have : a = ⟨((⟨a, hCK ha⟩ : K) : Ω), hKF (hCK ha)⟩ := rfl
    rw [this, hD]; exact hδC _ ha
  · have : a = ⟨((⟨T, hTK⟩ : K) : Ω), hKF hTK⟩ := Subtype.ext ha
    rw [this, hD, hδP _ X (by simp)]; simp
  · exact DerivationExtension.derivation_apply_mem_of_isSeparable hKF D a (hsep a a.2) F le_rfl fun b => by rw [hD]; exact hKF (hδK b)
  · have hM : ∀ b : K, w (D ⟨b, hKF b.2⟩) ≤ ρ⁻¹ * w (b : Ω) := fun b => by
      rw [hD, le_inv_mul_iff₀ hρ, mul_comm]; exact hbK b
    have := DerivationExtension.valuation_apply_le_of_isSeparable w hKF D ρ⁻¹ hM a (hsep a a.2) (hcl a a.2)
    rw [le_inv_mul_iff₀ hρ, mul_comm] at this
    exact this

theorem separableOfDerivationNeZero_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w) :
    SeparableOfDerivationNeZero k Ω := by
  intro C F D S T hC hCF hDC hDS hint
  exact DerivationExtension.isSeparable_sup_adjoin_of_derivation_ne_zero p C F D S T hC hCF hDC hDS hint

end Desingularization.LogResolution.Henselization

end DerivationExtension

end DerivationExtension

section ArtinSchreierReduction

section ArtinSchreierImage

open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem eq_of_pow_pow_eq {j : ℕ} {a b : C} (h : a ^ p ^ j = b ^ p ^ j) : a = b := by
  have : (a - b) ^ p ^ j = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp this)

variable (p) in
noncomputable def pPowRoot (j : ℕ) (x : C) : C :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_pow (j : ℕ) (x : C) : pPowRoot p j x ^ p ^ j = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_add (j : ℕ) (x y : C) : pPowRoot p j (x + y) = pPowRoot p j x + pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, add_pow_char_pow, pPowRoot_pow, pPowRoot_pow])

theorem pPowRoot_zero (j : ℕ) : pPowRoot p j (0 : C) = 0 :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, zero_pow (pow_ne_zero _ hp.out.ne_zero)])

theorem pPowRoot_sub (j : ℕ) (x y : C) : pPowRoot p j (x - y) = pPowRoot p j x - pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, sub_pow_char_pow, pPowRoot_pow, pPowRoot_pow])

theorem pPowRoot_succ_pow_char (j : ℕ) (x : C) : pPowRoot p (j + 1) (x ^ p) = pPowRoot p j x :=
  eq_of_pow_pow_eq (j := j + 1) (by rw [pPowRoot_pow, pow_succ, pow_mul, pPowRoot_pow])

variable (p) in
noncomputable def artinSchreierImage (C : Type u) [Field C] [CharP C p] : AddSubgroup C[X] :=
  ((frobenius C[X] p : C[X] →+* C[X]).toAddMonoidHom - AddMonoidHom.id C[X]).range

theorem mem_artinSchreierImage_iff {Q : C[X]} : Q ∈ artinSchreierImage p C ↔ ∃ R : C[X], R ^ p - R = Q := by
  simp [artinSchreierImage, frobenius_def]

theorem pow_sub_self_mem_artinSchreierImage (R : C[X]) : R ^ p - R ∈ artinSchreierImage p C := mem_artinSchreierImage_iff.mpr ⟨R, rfl⟩

theorem C_mem_artinSchreierImage (a : C) : Polynomial.C a ∈ artinSchreierImage p C := by
  have hdeg : degree (X ^ p - X - Polynomial.C a : C[X]) ≠ 0 := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · exact_mod_cast hp.out.ne_zero
    · calc degree (X + Polynomial.C a) ≤ 1 := by
            refine (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by norm_num)))
        _ < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact mem_artinSchreierImage_iff.mpr ⟨Polynomial.C x, by rw [← C_pow, ← C_sub, hx]⟩

theorem monomial_sub_monomial_mem_artinSchreierImage (i : ℕ) : ∀ (j : ℕ) (b : C), monomial (i * p ^ j) (b ^ p ^ j) - monomial i b ∈ artinSchreierImage p C := by
  intro j
  induction j with
  | zero => intro b; simp
  | succ j ih =>
    intro b
    have h1 : monomial (i * p ^ (j + 1)) (b ^ p ^ (j + 1)) = (monomial (i * p ^ j) (b ^ p ^ j)) ^ p := by
      rw [monomial_pow, pow_succ, ← mul_assoc, pow_mul]
    have := add_mem (pow_sub_self_mem_artinSchreierImage (p := p) (monomial (i * p ^ j) (b ^ p ^ j))) (ih b)
    rw [h1]; convert this using 1; abel

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

end ArtinSchreierImage

section ArtinSchreierReducedForm

open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

variable (p) in
noncomputable def rootSumCoeff (N i : ℕ) (S : C[X]) : C :=
  ∑ j ∈ Finset.range (N + 1), pPowRoot p j (S.coeff (i * p ^ j))

variable (p) in
open Classical in
noncomputable def reducedCoeff (N i : ℕ) (S : C[X]) : C := if p ∣ i ∨ N < i then 0 else rootSumCoeff p N i S

variable (p) in
noncomputable def artinSchreierReducedForm (N : ℕ) (S : C[X]) : C[X] :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i S) * X ^ i

theorem rootSumCoeff_add (N i : ℕ) (S T : C[X]) : rootSumCoeff p N i (S + T) = rootSumCoeff p N i S + rootSumCoeff p N i T := by
  simp [rootSumCoeff, coeff_add, pPowRoot_add, Finset.sum_add_distrib]

theorem rootSumCoeff_sub (N i : ℕ) (S T : C[X]) : rootSumCoeff p N i (S - T) = rootSumCoeff p N i S - rootSumCoeff p N i T := by
  simp [rootSumCoeff, coeff_sub, pPowRoot_sub, Finset.sum_sub_distrib]

theorem reducedCoeff_add (N i : ℕ) (S T : C[X]) : reducedCoeff p N i (S + T) = reducedCoeff p N i S + reducedCoeff p N i T := by
  unfold reducedCoeff; split_ifs <;> simp [rootSumCoeff_add]

theorem artinSchreierReducedForm_add (N : ℕ) (S T : C[X]) : artinSchreierReducedForm p N (S + T) = artinSchreierReducedForm p N S + artinSchreierReducedForm p N T := by
  simp only [artinSchreierReducedForm, ← Finset.sum_add_distrib, reducedCoeff_add, C_add, add_mul]

variable (p) in
noncomputable def artinSchreierReducedFormHom (N : ℕ) : C[X] →+ C[X] := AddMonoidHom.mk' (artinSchreierReducedForm p N) (artinSchreierReducedForm_add N)

theorem eq_and_eq_of_mul_pow_eq {i i' j j' : ℕ} (hi : ¬ p ∣ i) (hi' : ¬ p ∣ i') (h : i * p ^ j = i' * p ^ j') :
    i = i' ∧ j = j' := by
  have h0 : i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero p)
  have h0' : i' ≠ 0 := fun h0 => hi' (h0 ▸ dvd_zero p)
  have hpp : ∀ j, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.out.ne_zero
  have hv := congrArg (multiplicity p) h
  rw [Nat.multiplicity_mul h0 (hpp j), Nat.multiplicity_mul h0' (hpp j'), Nat.multiplicity_prime_pow,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hi, multiplicity_eq_zero_of_not_dvd hi'] at hv
  simp only [zero_add] at hv
  subst hv
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hpp j)) h, rfl⟩

theorem artinSchreierReducedForm_C (N : ℕ) (a : C) : artinSchreierReducedForm p N (Polynomial.C a) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold reducedCoeff; split_ifs with h
  · simp
  · have hi : i ≠ 0 := fun h0 => h (Or.inl (h0 ▸ dvd_zero p))
    have : rootSumCoeff p N i (Polynomial.C a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C, if_neg (mul_ne_zero hi (pow_ne_zero _ hp.out.ne_zero)), pPowRoot_zero]
    simp [this]

theorem artinSchreierReducedForm_monomial {N i₀ j₀ : ℕ} (hi₀ : ¬ p ∣ i₀) (hN : i₀ * p ^ j₀ ≤ N) (a : C) :
    artinSchreierReducedForm p N (monomial (i₀ * p ^ j₀) a) = monomial i₀ (pPowRoot p j₀ a) := by
  have hi0 : i₀ ≠ 0 := fun h0 => hi₀ (h0 ▸ dvd_zero p)
  have hle : i₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
  have hj : j₀ < N + 1 := by
    have h1 : j₀ < p ^ j₀ := Nat.lt_pow_self hp.out.one_lt
    have h2 : p ^ j₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi0)
    omega
  unfold artinSchreierReducedForm
  rw [Finset.sum_eq_single i₀]
  · have : reducedCoeff p N i₀ (monomial (i₀ * p ^ j₀) a) = pPowRoot p j₀ a := by
      unfold reducedCoeff; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hi₀, by omega⟩)]
      unfold rootSumCoeff
      rw [Finset.sum_eq_single j₀]
      · rw [coeff_monomial_apply, if_pos rfl]
      · intro j _ hj'
        rw [coeff_monomial_apply, if_neg, pPowRoot_zero]
        intro h
        exact hj' ((Nat.pow_right_injective hp.out.two_le)
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi0) h)).symm
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [this, C_mul_X_pow_eq_monomial]
  · intro i _ hne
    have : reducedCoeff p N i (monomial (i₀ * p ^ j₀) a) = 0 := by
      unfold reducedCoeff; split_ifs with h
      · rfl
      · rw [not_or] at h
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_monomial_apply, if_neg, pPowRoot_zero]
        intro h'
        exact hne (eq_and_eq_of_mul_pow_eq hi₀ h.1 h').1.symm
    rw [this, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem sub_artinSchreierReducedForm_mem_artinSchreierImage (N : ℕ) (S : C[X]) (hS : S.natDegree ≤ N) : S - artinSchreierReducedForm p N S ∈ artinSchreierImage p C := by
  have hsum := as_sum_range' S (N + 1) (by omega)
  have hPhi : artinSchreierReducedForm p N S = ∑ n ∈ Finset.range (N + 1), artinSchreierReducedForm p N (monomial n (S.coeff n)) := by
    conv_lhs => rw [hsum]
    exact map_sum (artinSchreierReducedFormHom p N) _ _
  rw [hPhi]
  nth_rw 1 [hsum]
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun n hn => ?_
  have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
  by_cases h0 : n = 0
  · subst h0
    rw [monomial_zero_left, artinSchreierReducedForm_C, sub_zero]
    exact C_mem_artinSchreierImage _
  · obtain ⟨e, n', hn'', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
    rw [mul_comm (p ^ e) n'] at hn' ⊢
    rw [artinSchreierReducedForm_monomial hn'' hn']
    have := monomial_sub_monomial_mem_artinSchreierImage (p := p) n' e (pPowRoot p e (S.coeff (n' * p ^ e)))
    rwa [pPowRoot_pow] at this

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

end ArtinSchreierReducedForm

section ArtinSchreierReduction

open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem coeff_one_pow_eq_zero (S : C[X]) : (S ^ p).coeff 1 = 0 := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand hp.out.pos, if_neg hp.out.not_dvd_one, map_zero]

theorem coeff_pow_char_pow_succ (S : C[X]) (j : ℕ) : (S ^ p).coeff (p ^ (j + 1)) = S.coeff (p ^ j) ^ p := by
  rw [← map_frobenius_expand p, coeff_map, pow_succ, coeff_expand_mul hp.out.pos, frobenius_def]

theorem rootSumCoeff_one_pow_char (N : ℕ) (S : C[X]) (hS : S.coeff (p ^ N) = 0) : rootSumCoeff p N 1 (S ^ p) = rootSumCoeff p N 1 S := by
  unfold rootSumCoeff
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [one_mul, pow_zero, coeff_one_pow_eq_zero, pPowRoot_zero, add_zero, hS, coeff_pow_char_pow_succ, pPowRoot_succ_pow_char]

theorem natDegree_le_of_natDegree_pow_sub_self_le {N : ℕ} (R : C[X]) (h : (R ^ p - R).natDegree ≤ N) : R.natDegree ≤ N := by
  by_cases h0 : R.natDegree = 0
  · omega
  · have hR : R ≠ 0 := by rintro rfl; simp at h0
    have hpow : (R ^ p).natDegree = p * R.natDegree :=
      natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hR))
    have hlt : R.natDegree < (R ^ p).natDegree := by
      rw [hpow]; have := hp.out.two_le; nlinarith [Nat.pos_of_ne_zero h0]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt] at h
    omega

theorem exists_eq_sum_reducedCoeff_add_pow_sub_self (N : ℕ) (P : C[X]) (hP : P.natDegree ≤ N) (c : C) : ∃ R : C[X],
    P = (∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i (taylor c P)) * (X - Polynomial.C c) ^ i)
      + R ^ p - R := by
  obtain ⟨R, hR⟩ := mem_artinSchreierImage_iff.mp (sub_artinSchreierReducedForm_mem_artinSchreierImage (p := p) N (taylor c P) (by rwa [natDegree_taylor]))
  have hback : ∀ Q : C[X], (taylor c Q).comp (X - Polynomial.C c) = Q := by
    intro Q
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hQ : (artinSchreierReducedForm p N (taylor c P)).comp (X - Polynomial.C c) =
      ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i (taylor c P)) * (X - Polynomial.C c) ^ i := by
    simp only [artinSchreierReducedForm, sum_comp, mul_comp, C_comp, X_pow_comp]
  refine ⟨R.comp (X - Polynomial.C c), ?_⟩
  have h2 : taylor c P = artinSchreierReducedForm p N (taylor c P) + (R ^ p - R) := by rw [hR]; abel
  have h3 := congrArg (fun Q => Q.comp (X - Polynomial.C c)) h2
  simp only [hback, add_comp, sub_comp, pow_comp, hQ] at h3
  rw [add_sub_assoc]; exact h3

theorem natDegree_sum_C_mul_X_sub_C_pow_le (N : ℕ) (b : ℕ → C) (c : C) :
    (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i) * (X - Polynomial.C c) ^ i).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

theorem artinSchreierReduction_of_prime (p : ℕ) [hp : Fact p.Prime] : ArtinSchreierReduction.{u} p := by
  intro C _ _ _ P
  classical
  set N := P.natDegree + 1 with hN
  have hPN : P.natDegree ≤ N := by omega
  refine ⟨N, N, fun i c => reducedCoeff p N i (taylor c P),
    fun i => if p ∣ i ∨ N < i then 0 else
      ∑ j ∈ Finset.range (N + 1), (hasseDeriv (i * p ^ j) P) ^ (p ^ (N - j)), ?_, ?_, ?_, ?_⟩
  · intro i c
    simp only [reducedCoeff]
    split_ifs with h
    · simp [hp.out.ne_zero]
    · unfold rootSumCoeff
      rw [sum_pow_char_pow, eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e := pPowRoot_pow (p := p) j ((taylor c P).coeff (i * p ^ j))
      rw [eval_pow, ← taylor_coeff]
      conv_rhs => rw [← e]
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hjN]
  · intro i c h
    simp only [reducedCoeff, if_pos h]
  · intro c
    exact exists_eq_sum_reducedCoeff_add_pow_sub_self N P hPN c
  · intro c c'
    obtain ⟨R, hR⟩ := exists_eq_sum_reducedCoeff_add_pow_sub_self (p := p) N P hPN c
    set Q := ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i (taylor c P)) * (X - Polynomial.C c) ^ i
      with hQ
    refine ⟨fun j => pPowRoot p j ((taylor c' Q).coeff (p ^ j)), ?_, fun j => by rw [pPowRoot_pow, taylor_coeff]⟩
    have hRdeg : R.natDegree ≤ N := by
      refine natDegree_le_of_natDegree_pow_sub_self_le R ?_
      have : R ^ p - R = P - Q := by rw [hR]; abel
      rw [this]
      exact (natDegree_sub_le _ _).trans (max_le hPN (natDegree_sum_C_mul_X_sub_C_pow_le N _ c))
    have hcoeff : (taylor c' R).coeff (p ^ N) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_taylor]
      exact lt_of_le_of_lt hRdeg (Nat.lt_pow_self hp.out.one_lt)
    have htay : taylor c' P = taylor c' Q + (taylor c' R) ^ p - taylor c' R := by
      conv_lhs => rw [hR]
      rw [map_sub, map_add, taylor_pow]
    have hb : reducedCoeff p N 1 (taylor c' P) = rootSumCoeff p N 1 (taylor c' P) := by
      simp only [reducedCoeff]; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hp.out.not_dvd_one, by omega⟩)]
    show reducedCoeff p N 1 (taylor c' P) = _
    rw [hb, htay, rootSumCoeff_sub, rootSumCoeff_add, rootSumCoeff_one_pow_char N _ hcoeff, add_sub_cancel_right]
    simp only [rootSumCoeff, one_mul]

end Desingularization.LogResolution.Henselization

end ArtinSchreierReduction

end ArtinSchreierReduction

open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.HenselizationAndApproximation

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem existsDerivationByCoordinate (hw : IsTrivialOn k Ω w) : ExistsDerivationByCoordinate k Ω w := existsDerivationByCoordinate_of_henselizationBasicProperties hw (henselizationBasicProperties hw)
theorem typeFourPointProperties (hw : IsTrivialOn k Ω w) : TypeFourPointProperties k Ω w := typeFourPointProperties_of_isTrivialOn hw

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem separableOfDerivationNeZero (hw : IsTrivialOn k Ω w) : SeparableOfDerivationNeZero k Ω := separableOfDerivationNeZero_of_isTrivialOn (p := p) hw
theorem henselizationEqOfCloseApprox (hw : IsTrivialOn k Ω w) : LocalMonomialization.HenselizationEqOfCloseApprox k Ω w := henselizationEqOfCloseApprox_of_isTrivialOn hw (existsDerivationByCoordinate hw) (separableOfDerivationNeZero p hw)
theorem artinSchreierTypeFourPoint (hw : IsTrivialOn k Ω w) : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p :=
  artinSchreierTypeFourPoint_of_isTrivialOn hw (henselizationBasicProperties hw) (henselNewtonOneVariable p hw) (typeFourPointProperties hw) (artinSchreierReduction_of_prime p) (henselizationEqOfCloseApprox p hw)

end Desingularization.LogResolution.Henselization.HenselizationAndApproximation
