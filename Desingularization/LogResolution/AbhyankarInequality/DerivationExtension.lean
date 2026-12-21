module

public import Desingularization.LogResolution.AbhyankarInequality.DerivationCoeffPolynomial

@[expose] public section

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
    intro j; simp [q, coeff_monomial, Finset.mem_range]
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
    · have := congrArg (fun f => Polynomial.coeff f j) hq0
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
