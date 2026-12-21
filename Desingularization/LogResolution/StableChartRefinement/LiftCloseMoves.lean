module

public import Desingularization.LogResolution.StableChartRefinement.BallConclusion

@[expose] public section

section UnitMulLaurentMonomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ne_zero_of_norm_sub_lt_norm {y y' : Ω} (h : ‖y' - y‖ < ‖y‖) : y ≠ 0 :=
  norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) h)

theorem norm_mul_sub_mul_lt_norm_mul {y y' z z' : Ω} (hy : ‖y' - y‖ < ‖y‖) (hz : ‖z' - z‖ < ‖z‖) :
    ‖y' * z' - y * z‖ < ‖y * z‖ := by
  have e : y' * z' - y * z = y' * (z' - z) + (y' - y) * z := by ring
  have hy' : ‖y'‖ = ‖y‖ := norm_eq_of_norm_sub_lt hy
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg _) hy
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg _) hz
  rw [e, norm_mul y z]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hy']
    exact mul_lt_mul_of_pos_left hz hy0
  · rw [norm_mul]
    exact mul_lt_mul_of_pos_right hy hz0

theorem norm_pow_sub_pow_lt_norm_pow {y y' : Ω} (hy : ‖y' - y‖ < ‖y‖) (n : ℕ) : ‖y' ^ n - y ^ n‖ < ‖y ^ n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_lt_norm_mul ih hy

theorem norm_prod_sub_prod_lt_norm_prod {ι : Type} (s : Finset ι) (f f' : ι → Ω) (h : ∀ i ∈ s, ‖f' i - f i‖ < ‖f i‖) :
    ‖∏ i ∈ s, f' i - ∏ i ∈ s, f i‖ < ‖∏ i ∈ s, f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact norm_mul_sub_mul_lt_norm_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_sub_lt_norm_of_mul_eq_of_close {N N' P P' X X' : Ω} (hN : ‖N' - N‖ < ‖N‖) (hP : ‖P' - P‖ < ‖P‖) (h : X * N = P)
    (h' : X' * N' = P') : ‖X' - X‖ < ‖X‖ := by
  have hN0 : N ≠ 0 := ne_zero_of_norm_sub_lt_norm hN
  have hN'n : ‖N'‖ = ‖N‖ := norm_eq_of_norm_sub_lt hN
  have hN'0 : N' ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hN'n
    exact hN0 (norm_eq_zero.1 hN'n.symm)
  have hNp : 0 < ‖N‖ := norm_pos_iff.2 hN0
  have hPp : 0 < ‖P‖ := lt_of_le_of_lt (norm_nonneg _) hP
  have hX : X = P / N := by rw [← h, mul_div_cancel_right₀ _ hN0]
  have hX' : X' = P' / N' := by rw [← h', mul_div_cancel_right₀ _ hN'0]
  have e : X' - X = ((P' - P) * N - P * (N' - N)) / (N' * N) := by
    rw [hX, hX']
    field_simp
    ring
  have hnum : ‖(P' - P) * N - P * (N' - N)‖ < ‖P‖ * ‖N‖ := by
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_mul_of_pos_right hP hNp
    · rw [norm_neg, norm_mul]
      exact mul_lt_mul_of_pos_left hN hPp
  rw [e, norm_div, norm_mul, hN'n, hX, norm_div]
  calc ‖(P' - P) * N - P * (N' - N)‖ / (‖N‖ * ‖N‖) < ‖P‖ * ‖N‖ / (‖N‖ * ‖N‖) :=
        div_lt_div_of_pos_right hnum (mul_pos hNp hNp)
    _ = ‖P‖ / ‖N‖ := by field_simp

def IsUnitMulLaurentMonomial (R : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (ψ : Ω) : Prop :=
  ∃ e ∈ R, ‖e‖ = 1 ∧ ∃ c : Fin r → ℤ, ψ = e * ∏ i, x i ^ c i

theorem isMonomial_iff_isUnitMulLaurentMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (ψ : Ω) :
    C.IsMonomial ψ ↔ IsUnitMulLaurentMonomial C.R C.x ψ := by
  constructor
  · rintro ⟨e, he, h1, c, rfl⟩
    exact ⟨e, he, congrArg NNReal.toReal h1, c, rfl⟩
  · rintro ⟨e, he, h1, c, rfl⟩
    exact ⟨e, he, NNReal.eq (by simpa using h1), c, rfl⟩

theorem IsUnitMulLaurentMonomial.of_le {R R' : Subalgebra k Ω} (h : R ≤ R') {r : ℕ} {x : Fin r → Ω} {ψ : Ω}
    (hψ : IsUnitMulLaurentMonomial R x ψ) : IsUnitMulLaurentMonomial R' x ψ := by
  obtain ⟨e, he, h1, c, rfl⟩ := hψ
  exact ⟨e, h he, h1, c, rfl⟩

theorem isUnitMulLaurentMonomial_comp_finCast_iff (R : Subalgebra k Ω) {r r' : ℕ} (hr : r = r') (x : Fin r' → Ω) (ψ : Ω) :
    IsUnitMulLaurentMonomial R (fun i => x (Fin.cast hr i)) ψ ↔ IsUnitMulLaurentMonomial R x ψ := by
  subst hr
  simp

theorem isUnitMulLaurentMonomial_of_norm_eq_one {R : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) {h : Ω} (hR : h ∈ R)
    (h1 : ‖h‖ = 1) : IsUnitMulLaurentMonomial R x h :=
  ⟨h, hR, h1, 0, by simp⟩

theorem IsUnitMulLaurentMonomial.mul {R : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} (hx0 : ∀ i, x i ≠ 0) {ψ φ : Ω}
    (hψ : IsUnitMulLaurentMonomial R x ψ) (hφ : IsUnitMulLaurentMonomial R x φ) : IsUnitMulLaurentMonomial R x (ψ * φ) := by
  obtain ⟨e, he, h1, c, rfl⟩ := hψ
  obtain ⟨e', he', h1', c', rfl⟩ := hφ
  refine ⟨e * e', R.mul_mem he he', by rw [norm_mul, h1, h1', one_mul], c + c', ?_⟩
  have : ∏ i, x i ^ (c + c') i = (∏ i, x i ^ c i) * ∏ i, x i ^ c' i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx0 i) _ _
  rw [this]
  ring

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitMulLaurentMonomial

section CloseSubalgebra

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mul_prod_pow_negPart_eq_prod_pow_posPart {S : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (c : Fin r → ℤ) (f : S) (hf : (f : Ω) = ∏ j, x j ^ c j) :
    f * ∏ j, (⟨x j, hxS j⟩ : S) ^ (-c j).toNat = ∏ j, (⟨x j, hxS j⟩ : S) ^ (c j).toNat := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hf]
  have hc : ∀ j, x j ^ c j = x j ^ (c j).toNat / x j ^ (-c j).toNat := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]; congr 1; omega
  rw [Finset.prod_congr rfl fun j _ => hc j, Finset.prod_div_distrib, div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)

theorem norm_apply_eq_of_eq_prod_zpow {S : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (π : S →ₐ[k] Ω) (hxn : ∀ j, ‖π ⟨x j, hxS j⟩‖ = ‖x j‖) (c : Fin r → ℤ) (f : S)
    (hf : (f : Ω) = ∏ j, x j ^ c j) : ‖π f‖ = ‖(f : Ω)‖ := by
  have hd := mul_prod_pow_negPart_eq_prod_pow_posPart x hxS hx0 c f hf
  have h1 := congrArg (fun t => ‖π t‖) hd
  have h2 := congrArg (fun t : S => ‖(t : Ω)‖) hd
  simp only [map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hxn] at h1
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, norm_mul,
    norm_prod, norm_pow] at h2
  have hne : ∏ j, ‖x j‖ ^ (-c j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 j))
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem norm_sub_lt_norm_of_eq_prod_zpow {S : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (π π' : S →ₐ[k] Ω) (hrc : ∀ j, ‖π' ⟨x j, hxS j⟩ - π ⟨x j, hxS j⟩‖ < ‖π ⟨x j, hxS j⟩‖) (c : Fin r → ℤ)
    (f : S) (hf : (f : Ω) = ∏ j, x j ^ c j) : ‖π' f - π f‖ < ‖π f‖ := by
  have hd := mul_prod_pow_negPart_eq_prod_pow_posPart x hxS hx0 c f hf
  have h1 := congrArg π hd
  have h2 := congrArg π' hd
  rw [map_mul] at h1 h2
  refine norm_sub_lt_norm_of_mul_eq_of_close ?_ ?_ h1 h2
  · rw [map_prod, map_prod]
    exact norm_prod_sub_prod_lt_norm_prod _ _ _ fun j _ => by rw [map_pow, map_pow]; exact norm_pow_sub_pow_lt_norm_pow (hrc j) _
  · rw [map_prod, map_prod]
    exact norm_prod_sub_prod_lt_norm_prod _ _ _ fun j _ => by rw [map_pow, map_pow]; exact norm_pow_sub_pow_lt_norm_pow (hrc j) _

theorem norm_apply_eq_one_of_inv_mem {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hb : ∀ f, ‖π f‖ ≤ 1) (e : S) (he : (e : Ω) ≠ 0)
    (hinv : (e : Ω)⁻¹ ∈ S) : ‖π e‖ = 1 := by
  have hm : e * ⟨(e : Ω)⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [he])
  have h := congrArg (fun t => ‖π t‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h1 := hb e
  have h2 := hb ⟨_, hinv⟩
  have h0 := norm_nonneg (π e)
  have h0' := norm_nonneg (π ⟨_, hinv⟩)
  refine le_antisymm h1 ?_
  nlinarith

def closeSubalgebra {S : Subalgebra k Ω} (π π' : S →ₐ[k] Ω) (hb : ∀ f, ‖π f‖ ≤ 1) (hb' : ∀ f, ‖π' f‖ ≤ 1) (θ : ℝ≥0) :
    Subalgebra k Ω where
  carrier := {z | ∃ hz : z ∈ S, ‖π' ⟨z, hz⟩ - π ⟨z, hz⟩‖ ≤ θ}
  mul_mem' := by
    rintro y z ⟨hy, h1⟩ ⟨hz, h2⟩
    refine ⟨S.mul_mem hy hz, ?_⟩
    have e1 : (⟨y * z, S.mul_mem hy hz⟩ : S) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    rw [e1, map_mul, map_mul]
    have e : π' ⟨y, hy⟩ * π' ⟨z, hz⟩ - π ⟨y, hy⟩ * π ⟨z, hz⟩ =
        π' ⟨y, hy⟩ * (π' ⟨z, hz⟩ - π ⟨z, hz⟩) + (π' ⟨y, hy⟩ - π ⟨y, hy⟩) * π ⟨z, hz⟩ := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_mul]; exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hb' _)) h2
    · rw [norm_mul]; exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hb _)) h1
  add_mem' := by
    rintro y z ⟨hy, h1⟩ ⟨hz, h2⟩
    refine ⟨S.add_mem hy hz, ?_⟩
    have e1 : (⟨y + z, S.add_mem hy hz⟩ : S) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e1, map_add, map_add]
    have e : π' ⟨y, hy⟩ + π' ⟨z, hz⟩ - (π ⟨y, hy⟩ + π ⟨z, hz⟩) =
        (π' ⟨y, hy⟩ - π ⟨y, hy⟩) + (π' ⟨z, hz⟩ - π ⟨z, hz⟩) := by ring
    rw [e]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h1 h2)
  algebraMap_mem' c := by
    refine ⟨S.algebraMap_mem c, ?_⟩
    have e : (⟨algebraMap k Ω c, S.algebraMap_mem c⟩ : S) = algebraMap k S c := Subtype.ext (by simp)
    rw [e, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero]; exact θ.2

theorem mem_closeSubalgebra_of_mem_centerSubalgebra {S : Subalgebra k Ω} (hinv : ∀ e ∈ S, ‖e‖ = 1 → e⁻¹ ∈ S) (π π' : S →ₐ[k] Ω)
    (hb : ∀ f, ‖π f‖ ≤ 1) (hb' : ∀ f, ‖π' f‖ ≤ 1) (θ : ℝ≥0) :
    ∀ z ∈ centerSubalgebra (normValuation Ω) (closeSubalgebra π π' hb hb' θ), z ∈ closeSubalgebra π π' hb hb' θ := by
  rintro _ ⟨g, ⟨hgS, hg⟩, h, ⟨hhS, hh⟩, h1, rfl⟩
  have h1' : ‖h‖ = 1 := congrArg NNReal.toReal h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at h1'; exact zero_ne_one h1'
  have hi := hinv h hhS h1'
  have hzS : g / h ∈ S := by rw [div_eq_mul_inv]; exact S.mul_mem hgS hi
  refine ⟨hzS, ?_⟩
  have hZ : (⟨g / h, hzS⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ := Subtype.ext (by simp [div_mul_cancel₀ _ h0])
  have hH' : ‖π' ⟨h, hhS⟩‖ = 1 := norm_apply_eq_one_of_inv_mem π' hb' ⟨h, hhS⟩ h0 hi
  have e1 := congrArg π hZ
  have e2 := congrArg π' hZ
  rw [map_mul] at e1 e2
  have hH'0 : π' ⟨h, hhS⟩ ≠ 0 := by intro h0; rw [h0, norm_zero] at hH'; exact zero_ne_one hH'
  have e : π' ⟨g / h, hzS⟩ - π ⟨g / h, hzS⟩ = ((π' ⟨g, hgS⟩ - π ⟨g, hgS⟩) -
      π ⟨g / h, hzS⟩ * (π' ⟨h, hhS⟩ - π ⟨h, hhS⟩)) / π' ⟨h, hhS⟩ := by
    rw [← e1, ← e2]; field_simp; ring
  rw [e, norm_div, hH', div_one, sub_eq_add_neg]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hg ?_)
  rw [norm_neg, norm_mul]; exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hb _)) hh

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end CloseSubalgebra

section CenteredPointOfUnitBall

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem centerSubalgebraAdjoin_mono {C C' : ValuationChart (normValuation Ω) L} (h : C.R ≤ C'.R) : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a :=
  centerSubalgebra_mono (sup_le_sup_right h _)

theorem centerRing_le_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) L) : C.R ≤ centerSubalgebraSupAdjoin C a := le_sup_left.trans (le_centerSubalgebra _)

theorem centerSubalgebraAdjoin_eq_of_eq_centerSubalgebra_sup {C C' : ValuationChart (normValuation Ω) L} (X : Subalgebra k Ω) (hR : C'.R = centerSubalgebra (normValuation Ω) (C.R ⊔ X)) :
    centerSubalgebraSupAdjoin C' a = centerSubalgebra (normValuation Ω) (centerSubalgebraSupAdjoin C a ⊔ X) := by
  show centerSubalgebra (normValuation Ω) (C'.R ⊔ _) = centerSubalgebra (normValuation Ω) (centerSubalgebra (normValuation Ω) (C.R ⊔ _) ⊔ X)
  rw [hR, centerSubalgebra_sup_centerSubalgebra, centerSubalgebra_sup_centerSubalgebra, sup_right_comm]

theorem inv_mem_centerSubalgebraAdjoin_of_norm_eq_one (C : ValuationChart (normValuation Ω) L) : ∀ e ∈ centerSubalgebraSupAdjoin C a, ‖e‖ = 1 → e⁻¹ ∈ centerSubalgebraSupAdjoin C a := fun _ he h1 =>
  inv_mem_centerSubalgebra he (NNReal.eq (by simpa using h1))

theorem monomialCoords_ne_zero (C : ValuationChart (normValuation Ω) L) : ∀ i, C.x i ≠ 0 := C.valIndep.1

theorem exists_isUnitMulLaurentMonomial_mul_mem_sup_adjoin {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') :
    ∀ g ∈ C'.R ⊔ Algebra.adjoin k (Set.range a), ∃ b ∈ C.R, IsUnitMulLaurentMonomial C'.R C'.x b ∧
      g * b ∈ C.R ⊔ Algebra.adjoin k (Set.range a) := by
  let B₀ := C.R ⊔ Algebra.adjoin k (Set.range a)
  have hCB : ∀ {b}, b ∈ C.R → b ∈ B₀ := fun hb => (le_sup_left : C.R ≤ B₀) hb
  let T : Subalgebra k Ω :=
    { carrier := {g | ∃ b ∈ C.R, IsUnitMulLaurentMonomial C'.R C'.x b ∧ g * b ∈ B₀}
      mul_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hm₁, h₁⟩ ⟨b₂, hb₂, hm₂, h₂⟩
        refine ⟨b₁ * b₂, C.R.mul_mem hb₁ hb₂, hm₁.mul (monomialCoords_ne_zero C') hm₂, ?_⟩
        have e : g₁ * g₂ * (b₁ * b₂) = (g₁ * b₁) * (g₂ * b₂) := by ring
        rw [e]; exact B₀.mul_mem h₁ h₂
      add_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hm₁, h₁⟩ ⟨b₂, hb₂, hm₂, h₂⟩
        refine ⟨b₁ * b₂, C.R.mul_mem hb₁ hb₂, hm₁.mul (monomialCoords_ne_zero C') hm₂, ?_⟩
        have e : (g₁ + g₂) * (b₁ * b₂) = (g₁ * b₁) * b₂ + (g₂ * b₂) * b₁ := by ring
        rw [e]; exact B₀.add_mem (B₀.mul_mem h₁ (hCB hb₂)) (B₀.mul_mem h₂ (hCB hb₁))
      algebraMap_mem' := fun c =>
        ⟨1, C.R.one_mem, isUnitMulLaurentMonomial_of_norm_eq_one _ C'.R.one_mem norm_one, by rw [mul_one]; exact B₀.algebraMap_mem c⟩ }
  have hle : C'.R ⊔ Algebra.adjoin k (Set.range a) ≤ T := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨b, hb, hm, hfb⟩ := hLE.1.2 f hf
      exact ⟨b, hb, (isMonomial_iff_isUnitMulLaurentMonomial C' b).1 hm, hCB hfb⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨1, C.R.one_mem, isUnitMulLaurentMonomial_of_norm_eq_one _ C'.R.one_mem norm_one, ?_⟩
      rw [mul_one]
      exact (le_sup_right : Algebra.adjoin k (Set.range a) ≤ B₀) (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact fun g hg => hle hg

theorem exists_isUnitMulLaurentMonomial_mul_mem_centerAdjoin {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') :
    ∀ f ∈ centerSubalgebraSupAdjoin C' a, ∃ b ∈ centerSubalgebraSupAdjoin C a, IsUnitMulLaurentMonomial (centerSubalgebraSupAdjoin C' a) C'.x b ∧ f * b ∈ centerSubalgebraSupAdjoin C a := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨bg, hbg, hmg, hgb⟩ := exists_isUnitMulLaurentMonomial_mul_mem_sup_adjoin (a := a) hLE g hg
  obtain ⟨bh, hbh, hmh, hhb⟩ := exists_isUnitMulLaurentMonomial_mul_mem_sup_adjoin (a := a) hLE h hh
  have h1' : ‖h‖ = 1 := congrArg NNReal.toReal h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at h1'; exact zero_ne_one h1'
  refine ⟨bg * (h * bh), (centerSubalgebraSupAdjoin C a).mul_mem (centerRing_le_centerSubalgebraAdjoin C hbg) (le_centerSubalgebra _ hhb), ?_, ?_⟩
  · exact (hmg.of_le (centerRing_le_centerSubalgebraAdjoin C')).mul (monomialCoords_ne_zero C') ((isUnitMulLaurentMonomial_of_norm_eq_one _ (le_centerSubalgebra _ hh) h1').mul (monomialCoords_ne_zero C') (hmh.of_le (centerRing_le_centerSubalgebraAdjoin C')))
  · have e : g / h * (bg * (h * bh)) = (g * bg) * bh := by field_simp
    rw [e]; exact (centerSubalgebraSupAdjoin C a).mul_mem (le_centerSubalgebra _ hgb) (centerRing_le_centerSubalgebraAdjoin C hbh)

theorem isCenteredPoint_comp_inclusion {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') (h : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a) (π : centerSubalgebraSupAdjoin C' a →ₐ[k] Ω)
    (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π) : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x (π.comp (Subalgebra.inclusion h)) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply]
    obtain ⟨h1, h2⟩ := hπ.1 (Subalgebra.inclusion h f)
    exact ⟨h1, fun hl => h2 (by rw [Subalgebra.coe_inclusion]; exact hl)⟩
  · obtain ⟨e, he, he1, c, hc⟩ := (isMonomial_iff_isUnitMulLaurentMonomial C' _).1 (hLE.2 i)
    have heS : e ∈ centerSubalgebraSupAdjoin C' a := centerRing_le_centerSubalgebraAdjoin C' he
    have h0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he1; exact zero_ne_one he1
    have heinv := inv_mem_centerSubalgebraAdjoin_of_norm_eq_one C' e heS he1
    have hμS : e⁻¹ * ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω) ∈ centerSubalgebraSupAdjoin C' a :=
      (centerSubalgebraSupAdjoin C' a).mul_mem heinv (Subalgebra.inclusion h f).2
    have hμ : ((⟨_, hμS⟩ : centerSubalgebraSupAdjoin C' a) : Ω) = ∏ j, C'.x j ^ c j := by
      show e⁻¹ * ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω) = _
      rw [Subalgebra.coe_inclusion, hf, hc, inv_mul_cancel_left₀ h0]
    have hdec : Subalgebra.inclusion h f = ⟨e, heS⟩ * ⟨_, hμS⟩ := Subtype.ext (by
      show ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω) = e * (e⁻¹ * ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω))
      rw [mul_inv_cancel_left₀ h0])
    rw [AlgHom.comp_apply, hdec, map_mul, norm_mul, norm_apply_eq_one_of_inv_mem π (fun g => (hπ.1 g).1) ⟨e, heS⟩ h0 heinv, one_mul,
      norm_apply_eq_of_eq_prod_zpow C'.x (fun j => centerRing_le_centerSubalgebraAdjoin C' (C'.x_mem j).1) (monomialCoords_ne_zero C') π (fun j => hπ.2 j _ rfl) c _ hμ, hμ, hc,
      norm_mul, he1, one_mul]

theorem isCenteredPoint_of_isInUnitBallOf {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {ρ ρ' : S →ₐ[k] Ω} (hρ : IsCentredPoint S x ρ)
    (hS : IsInUnitBallOf x ρ ρ') : IsCentredPoint S x ρ' := by
  refine ⟨fun f => ?_, fun i f hf => (norm_eq_of_norm_sub_lt (hS.2 i f hf)).trans (hρ.2 i f hf)⟩
  have e : ρ' f = ρ f + (ρ' f - ρ f) := by ring
  obtain ⟨h1, h2⟩ := hρ.1 f
  refine ⟨?_, fun hl => ?_⟩
  · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hS.1.choose_spec.2 f |>.trans hS.1.choose_spec.1.le))
  · rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h2 hl) (hS.1.choose_spec.2 f |>.trans_lt hS.1.choose_spec.1))

theorem isCenteredPoint_of_forall_exists_eq {S : Subalgebra k Ω} {r r' : ℕ} {x : Fin r → Ω} {y : Fin r' → Ω} (h : ∀ i, ∃ j, x i = y j)
    {π : S →ₐ[k] Ω} (hπ : IsCentredPoint S y π) : IsCentredPoint S x π :=
  ⟨hπ.1, fun i f hf => by obtain ⟨j, hj⟩ := h i; rw [hj] at hf ⊢; exact hπ.2 j f hf⟩

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end CenteredPointOfUnitBall

section ToricRefinementExtension

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem exists_isCenteredPoint_extension_of_isToricRefinement (hTP : PointsExtendToToricRefinement k Ω) {M : IntermediateField k Ω} (D D' : ValuationChart (normValuation Ω) M) (hT : IsToricRefinement D D')
    {S S' : Subalgebra k Ω} (hS : D.R = S) (hS' : D'.R = S') (h : S ≤ S') (ρ : S →ₐ[k] Ω) (hρ : IsCentredPoint S D.x ρ) :
    ∃ π' : S' →ₐ[k] Ω, IsCentredPoint S' D'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  subst hS hS'
  obtain ⟨π', h1, h2, -⟩ := hTP M D D' h hT ρ hρ
  exact ⟨π', h1, h2⟩

theorem sum_prod_pow_mul_comp_equiv {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {q : ℕ} (σ : ι' ≃ ι)
    {W : ι → Ω} {W' : ι' → Ω} (h : ∀ l, W (σ l) = W' l) (g : (ι → Fin q) → Ω) :
    ∑ I : ι → Fin q, (∏ l, W l ^ (I l : ℕ)) * g I = ∑ I : ι' → Fin q, (∏ l, W' l ^ (I l : ℕ)) * g (I ∘ σ.symm) := by
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _)) _ _ fun I => ?_
  have e : (σ.symm.arrowCongr (Equiv.refl (Fin q)) I) ∘ σ.symm = I := funext fun l => by simp
  rw [e, ← σ.prod_comp]
  simp [h]

def withGeneratorsOf {M : IntermediateField k Ω} (D D' : ValuationChart (normValuation Ω) M) (hR : D.R ≤ D'.R) (σ : Fin D'.s ≃ Fin D.s)
    (hσ : ∀ l, D.W (σ l) = D'.W l) : ValuationChart (normValuation Ω) M :=
  { D' with
    s := D.s
    W := D.W
    W_mem := fun l => hR (D.W_mem l)
    res_pb := fun f hf => by
      obtain ⟨g, h1, h2⟩ := D'.res_pb f hf
      refine ⟨fun I => g (I ∘ σ), fun I => h1 _, ?_⟩
      rw [sum_prod_pow_mul_comp_equiv σ hσ fun I => g (I ∘ σ) ^ ringExpChar Ω]
      simpa [Function.comp_assoc] using h2
    res_pind := fun g h1 h2 I => by
      rw [sum_prod_pow_mul_comp_equiv σ hσ fun I => g I ^ ringExpChar Ω] at h2
      simpa [Function.comp_assoc] using D'.res_pind (fun I => g (I ∘ σ.symm)) (fun I => h1 _) h2 (I ∘ σ)
    pb := fun f hf => by
      let τ : Fin D'.r ⊕ Fin D'.c ⊕ Fin D'.s ≃ Fin D'.r ⊕ Fin D'.c ⊕ Fin D.s :=
        Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) σ)
      have hτ : ∀ l, Sum.elim D'.x (Sum.elim D'.y D.W) (τ l) = Sum.elim D'.x (Sum.elim D'.y D'.W) l := by
        rintro (l | l | l)
        exacts [rfl, rfl, hσ l]
      obtain ⟨g, ⟨h1, h2⟩, hu⟩ := D'.pb f hf
      refine ⟨fun I => g (I ∘ τ), ⟨fun I => h1 _, ?_⟩, fun g' ⟨h1', h2'⟩ => funext fun I => ?_⟩
      · rw [sum_prod_pow_mul_comp_equiv τ hτ fun I => g (I ∘ τ) ^ ringExpChar Ω]
        simpa [Function.comp_assoc] using h2
      · rw [sum_prod_pow_mul_comp_equiv τ hτ fun I => g' I ^ ringExpChar Ω] at h2'
        rw [← hu (fun I => g' (I ∘ τ.symm)) ⟨fun I => h1' _, h2'⟩]
        simp [Function.comp_assoc] }

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ToricRefinementExtension

section CenteredPointAdjoinExtension

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem exists_isCenteredPoint_extension_centerSubalgebraAdjoin (hTP : PointsExtendToToricRefinement k Ω) (hP1 : ExistsProductChart k Ω) (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C')
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (h : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a) (ρ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hρ : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x ρ) :
    ∃ π' : centerSubalgebraSupAdjoin C' a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  obtain ⟨hLE, hxm, ⟨hrT, hcT, -, hyT⟩, ⟨hsT, hWCoordMem⟩, hCR⟩ := hT
  obtain ⟨D, hDR, ⟨hr, hc, hx, hy⟩, -, e, heW⟩ := hP1 L C N a hG
  obtain ⟨D', hD'R, ⟨hr', hc', hx', hy'⟩, -, e', he'W⟩ := hP1 L C' N a hG
  have hRR : D.R ≤ D'.R := by rw [hDR, hD'R]; exact h
  let σ : Fin D'.s ≃ Fin D.s := e'.trans ((Equiv.sumCongr (finCongr hsT) (Equiv.refl _)).trans e.symm)
  have hσ : ∀ l, D.W (σ l) = D'.W l := by
    intro l
    rw [heW, he'W]
    simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
    generalize e' l = t
    rcases t with j | i
    · simp [hWCoordMem j]
    · rfl
  let D'' := withGeneratorsOf D D' hRR σ hσ
  have hD''R : D''.R = centerSubalgebraSupAdjoin C' a := hD'R
  have hr'' : D''.r = C'.r := hr'
  have hD'x : ∀ i, D''.x i = C'.x (Fin.cast hr'' i) := hx'
  have hfx : D''.x = fun i => C'.x (Fin.cast hr'' i) := funext hD'x
  have hTR : IsToricRefinement D D'' := by
    refine ⟨⟨⟨?_, fun f hf => ?_⟩, fun i => ?_⟩, fun i => ?_,
      ⟨rfl, hc'.trans (hcT.trans hc.symm), fun i => rfl, fun j => ?_⟩, ⟨rfl, fun l => rfl⟩, ?_⟩
    · rw [hDR, hD''R]; exact h
    · rw [hD''R] at hf
      obtain ⟨b, hb, hm, hfb⟩ := exists_isUnitMulLaurentMonomial_mul_mem_centerAdjoin (a := a) hLE f hf
      refine ⟨b, by rw [hDR]; exact hb, (isMonomial_iff_isUnitMulLaurentMonomial D'' b).2 ?_, by rw [hDR]; exact hfb⟩
      rw [hD''R, hfx, isUnitMulLaurentMonomial_comp_finCast_iff]; exact hm
    · have hm := ((isMonomial_iff_isUnitMulLaurentMonomial C' _).1 (hLE.2 (Fin.cast hr i))).of_le (centerRing_le_centerSubalgebraAdjoin (a := a) C')
      refine (isMonomial_iff_isUnitMulLaurentMonomial D'' _).2 ?_
      rw [hD''R, hfx, isUnitMulLaurentMonomial_comp_finCast_iff, hx i]; exact hm
    · obtain ⟨α, hα⟩ := hxm (Fin.cast hr'' i)
      refine ⟨fun m => α (Fin.cast hr m), ?_⟩
      rw [hD'x i, hα]
      simp only [Desingularization.LogResolution.LocalMonomialization.laurentMonomial]
      exact (Fintype.prod_equiv (finCongr hr) _ _ fun m => by simp [hx m]).symm
    · rw [show D''.y j = D'.y j from rfl, hy' j, hyT, hy]
      rfl
    · have hrange : Set.range D''.x = Set.range C'.x := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, (hD'x i).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr''.symm j, by rw [hD'x]; simp⟩
      rw [hD''R, hDR, hrange]; exact centerSubalgebraAdjoin_eq_of_eq_centerSubalgebra_sup _ hCR
  obtain ⟨π', hπ', hcomp⟩ := exists_isCenteredPoint_extension_of_isToricRefinement hTP D D'' hTR hDR hD''R h ρ
    (isCenteredPoint_of_forall_exists_eq (fun i => ⟨Fin.cast hr i, hx i⟩) hρ)
  exact ⟨π', isCenteredPoint_of_forall_exists_eq (fun j => ⟨Fin.cast hr''.symm j, by rw [hD'x]; simp⟩) hπ', hcomp⟩

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end CenteredPointAdjoinExtension

section UnitBallOfInclusion

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem inclusion_mk {S S' : Subalgebra k Ω} (h : S ≤ S') (z : Ω) (hz : z ∈ S) :
    Subalgebra.inclusion h ⟨z, hz⟩ = ⟨z, h hz⟩ :=
  Subtype.ext (by rw [Subalgebra.coe_inclusion])

theorem isInUnitBallOf_of_comp_inclusion {C C' : ValuationChart (normValuation Ω) L} (hT : IsToricRefinement C C') (h : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a)
    (π π' : centerSubalgebraSupAdjoin C' a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π) (hπ' : IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π')
    (hS : IsInUnitBallOf C.x (π.comp (Subalgebra.inclusion h)) (π'.comp (Subalgebra.inclusion h))) :
    IsInUnitBallOf C'.x π π' := by
  have hxS : ∀ j, C.x j ∈ centerSubalgebraSupAdjoin C' a := fun j => h (centerRing_le_centerSubalgebraAdjoin C (C.x_mem j).1)
  have hrc : ∀ j, ‖π' ⟨C.x j, hxS j⟩ - π ⟨C.x j, hxS j⟩‖ < ‖π ⟨C.x j, hxS j⟩‖ := fun j => by
    have := hS.2 j ⟨C.x j, centerRing_le_centerSubalgebraAdjoin C (C.x_mem j).1⟩ rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at this
    exact this
  have hx2 : ∀ i (f : centerSubalgebraSupAdjoin C' a), (f : Ω) = C'.x i → ‖π' f - π f‖ < ‖π f‖ := by
    intro i f hf
    obtain ⟨α, hα⟩ := hT.2.1 i
    exact norm_sub_lt_norm_of_eq_prod_zpow C.x hxS (monomialCoords_ne_zero C) π π' hrc α f (by rw [hf, hα]; rfl)
  refine ⟨?_, hx2⟩
  have hb : ∀ f, ‖π f‖ ≤ 1 := fun f => (hπ.1 f).1
  have hb' : ∀ f, ‖π' f‖ ≤ 1 := fun f => (hπ'.1 f).1
  obtain ⟨θ₀, hθ₀, hS1⟩ := hS.1
  have hm : ∀ i, C'.x i ∈ centerSubalgebraSupAdjoin C' a := fun i => centerRing_le_centerSubalgebraAdjoin C' (C'.x_mem i).1
  let θ : ℝ≥0 := θ₀.toNNReal ⊔ Finset.univ.sup fun i => ‖π' ⟨_, hm i⟩ - π ⟨_, hm i⟩‖₊
  have hθ : θ < 1 := sup_lt_iff.2 ⟨Real.toNNReal_lt_one.2 hθ₀, (Finset.sup_lt_iff one_pos).2 fun i _ =>
    NNReal.coe_lt_one.1 (lt_of_lt_of_le (hx2 i ⟨_, hm i⟩ rfl) (hb _))⟩
  have h1 : centerSubalgebraSupAdjoin C a ≤ closeSubalgebra π π' hb hb' θ := fun z hz => ⟨h hz, by
    have := hS1 ⟨z, hz⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at this
    exact this.trans ((Real.le_coe_toNNReal θ₀).trans (NNReal.coe_le_coe.2 le_sup_left))⟩
  have h2 : Algebra.adjoin k (Set.range C'.x) ≤ closeSubalgebra π π' hb hb' θ := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨hm i, NNReal.coe_le_coe.2 (le_sup_of_le_right
      (Finset.le_sup (f := fun i => ‖π' ⟨_, hm i⟩ - π ⟨_, hm i⟩‖₊) (Finset.mem_univ i)))⟩)
  refine ⟨θ, NNReal.coe_lt_one.2 hθ, fun f => ?_⟩
  have hz : (f : Ω) ∈ centerSubalgebra (normValuation Ω) (centerSubalgebraSupAdjoin C a ⊔ Algebra.adjoin k (Set.range C'.x)) := by
    rw [← centerSubalgebraAdjoin_eq_of_eq_centerSubalgebra_sup _ hT.2.2.2.2]; exact f.2
  obtain ⟨_, hlt⟩ := mem_closeSubalgebra_of_mem_centerSubalgebra (inv_mem_centerSubalgebraAdjoin_of_norm_eq_one (a := a) C') π π' hb hb' θ _ (centerSubalgebra_mono (sup_le h1 h2) hz)
  exact hlt

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitBallOfInclusion

section LiftCloseMoves

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem liftsCloseMoves_withFirstChart (hTP : PointsExtendToToricRefinement k Ω) (hP1 : ExistsProductChart k Ω) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω]
    [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (R₁' : ValuationChart (normValuation Ω) Z.Qb.fieldRange) (hT : IsToricRefinement Z.R₁ R₁')
    (hden : R₁'.HasMonomialDenominators (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb))
    (hmono : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i))
    (habove : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)))
    (hnu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f))
    (hOK : Z.LiftsCloseMoves) : (withFirstChart Z R₁' hden hmono habove hnu).LiftsCloseMoves := by
  show ∀ (π : centerSubalgebraSupAdjoin R₁' a →ₐ[k] Ω) (Q₀ Q₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω), IsCentredPoint (centerSubalgebraSupAdjoin R₁' a) R₁'.x π →
    (withFirstChart Z R₁' hden hmono habove hnu).LiesUnder π Q₀ → X.Close Q₀ Q₁ →
    ∃ π' : centerSubalgebraSupAdjoin R₁' a →ₐ[k] Ω, IsInUnitBallOf R₁'.x π π' ∧ (withFirstChart Z R₁' hden hmono habove hnu).LiesUnder π' Q₁ ∧
      ∀ f : centerSubalgebraSupAdjoin R₁' a, ((f : Ω) = Y.u ∨ ∃ i, (f : Ω) = Z.b i) → π' f = π f
  intro π Q₀ Q₁ hπ hU hC
  have h : centerSubalgebraSupAdjoin Z.R₁ a ≤ centerSubalgebraSupAdjoin R₁' a := CenteredPointExtension.centerSubalgebraAdjoin_mono hT.1.1.1
  have hρ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (π.comp (Subalgebra.inclusion h)) := CenteredPointExtension.isCenteredPoint_comp_inclusion hT.1 h π hπ
  have hUρ : Z.LiesUnder (π.comp (Subalgebra.inclusion h)) Q₀ := by
    refine ⟨fun f f₀ f₁ hf hf0 hf1 => ?_, fun i f₀ f₁ hf0 hf1 => ?_⟩
    · rw [AlgHom.comp_apply]; exact hU.1 f f₀ _ hf hf0 (by rw [Subalgebra.coe_inclusion]; exact hf1)
    · rw [AlgHom.comp_apply]; exact hU.2 i f₀ _ hf0 (by rw [Subalgebra.coe_inclusion]; exact hf1)
  obtain ⟨ρ', hSubBall, hU', hub⟩ := hOK _ Q₀ Q₁ hρ hUρ hC
  have hρ' := CenteredPointExtension.isCenteredPoint_of_isInUnitBallOf hρ hSubBall
  obtain ⟨π', hπ', hcomp⟩ := CenteredPointExtension.exists_isCenteredPoint_extension_centerSubalgebraAdjoin hTP hP1 Z.R₁ R₁' hT hGb h ρ' hρ'
  have hval : ∀ (f : centerSubalgebraSupAdjoin Z.R₁ a) (g : centerSubalgebraSupAdjoin R₁' a), (g : Ω) = f → π' g = ρ' f := by
    intro f g hg
    have e : g = Subalgebra.inclusion h f := Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hg)
    rw [e, ← AlgHom.comp_apply, hcomp]
  have hvalπ : ∀ (f : centerSubalgebraSupAdjoin Z.R₁ a) (g : centerSubalgebraSupAdjoin R₁' a), (g : Ω) = f → π g = (π.comp (Subalgebra.inclusion h)) f := by
    intro f g hg
    have e : g = Subalgebra.inclusion h f := Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hg)
    rw [e, AlgHom.comp_apply]
  have c13 : (X.C₁.R : Set Ω) ⊆ X.C₃.R := fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)
  refine ⟨π', ?_, ?_, ?_⟩
  · apply CenteredPointExtension.isInUnitBallOf_of_comp_inclusion hT h π π' hπ hπ'
    rw [hcomp]; exact hSubBall
  · refine ⟨fun f f₀ f₁ hf hf0 hf1 => ?_, fun i f₀ f₁ hf0 hf1 => ?_⟩
    · have hm : Z.Qb f ∈ Z.R₁.R := (Z.above f (c13 hf)).1
      exact (hU'.1 f f₀ ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ hf hf0 rfl).trans (hval _ f₁ hf1).symm
    · have hm : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      exact (hU'.2 i f₀ ⟨_, hm⟩ hf0 rfl).trans (hval _ f₁ hf1).symm
  · intro f hf
    have hm : (f : Ω) ∈ Z.R₁.R := by
      rcases hf with hf | ⟨i, hf⟩
      · rw [hf]; have := variables_mem_centerRing Z 0; rwa [variables_zero] at this
      · rw [hf]; have := variables_mem_centerRing Z i.succ; rwa [variables_succ] at this
    rw [hval ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ f rfl, hub ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ hf, hvalπ ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ f rfl]

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end LiftCloseMoves
