module

public import Desingularization.LogResolution.StableChartRefinement.BallConclusion
public import Desingularization.LogResolution.StableChartRefinement.LiftCloseMoves
public import Desingularization.LogResolution.StableChartRefinement.RefinedSecondChart
public import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
public import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField

@[expose] public section

section BallConclusionOfChart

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

theorem eq_inclusion_mk {A B : Subalgebra k Ω} (h : A ≤ B) (f : B) (hf : (f : Ω) ∈ A) :
    f = Subalgebra.inclusion h ⟨f, hf⟩ := Subtype.ext (by rw [Subalgebra.coe_inclusion])

theorem ballConclusion_of_comp_inclusion (Z : GaussExtension Y) (R R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (h : R.R ≤ R₀.R)
    (hres : ∀ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' → IsInUnitBall (normValuation Ω) R.R R.x (π'.comp (Subalgebra.inclusion h)))
    (hext : ∀ π', IsInUnitBall (normValuation Ω) R.R R.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₀.R R₀.x π'' ∧ π''.comp (Subalgebra.inclusion h) = π')
    (hz : ∀ i, allGaussVars Z i ∈ R.R) (hC : (X.C₂.R : Set Ω) ⊆ R.R) (π : R₀.R →ₐ[k] Ω)
    (hc : BallConclusion Z R (π.comp (Subalgebra.inclusion h))) : BallConclusion Z R₀ π := by
  obtain ⟨π₁, hb, c1, ⟨s, hs, c2⟩, c3⟩ := hc
  have mz : ∀ f : R₀.R, (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) ∈ R.R := fun f hf => by
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf; rw [← hi]; exact hz i
  refine ⟨π₁, hb, fun f f₁ hf hff => ?_, ⟨s, hs, fun π₂ h₂ => c2 π₂ (fun b g hg => ?_)⟩, fun l c hc => ?_⟩
  · rw [c1 ⟨f, mz f hf⟩ f₁ hf hff, AlgHom.comp_apply, ← eq_inclusion_mk h f (mz f hf)]
  · rw [AlgHom.comp_apply]; exact h₂ b _ ((Subalgebra.coe_inclusion h g).trans hg)
  · rw [← c3 l c hc]
    constructor
    · rintro ⟨π', hπ', m1, m2⟩
      refine ⟨π'.comp (Subalgebra.inclusion h), hres π' hπ', fun g hg => ?_, fun π₂ h₂ b g hg => ?_⟩
      · rw [AlgHom.comp_apply, AlgHom.comp_apply]
        exact m1 _ (by rw [Subalgebra.coe_inclusion]; exact hg)
      · rw [AlgHom.comp_apply]
        refine m2 π₂ (fun b' f' hf' => ?_) b _ ((Subalgebra.coe_inclusion h g).trans hg)
        have hm : (f' : Ω) ∈ R.R := by rw [hf']; exact hC (coe_mem_centerRing b')
        rw [show π f' = π (Subalgebra.inclusion h ⟨f', hm⟩) from congrArg π (eq_inclusion_mk h f' hm)]
        exact h₂ b' ⟨f', hm⟩ hf'
    · rintro ⟨π'R, hπ'R, m1, m2⟩
      obtain ⟨π', hπ', hc'⟩ := hext π'R hπ'R
      have hv' : ∀ g : R.R, π' (Subalgebra.inclusion h g) = π'R g := fun g => by
        have := AlgHom.congr_fun hc' g; rwa [AlgHom.comp_apply] at this
      refine ⟨π', hπ', fun f hf => ?_, fun π₂ h₂ b f hf => ?_⟩
      · have hm := mz f hf
        rw [show π' f = π' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π' (eq_inclusion_mk h f hm), hv',
          m1 ⟨f, hm⟩ hf, AlgHom.comp_apply, ← eq_inclusion_mk h f hm]
      · have hm : (f : Ω) ∈ R.R := by rw [hf]; exact hC (firstChart_subset_secondChart X (coe_mem_centerRing b))
        rw [show π' f = π' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π' (eq_inclusion_mk h f hm), hv']
        exact m2 π₂ (fun b' g hg => by
          rw [AlgHom.comp_apply]; exact h₂ b' _ ((Subalgebra.coe_inclusion h g).trans hg)) b ⟨f, hm⟩ hf

theorem ballConclusion_of_ballConclusionOnChart (Z : GaussExtension Y) (R₁' : ValuationChart (normValuation Ω) Z.Qb.fieldRange) (h : Z.R₁.R ≤ R₁'.R)
    (hres : ∀ π', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π' → IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (π'.comp (Subalgebra.inclusion h)))
    (hext : ∀ π', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π'' ∧ π''.comp (Subalgebra.inclusion h) = π')
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (π : R₀.R →ₐ[k] Ω)
    (hc : BallConclusionOnChart Z R₁' R₀ π) : BallConclusion Z R₀ π := by
  obtain ⟨π₁', hb, c1, ⟨s, hs, c2⟩, c3⟩ := hc
  have mz : ∀ f : R₁'.R, (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) ∈ Z.R₁.R := fun f hf => by
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf; rw [← hi]; exact variables_mem_centerRing Z i
  refine ⟨π₁'.comp (Subalgebra.inclusion h), hres π₁' hb, fun f f₁ hf hff => ?_,
    ⟨s, hs, fun π₂ h₂ b f₁ hf₁ => ?_⟩, fun l c hc => ?_⟩
  · rw [AlgHom.comp_apply]; exact c1 f _ hf (hff.trans (Subalgebra.coe_inclusion h f₁).symm)
  · rw [AlgHom.comp_apply]; exact c2 π₂ h₂ b _ ((Subalgebra.coe_inclusion h f₁).trans hf₁)
  · refine Iff.trans (c3 l c hc) ?_
    constructor
    · rintro ⟨π'', hπ'', m1, m2⟩
      refine ⟨π''.comp (Subalgebra.inclusion h), hres π'' hπ'', fun g hg => ?_, fun π₂ h₂ b g hg => ?_⟩
      · rw [AlgHom.comp_apply, AlgHom.comp_apply]
        exact m1 _ (by rw [Subalgebra.coe_inclusion]; exact hg)
      · rw [AlgHom.comp_apply]
        refine m2 π₂ (fun b' f' hf' => ?_) b _ ((Subalgebra.coe_inclusion h g).trans hg)
        have hm : (f' : Ω) ∈ Z.R₁.R := by rw [hf']; exact embedding_secondChart_mem_centerRing Z b'
        rw [show π₁' f' = π₁' (Subalgebra.inclusion h ⟨f', hm⟩) from congrArg π₁' (eq_inclusion_mk h f' hm)]
        exact h₂ b' ⟨f', hm⟩ hf'
    · rintro ⟨π'R, hπ'R, m1, m2⟩
      obtain ⟨π'', hπ'', hc'⟩ := hext π'R hπ'R
      have hv' : ∀ g : Z.R₁.R, π'' (Subalgebra.inclusion h g) = π'R g := fun g => by
        have := AlgHom.congr_fun hc' g; rwa [AlgHom.comp_apply] at this
      refine ⟨π'', hπ'', fun f hf => ?_, fun π₂ h₂ b f hf => ?_⟩
      · have hm := mz f hf
        rw [show π'' f = π'' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π'' (eq_inclusion_mk h f hm), hv',
          m1 ⟨f, hm⟩ hf, AlgHom.comp_apply, ← eq_inclusion_mk h f hm]
      · have hm : (f : Ω) ∈ Z.R₁.R := by rw [hf]; exact embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b)
        rw [show π'' f = π'' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π'' (eq_inclusion_mk h f hm), hv']
        exact m2 π₂ (fun b' g hg => by
          rw [AlgHom.comp_apply]; exact h₂ b' _ ((Subalgebra.coe_inclusion h g).trans hg)) b ⟨f, hm⟩ hf

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end BallConclusionOfChart

section UnitBallInclusion

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace UltrametricEstimates

theorem normValuation_lt_normValuation_iff {a b : Ω} : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  show ‖a‖₊ < ‖b‖₊ ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem normValuation_lt_one_iff {a : Ω} : normValuation Ω a < 1 ↔ ‖a‖ < 1 := by
  show ‖a‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_add_le_max (a b : Ω) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

theorem norm_sub_le_max (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact norm_add_le_max _ _

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    have := norm_add_le_max (a - b) b; rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := norm_sub_le_max a (a - b); rwa [sub_sub_cancel] at this
  rcases le_total ‖a‖ ‖a - b‖ with h3 | h3
  · rw [max_eq_right h3] at h2; linarith
  · rw [max_eq_left h3] at h2; rw [max_eq_right h.le] at h1; linarith

theorem norm_mul_sub_mul_lt_norm_mul {a b a' b' : Ω} (h : ‖a - b‖ < ‖b‖) (h' : ‖a' - b'‖ < ‖b'‖) :
    ‖a * a' - b * b'‖ < ‖b * b'‖ := by
  have hn' : ‖a'‖ = ‖b'‖ := norm_eq_of_norm_sub_lt h'
  have hb : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hb' : 0 < ‖b'‖ := lt_of_le_of_lt (norm_nonneg _) h'
  have e : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  have hbb : ‖b * b'‖ = ‖b‖ * ‖b'‖ := norm_mul _ _
  rw [e, hbb]
  refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hn']; exact mul_lt_mul_of_pos_right h hb'
  · rw [norm_mul]; exact mul_lt_mul_of_pos_left h' hb

theorem norm_sub_lt_norm_cancel_right {a b a' b' : Ω} (h : ‖a * a' - b * b'‖ < ‖b * b'‖) (h' : ‖a' - b'‖ < ‖b'‖) :
    ‖a - b‖ < ‖b‖ := by
  have hn' : ‖a'‖ = ‖b'‖ := norm_eq_of_norm_sub_lt h'
  have hb' : 0 < ‖b'‖ := lt_of_le_of_lt (norm_nonneg _) h'
  have hb : 0 < ‖b‖ := by
    rcases (norm_nonneg b).lt_or_eq with hb | hb
    · exact hb
    · exfalso; rw [norm_mul, ← hb, zero_mul] at h; exact absurd h (not_lt.2 (norm_nonneg _))
  have e : (a - b) * a' = (a * a' - b * b') - b * (a' - b') := by ring
  have h2 : ‖b * (a' - b')‖ < ‖b * b'‖ := by
    rw [norm_mul, norm_mul]; exact mul_lt_mul_of_pos_left h' hb
  have h3 : ‖(a - b) * a'‖ < ‖b * b'‖ := by
    rw [e]; exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt h h2)
  rw [norm_mul, norm_mul, hn'] at h3
  exact lt_of_mul_lt_mul_right h3 hb'.le

theorem norm_pow_sub_pow_lt_norm_pow {a b : Ω} (h : ‖a - b‖ < ‖b‖) (n : ℕ) : ‖a ^ n - b ^ n‖ < ‖b ^ n‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact norm_mul_sub_mul_lt_norm_mul ih h

theorem norm_prod_sub_prod_lt_norm_prod {ι : Type*} (s : Finset ι) (f g : ι → Ω) (h : ∀ i, ‖f i - g i‖ < ‖g i‖) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < ‖∏ i ∈ s, g i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj]; exact norm_mul_sub_mul_lt_norm_mul (h j) ih

end UltrametricEstimates

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates in
theorem isCenteredPoint_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (π : C.R →ₐ[k] Ω)
    (h : IsInUnitBall (normValuation Ω) C.R C.x π) : IsCentredPoint C.R C.x π := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h1 : ‖π f - f‖ < 1 := Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates.normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one h f)
    have hf1 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C f f.2
    have hle : ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
      have := norm_add_le_max (π f - f) (f : Ω); rwa [sub_add_cancel] at this
    exact ⟨hle.trans (max_le h1.le hf1), fun hlt => lt_of_le_of_lt hle (max_lt h1 hlt)⟩
  · have := normValuation_lt_normValuation_iff.1 (h.2 i f hf)
    rw [hf] at this
    exact Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates.norm_eq_of_norm_sub_lt this

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates in
theorem norm_sub_lt_norm_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (T : Subalgebra k Ω) (hChartLeT : C.R ≤ T)
    (ψ : T →ₐ[k] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1)
    (hx : ∀ j, ‖ψ ⟨C.x j, hChartLeT (C.x_mem j).1⟩ - C.x j‖ < ‖C.x j‖)
    {μ : Ω} (hμ : C.IsMonomial μ) (hμT : μ ∈ C.R) : ‖ψ ⟨μ, hChartLeT hμT⟩ - μ‖ < ‖μ‖ := by
  classical
  obtain ⟨e, heR, he1, c, rfl⟩ := hμ
  have he : ‖e‖ = 1 := congrArg NNReal.toReal he1
  let xT : Fin C.r → T := fun j => ⟨C.x j, hChartLeT (C.x_mem j).1⟩
  have hx0 : ∀ j, C.x j ≠ 0 := fun j => C.valIndep.1 j
  let cp : Fin C.r → ℕ := fun j => (c j).toNat
  let cm : Fin C.r → ℕ := fun j => (-c j).toNat
  have hc : ∀ j, C.x j ^ c j = C.x j ^ cp j / C.x j ^ cm j := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]
    congr 1; simp only [cp, cm]; omega
  have hprod : ∏ j, C.x j ^ c j = (∏ j, C.x j ^ cp j) / ∏ j, C.x j ^ cm j := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun j _ => hc j
  have hBm0 : ∏ j, C.x j ^ cm j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  let A : T := ∏ j, xT j ^ cp j
  let Bm : T := ∏ j, xT j ^ cm j
  have hA : (A : Ω) = ∏ j, C.x j ^ cp j := by simp [A, xT]
  have hBm : (Bm : Ω) = ∏ j, C.x j ^ cm j := by simp [Bm, xT]
  let eT : T := ⟨e, hChartLeT heR⟩
  have key : (⟨e * ∏ j, C.x j ^ c j, hChartLeT hμT⟩ : T) * Bm = eT * A := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hA, hBm, eT]
    rw [hprod, mul_assoc, div_mul_cancel₀ _ hBm0]
  have hk := congrArg ψ key
  simp only [map_mul] at hk
  have keyΩ : (e * ∏ j, C.x j ^ c j) * (Bm : Ω) = e * (A : Ω) := congrArg Subtype.val key
  have hrE : ‖ψ eT - e‖ < ‖e‖ := by rw [he]; exact h1 eT
  have hrA : ‖ψ A - A‖ < ‖(A : Ω)‖ := by
    rw [hA]; simp only [A, map_prod, map_pow]
    exact norm_prod_sub_prod_lt_norm_prod Finset.univ (fun j => ψ (xT j) ^ cp j) (fun j => C.x j ^ cp j) fun j => norm_pow_sub_pow_lt_norm_pow (hx j) (cp j)
  have hrB : ‖ψ Bm - Bm‖ < ‖(Bm : Ω)‖ := by
    rw [hBm]; simp only [Bm, map_prod, map_pow]
    exact norm_prod_sub_prod_lt_norm_prod Finset.univ (fun j => ψ (xT j) ^ cm j) (fun j => C.x j ^ cm j) fun j => norm_pow_sub_pow_lt_norm_pow (hx j) (cm j)
  refine norm_sub_lt_norm_cancel_right (a' := ψ Bm) (b' := (Bm : Ω)) ?_ hrB
  rw [hk, keyΩ]; exact norm_mul_sub_mul_lt_norm_mul hrE hrA

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates in
theorem isInUnitBall_comp_inclusion {L : IntermediateField k Ω} (C C' : ValuationChart (normValuation Ω) L) (h : C.R ≤ C'.R) (hM : ∀ i, C'.IsMonomial (C.x i))
    (π : C'.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) C'.R C'.x π) : IsInUnitBall (normValuation Ω) C.R C.x (π.comp (Subalgebra.inclusion h)) := by
  obtain ⟨θ, hθ, hθ'⟩ := hπ.1
  refine ⟨⟨θ, hθ, fun f => ?_⟩, fun i f hf => ?_⟩
  · have := hθ' (Subalgebra.inclusion h f)
    rw [Subalgebra.coe_inclusion] at this
    exact this
  · have hfi : Subalgebra.inclusion h f = ⟨C.x i, h (C.x_mem i).1⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_inclusion, hf])
    rw [AlgHom.comp_apply, hfi, hf]
    exact normValuation_lt_normValuation_iff.2 (norm_sub_lt_norm_of_isMonomial C' C'.R le_rfl π (fun g => Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates.normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one hπ g))
      (fun j => normValuation_lt_normValuation_iff.1 (hπ.2 j ⟨C'.x j, (C'.x_mem j).1⟩ rfl)) (hM i) (h (C.x_mem i).1))

theorem exists_inBall_comp_inclusion_eq (hTP : PointsExtendToToricRefinement k Ω) {L : IntermediateField k Ω} (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C')
    (h : C.R ≤ C'.R) (π : C.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) :
    ∃ π', IsInUnitBall (normValuation Ω) C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π := by
  obtain ⟨π', -, hc, hb⟩ := hTP L C C' h hT π (isCenteredPoint_of_isInUnitBall C π hπ)
  exact ⟨π', hb hπ, hc⟩

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitBallInclusion

section MonomialNormComparison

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

section
variable {L : IntermediateField k Ω}

theorem isMonomial_of_norm_eq_one (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖ = 1) : C.IsMonomial e :=
  C.isMonomial_of_valuation_eq_one he (NNReal.eq h1)

theorem isMonomial_monomialCoords (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := C.isMonomial_monomialCoords i

theorem isMonomial_mul (C : ValuationChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) :=
  hf.mul hg

theorem isMonomial_zpow (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := hf.zpow n

theorem isMonomial_prod (C : ValuationChart (normValuation Ω) L) {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, C.IsMonomial (f i)) :
    C.IsMonomial (∏ i ∈ s, f i) := ValuationChart.IsMonomial.prod s h

theorem isMonomial_of_isDominatedBy {C C' : ValuationChart (normValuation Ω) L} (h : C.IsDominatedBy C') {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f :=
  hf.of_le h.1.1 h.2

theorem hasMonomialDenominators_trans (C : ValuationChart (normValuation Ω) L) {A A' : Subalgebra k Ω} (h1 : C.HasMonomialDenominators A')
    (h2 : ∀ g ∈ A', ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A) (hA : A ≤ C.R) : C.HasMonomialDenominators A := by
  refine ⟨hA, fun f hf => ?_⟩
  obtain ⟨b, hb, hbm, hfb⟩ := h1.2 f hf
  obtain ⟨m, hm, hmm, hbmA⟩ := h2 b hb
  obtain ⟨m'', hm'', hmm'', hfbm⟩ := h2 _ hfb
  refine ⟨b * m * m'', mul_mem hbmA hm'', (hbm.mul hmm).mul hmm'', ?_⟩
  have : f * (b * m * m'') = f * b * m'' * m := by ring
  rw [this]; exact mul_mem hfbm hm

theorem exists_isMonomial_mul_mem_of_mem_sup_adjoin (C : ValuationChart (normValuation Ω) L) (A B : Subalgebra k Ω) (s : Set Ω)
    (hB : ∀ g ∈ B, ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A) (hs : ∀ g ∈ s, ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A) :
    ∀ g ∈ B ⊔ Algebra.adjoin k s, ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A := by
  let T : Subalgebra k Ω :=
    { carrier := {g | ∃ m ∈ A, C.IsMonomial m ∧ g * m ∈ A}
      mul_mem' := by
        rintro a b ⟨m, hm, hmm, ham⟩ ⟨m', hm', hmm', hbm⟩
        refine ⟨m * m', mul_mem hm hm', hmm.mul hmm', ?_⟩
        have : a * b * (m * m') = (a * m) * (b * m') := by ring
        rw [this]; exact mul_mem ham hbm
      add_mem' := by
        rintro a b ⟨m, hm, hmm, ham⟩ ⟨m', hm', hmm', hbm⟩
        refine ⟨m * m', mul_mem hm hm', hmm.mul hmm', ?_⟩
        have : (a + b) * (m * m') = (a * m) * m' + (b * m') * m := by ring
        rw [this]; exact add_mem (mul_mem ham hm') (mul_mem hbm hm)
      algebraMap_mem' := fun c => ⟨1, one_mem _, C.isMonomial_one, by
        rw [mul_one]; exact A.algebraMap_mem c⟩ }
  have hle : B ⊔ Algebra.adjoin k s ≤ T :=
    sup_le (fun g hg => hB g hg) (Algebra.adjoin_le fun g hg => hs g hg)
  exact fun g hg => hle hg

end

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace UnitMultiples

theorem normValuation_lt_normValuation_iff (a b : Ω) : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  show ‖a‖₊ < ‖b‖₊ ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem norm_eq_one_of_normValuation_eq_one {a : Ω} (h : normValuation Ω a = 1) : ‖a‖ = 1 := by
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
  simpa using this

theorem norm_sub_lt_norm_iff_of_eq_mul_unit {πy πz πε y z ε : Ω} (hz : z = ε * y) (hπz : πz = πε * πy) (hε : ‖ε‖ = 1)
    (hd : ‖πε - ε‖ < 1) : ‖πz - z‖ < ‖z‖ ↔ ‖πy - y‖ < ‖y‖ := by
  have hπε : ‖πε‖ = 1 := by
    have e1 : πε = ε + (πε - ε) := by ring
    have hle : ‖πε‖ ≤ 1 := by
      rw [e1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hε.le hd.le)
    have hge : 1 ≤ ‖πε‖ := by
      have e2 : ε = πε - (πε - ε) := by ring
      refine le_of_not_gt fun hlt => ?_
      have : ‖ε‖ < 1 := by
        rw [e2, sub_eq_add_neg]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt (by rwa [norm_neg]))
      rw [hε] at this; exact lt_irrefl _ this
    exact le_antisymm hle hge
  have hzn : ‖z‖ = ‖y‖ := by rw [hz, norm_mul, hε, one_mul]
  have hdec : πz - z = πε * (πy - y) + (πε - ε) * y := by rw [hz, hπz]; ring
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [hzn, norm_zero]
    exact ⟨fun h => absurd h (not_lt.2 (norm_nonneg _)), fun h => absurd h (not_lt.2 (norm_nonneg _))⟩
  have he : ‖(πε - ε) * y‖ < ‖y‖ := by
    rw [norm_mul]; exact mul_lt_of_lt_one_left (norm_pos_iff.2 hy0) hd
  have hdn : ‖πε * (πy - y)‖ = ‖πy - y‖ := by rw [norm_mul, hπε, one_mul]
  rw [hzn, hdec]
  constructor
  · intro h
    have e3 : πε * (πy - y) = (πε * (πy - y) + (πε - ε) * y) + -((πε - ε) * y) := by ring
    rw [← hdn, e3]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h (by rwa [norm_neg]))
  · intro h
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (by rwa [hdn]) he)

theorem normValuation_sub_lt_iff_of_eq_mul_unit (S : Subalgebra k Ω) (π : S →ₐ[k] Ω) (h1 : ∀ f : S, normValuation Ω (π f - f) < 1) (y z ε : S)
    (hz : (z : Ω) = ε * y) (hε : normValuation Ω (ε : Ω) = 1) :
    normValuation Ω (π z - z) < normValuation Ω (z : Ω) ↔ normValuation Ω (π y - y) < normValuation Ω (y : Ω) := by
  have hzS : z = ε * y := Subtype.ext (by rw [hz]; rfl)
  have hd : ‖π ε - ε‖ < 1 := by
    have := h1 ε
    rw [show (1 : ℝ≥0) = normValuation Ω 1 from (map_one _).symm, normValuation_lt_normValuation_iff, norm_one] at this
    exact this
  rw [normValuation_lt_normValuation_iff, normValuation_lt_normValuation_iff]
  exact norm_sub_lt_norm_iff_of_eq_mul_unit hz (by rw [hzS, map_mul]) (norm_eq_one_of_normValuation_eq_one hε) hd

end UnitMultiples

theorem isUnitBallOfDynamics_of_localHenselization_eq (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (C₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    {L' : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L') {κ' : Subfield Ω} (hG₀ : C₀.IsCenterOfFiniteType κg) (hG' : C'.IsCenterOfFiniteType κ')
    (hL : localHenselization κg (normValuation Ω) C₀.R = localHenselization κ' (normValuation Ω) C'.R)
    (hr : C'.r = C₀.r)
    (hx : ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization κg (normValuation Ω) C₀.R ∧ normValuation Ω (C'.x i / C₀.x (Fin.cast hr i)) = 1)
    (hball : ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z) :
    IsUnitBallOfDynamics Z D C₀ := by
  refine ⟨hG₀, fun S hS P => ?_⟩
  have hS' : (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R := hS.trans hL
  rw [hball S hS' P]
  have hk : ∀ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ↔ IsInUnitBall (normValuation Ω) S C₀.x π := by
    intro π
    have memS : ∀ g, g ∈ localHenselization κg (normValuation Ω) C₀.R → g ∈ S := fun g hg => by
      rw [← SetLike.mem_coe, hS]; exact hg
    have memS' : ∀ g, g ∈ localHenselization κ' (normValuation Ω) C'.R → g ∈ S := fun g hg => by
      rw [← SetLike.mem_coe, hS']; exact hg
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i₀ f hf => ?_⟩
      have hci : Fin.cast hr (Fin.cast hr.symm i₀) = i₀ := Fin.ext rfl
      obtain ⟨hεL, hε1⟩ := hx (Fin.cast hr.symm i₀)
      rw [hci] at hεL hε1
      let z : S := ⟨C'.x (Fin.cast hr.symm i₀), memS' _ (mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG') (C'.x_mem _).1)⟩
      let ε : S := ⟨_, memS _ hεL⟩
      have hz : (z : Ω) = ε * f := by
        show C'.x (Fin.cast hr.symm i₀) = C'.x (Fin.cast hr.symm i₀) / C₀.x i₀ * f
        rw [hf, div_mul_cancel₀ _ (C₀.monomialCoords_ne_zero i₀)]
      have := (UnitMultiples.normValuation_sub_lt_iff_of_eq_mul_unit S π (IsInUnitBall.normValuation_sub_lt_one (x := C'.x) ⟨h1, h2⟩) f z ε hz hε1).1 (h2 _ z rfl)
      rwa [hf] at this ⊢
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i f hf => ?_⟩
      obtain ⟨hεL, hε1⟩ := hx i
      let y : S := ⟨C₀.x (Fin.cast hr i), memS _ (mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG₀) (C₀.x_mem _).1)⟩
      let ε : S := ⟨_, memS _ hεL⟩
      have hz : (f : Ω) = ε * y := by
        show (f : Ω) = C'.x i / C₀.x (Fin.cast hr i) * C₀.x (Fin.cast hr i)
        rw [hf, div_mul_cancel₀ _ (C₀.monomialCoords_ne_zero _)]
      have := (UnitMultiples.normValuation_sub_lt_iff_of_eq_mul_unit S π (IsInUnitBall.normValuation_sub_lt_one (x := C₀.x) ⟨h1, h2⟩) y f ε hz hε1).2 (h2 _ y rfl)
      rwa [hf] at this ⊢
  exact exists_congr fun π => and_congr_left fun _ => hk π

namespace UnitMultiples

theorem mem_adjoinTuple_of_mem (Z : GaussExtension Y) {g : Ω} (hg : g ∈ K) : g ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hg)

theorem isMonomial_extendedPoint_and_norm_eq_of_isMonomial (Z : GaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω] {g : Ω} (hg : g ∈ X.C₃.R) (hm : X.C₃.IsMonomial g)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = g) : Z.R₁.IsMonomial (Z.Qb f) ∧ ‖Z.Qb f‖ = ‖g‖ := by
  have hgK : g ∈ K := X.C₃.mem_of_mem_centerRing hg
  refine ⟨(Z.above f (by rw [hf]; exact hg)).2.2 (by rw [hf]; exact hm), ?_⟩
  let b : centerSubring X.C₃ := ⟨⟨g, hgK⟩, hg⟩
  have h1 : ((inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K) : adjoinTuple K ![Y.u]) : Ω) = f := by
    rw [IntermediateField.coe_inclusion]; exact hf.symm
  rw [Z.Qb_Q _ f h1]
  exact norm_embedding_eq_of_isMonomial b hm

end UnitMultiples

theorem isMonomial_extendedPoint_and_norm_lt_one (Z : GaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω] (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : Ω)
    (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) (he : e ∈ X.C₂.R) (he1 : ‖e‖ = 1)
    (hf : (f : Ω) = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) (hf1 : ‖(f : Ω)‖ < 1) :
    Z.R₁.IsMonomial (Z.Qb f) ∧ ‖Z.Qb f‖ < 1 := by
  have he3 : e ∈ X.C₃.R := (X.h₃ true).le.1.1 he
  have hx3 : ∀ j, X.C₂.x j ∈ X.C₃.R := fun j => (X.h₃ true).le.1.1 (X.C₂.x_mem j).1
  let e' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨e, UnitMultiples.mem_adjoinTuple_of_mem Z (X.C₃.mem_of_mem_centerRing he3)⟩
  let x' : Fin X.C₂.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun j => ⟨X.C₂.x j, UnitMultiples.mem_adjoinTuple_of_mem Z (X.C₃.mem_of_mem_centerRing (hx3 j))⟩
  let v' : Fin (Z.m + 1) → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun l => ⟨allGaussVars Z l, variables_mem_adjoinTuple Z l⟩
  have hfF : f = e' * (∏ j, x' j ^ α j) * ∏ l, v' l ^ β l := by
    apply Subtype.ext
    push_cast
    exact hf
  have hE := UnitMultiples.isMonomial_extendedPoint_and_norm_eq_of_isMonomial Z he3 (isMonomial_of_norm_eq_one X.C₃ he3 he1) e' rfl
  have hX := fun j => UnitMultiples.isMonomial_extendedPoint_and_norm_eq_of_isMonomial Z (hx3 j) (isMonomial_of_isDominatedBy (X.h₃ true).le (isMonomial_monomialCoords X.C₂ j)) (x' j) rfl
  have hV : ∀ l, Z.Qb (v' l) = allGaussVars Z l := fun l => extendedPoint_variables Z l (v' l) rfl
  have hVm : ∀ l, Z.R₁.IsMonomial (allGaussVars Z l) := fun l => by
    refine Fin.cases ?_ (fun j => ?_) l
    · exact Z.mono.1
    · exact Z.mono.2 j
  have hQ : Z.Qb f = Z.Qb e' * (∏ j, Z.Qb (x' j) ^ α j) * ∏ l, allGaussVars Z l ^ β l := by
    rw [hfF, map_mul, map_mul, map_prod, map_prod]
    simp only [map_zpow₀, hV]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact (hE.1.mul (ValuationChart.IsMonomial.prod _ fun j _ => (hX j).1.zpow _)).mul
      (ValuationChart.IsMonomial.prod _ fun l _ => (hVm l).zpow _)
  · have hn : ‖Z.Qb f‖ = ‖(f : Ω)‖ := by
      rw [hQ, hf]
      simp only [norm_mul, norm_prod, norm_zpow, hE.2, fun j => (hX j).2]
    rw [hn]; exact hf1

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end MonomialNormComparison

section ChartVariables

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

theorem isMonomial_of_le_of_isMonomial_monomialCoords {L L' : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) L} {C' : ValuationChart (normValuation Ω) L'} (hR : C.R ≤ C'.R)
    (hx : ∀ i, C'.IsMonomial (C.x i)) {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f := by
  obtain ⟨e, he, he1, c, rfl⟩ := hf
  exact isMonomial_mul C' (isMonomial_of_norm_eq_one C' (hR he) (congrArg NNReal.toReal he1))
    (isMonomial_prod C' _ _ fun i _ => isMonomial_zpow C' (hx i) (c i))

theorem range_variables (Z : GaussExtension Y) : Set.range (allGaussVars Z) = insert Y.u (Set.range Z.b) :=
  Fin.range_cons _ _

theorem norm_variables_lt_one (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : ‖allGaussVars Z i‖ < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
    rw [Fin.append_left, Fin.append_left] at this
    have h : ‖Y.u‖₊ = Y.ru := this
    show ‖Y.u‖ < 1
    rw [← coe_nnnorm, h]
    exact_mod_cast Y.ru_lt
  · have h : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
    show ‖Z.b j‖ < 1
    rw [← coe_nnnorm, h]
    exact_mod_cast (Z.r_mem j).2

theorem comp_inclusion_comp_inclusion {A B C : Subalgebra k Ω} (h₁ : A ≤ B) (h₂ : B ≤ C) (π : C →ₐ[k] Ω) :
    (π.comp (Subalgebra.inclusion h₂)).comp (Subalgebra.inclusion h₁) = π.comp (Subalgebra.inclusion (h₁.trans h₂)) :=
  AlgHom.ext fun x => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
    exact congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion,
      Subalgebra.coe_inclusion]))

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ChartVariables

section AffineModelCenterToHenselization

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

theorem of_isAffineModel_of_mapsCenterToHenselization (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hp : p.Prime) (hch : CharP k p)
    (hD : DynamicsExists (X := X) (Y := Y)) (hS : SpecialisationWithChartsExists (X := X) (Y := Y)) (hT : StableToricRefinementExists (X := X) (Y := Y))
    (hC2 : ExistsRefinedSecondChart (X := X) (Y := Y)) (hGaussTuples : GaussTuplesOfAdjunctions (X := X) (Y := Y))
    (hGI : ∀ Z : GaussExtension Y, IsGenericParam Z (identityPoint Z) (scaledParameters Y)) (hPointsExtend : PointsExtendToHenselization k Ω) (hTP : PointsExtendToToricRefinement k Ω) (hStabilityCriteriaHold : StabilityProperties k Ω)
    (hP1 : ExistsProductChart k Ω) (hRankOneFunctionFieldVal : IsValuedFunctionFieldOverGround κg K) (hGK : IsGaussTuple (normValuation Ω) K.val a 1)
    (Z : GaussExtension Y) (hOK : Z.LiftsCloseMoves) (j : Fin Z.m) (hj : Z.r j = Y.ru) (J : Set (Fin n)) (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel κg (normValuation Ω) K A₂)
    (hC₂A : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (hJ : ∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g)
    (hΘp : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g)
    (hTor : ∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
      MapsCenterToHenselization Y.pushedGround Z.R₁ a g)
    (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ∃ (μ : Ω) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e) :
    Z.HasDescendedChart J A₂ Ψ := by
  classical
  have hw := normValuation_algebraMap_eq_one_of_isLargeHahnField hB
  have hChartMonomialProperties := LocalUniformizationCharts.TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn (k := k) (Ω := Ω) (w := normValuation Ω) hw
  obtain ⟨hGa, hGb, -, -, hGac, hGbc, hGv⟩ := hGaussTuples Z hGK
  obtain ⟨C₂', A₂', ⟨hA₂'aff, hA₂'c, hden2, hmono2, hmonov, hν, hle2⟩, hxs, hZ₁, -⟩ :=
    hC2 Z hB ‹_› ‹_› ‹_› hGv A₂ hA₂ hC₂A ∅
  let qx : Fin C₂'.r → Ω := fun i => Z.Qb ⟨C₂'.x i, mem_of_mem_centerRing C₂' (C₂'.x_mem i).1⟩
  have hqx : ∀ i, Z.R₁.IsMonomial (qx i) ∧ ‖qx i‖ < 1 := fun i => by
    obtain ⟨e, α, β, he, he1, hxe⟩ := hxs i
    exact isMonomial_extendedPoint_and_norm_lt_one Z _ e α β he he1 hxe (normValuation_lt_one_iff.1 (C₂'.x_mem i).2)
  have hmv1 : ∀ i, Z.R₁.IsMonomial (allGaussVars Z i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Z.mono.1
    · exact Z.mono.2 j
  let Ψ₁ : Finset Ω := Finset.univ.image (allGaussVars Z) ∪ Finset.univ.image qx
  have hΨ₁ : ∀ ψ ∈ Ψ₁, Z.R₁.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hmv1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact (hqx i).1
  obtain ⟨R₁', hLE1, hSees1, -, hx1, hxy1, hW1, hR1⟩ := LocalUniformizationCharts.TrivialOnGroundField.toricRefinement_of_isTrivialOn hw _ Z.R₁ Ψ₁ hΨ₁
  have hT1 : IsToricRefinement Z.R₁ R₁' := ⟨hLE1, hx1, hxy1, hW1, hR1⟩
  have hden1 : R₁'.HasMonomialDenominators (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb) :=
    hasMonomialDenominators_trans R₁' hLE1.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := Z.den.2 g hg
      exact ⟨m, hm, isMonomial_of_isDominatedBy hLE1 hmM, hgm⟩) (Z.den.1.trans hLE1.1.1)
  have hmono1 : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i) :=
    ⟨isMonomial_of_isDominatedBy hLE1 Z.mono.1, fun i => isMonomial_of_isDominatedBy hLE1 (Z.mono.2 i)⟩
  have habove1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)) := fun f hf => by
    obtain ⟨h1, h2, h3⟩ := Z.above f hf
    exact ⟨hLE1.1.1 h1, fun h => ((hChartMonomialProperties _ Z.R₁).2.2.2 R₁' hLE1).1 _ (h2 h), fun h => isMonomial_of_isDominatedBy hLE1 (h3 h)⟩
  have hnu1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f) :=
    fun f hf => ((hChartMonomialProperties _ Z.R₁).2.2.2 R₁' hLE1).1 _ (Z.nu f hf)
  have fixv : ∀ {κ' : Subfield Ω} {L : IntermediateField k Ω} {M : ℕ} {v : Fin M → Ω} (Φ : AutomorphismFamily κ' L v) (g : Ω ≃ₐ[k] Ω),
      (∀ f ∈ adjoinTuple L v, g f = Φ.g f) → ∀ i, g (v i) = v i := fun Φ g hg i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range _) ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)), Φ.apply_param_eq i]
  have hΘp' : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround R₁' (Fin.append a Y.c) g := by
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hΘp
    exact ⟨g, hg1, hg2, hg3, (hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType _ _ g hGbc hg1 (fixv Y.Θp g hg2)
      (Y.Θp.isUniformlyNearId_toAlgEquiv.congr fun c hc => hg2 c ((le_sup_left : Y.Q.fieldRange ≤ _) (Y.vff.1.mem_of_mem_ground c hc)))).2.1 R₁' hT1 hg4⟩
  have hJ' : ∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround R₁' (Fin.append a Y.c) g := by
    intro t ht
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hJ t ht
    exact ⟨g, hg1, hg2, hg3, (hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType _ _ g hGbc hg1 (fixv (Y.FF₁ t) g hg2)
      ((Y.FF₁ t).isUniformlyNearId_toAlgEquiv.congr fun c hc => hg2 c ((le_sup_left : Y.Q.fieldRange ≤ _) (Y.vff.1.mem_of_mem_ground c hc)))).2.1 R₁' hT1 hg4⟩
  have hTor' : ∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
      MapsCenterToHenselization Y.pushedGround R₁' a g := fun g hg => (hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType _ a g hGb hg.1 hg.2.1 (isUniformlyNearId_of_forall_eq (by
        rintro _ ⟨c, hc, rfl⟩
        exact hg.2.2.1 _ ⟨⟨c, X.mem_of_mem_ground _ hc⟩, rfl⟩))).2.1 R₁' hT1 (hTor g hg)
  let Z' : GaussExtension Y := withFirstChart Z R₁' hden1 hmono1 habove1 hnu1
  have hOK' : Z'.LiftsCloseMoves := liftsCloseMoves_withFirstChart hTP hP1 hB Z hGb R₁' hT1 hden1 hmono1 habove1 hnu1 hOK
  obtain ⟨D, hLev, hΘ, hΘi, hCl, hE0, hE1, hGen, hb1, hsm, hti⟩ := hD Z' hB ‹_› ‹_› ‹_› hOK' hGa hGb hΘp'
  have hIFv : ∀ i, R₁'.IsMultipleOfFullMonomial (allGaussVars Z i) := fun i =>
    (hSees1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).2.2
      (normValuation_lt_one_iff.2 (norm_variables_lt_one Z i))
  have hIFq : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → R₁'.IsMultipleOfFullMonomial (Z.Qb f) := fun i f hf => by
    have e : f = ⟨C₂'.x i, mem_of_mem_centerRing C₂' (C₂'.x_mem i).1⟩ := Subtype.ext hf
    rw [e]
    exact (hSees1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).2.2
      (normValuation_lt_one_iff.2 (hqx i).2)
  obtain ⟨ϑ, A₁', C', -, hϑv, hA₁'aff, -, -, hTh, hϑA, hA₂C', hfull, hdenC', hxrat, hballC'⟩ :=
    hS Z' j hj D hLev hΘ hΘi hCl hE0 hE1 hGen hb1 hsm hti hB ‹_› ‹_› ‹_› hIFv hΘp' hGac hGbc hRankOneFunctionFieldVal A₂ hA₂ hC₂A
      C₂' A₂' hA₂'aff hA₂'c hden2 hle2 hmono2 hmonov hν hIFq hxs hZ₁
  obtain ⟨C₀, hG₀, hC₀den, hC₂'LE, hlh, hr, hxr⟩ := HahnFieldRefinements.chartDescendsAlongEmbedding hw κg (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₁' A₂' C₂' ϑ C'
    hTh.1 Z.full_adjoinTuple_gaussVars hTh.2.1 (numMonomialCoords_pos_of_norm_lt_one C' (f := Y.u) ⟨⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : adjoin k _ ≤ _)
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))⟩, hϑv 0 _ rfl⟩
      (nnnorm_ne_zero_iff.1 (Y.nnnorm_gaussVariable.trans_ne Y.ru_pos.ne')) (norm_variables_lt_one Z 0))
    hTh.2.2 hA₁'aff hA₂'aff hA₂'c hϑA hA₂C' (fun f hf h1 => hfull f hf (normValuation_lt_one_iff.1 h1)) hdenC'
    (fun i => by obtain ⟨e, h1, h2⟩ := hxrat i; exact ⟨e, h1, NNReal.eq (by simpa using h2)⟩)
  have hBall0 : IsUnitBallOfDynamics Z' D C₀ := isUnitBallOfDynamics_of_localHenselization_eq Z' D C₀ C' hG₀ hTh.2.2 hlh hr hxr hballC'
  have hC'0 : C₂'.R ≤ C₀.R := hC₂'LE.1.1
  have hmono20 : ∀ {f}, C₂'.IsMonomial f → C₀.IsMonomial f := fun h => isMonomial_of_isDominatedBy hC₂'LE h
  have hvars0 : ∀ i, allGaussVars Z i ∈ C₀.R := fun i =>
    hC'0 (hden2.1 ((le_sup_right : Algebra.adjoin k _ ≤ A₂ ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hden20 : C₀.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans C₀ hC₀den (fun g hg => by
      have hg' : g ∈ C₂'.R := by show g ∈ (C₂'.R : Set Ω); rw [hA₂'c]; exact le_centerSubalgebra A₂' hg
      obtain ⟨m, hm, hmM, hgm⟩ := hden2.2 g hg'
      exact ⟨m, hm, hmono20 hmM, hgm⟩) (hden2.1.trans hC'0)
  have hmonoC20 : ∀ {f}, X.C₂.IsMonomial f → C₀.IsMonomial f := fun h => hmono20 (isMonomial_of_le_of_isMonomial_monomialCoords hle2 hmono2 h)
  have hone0 : C₀.IsMonomial 1 := isMonomial_of_norm_eq_one C₀ (one_mem _) norm_one
  have hA0C0 : X.C₁.R ⊔ Algebra.adjoin k (Set.range (allGaussVars Z)) ≤ C₀.R :=
    sup_le (fun x hx => hC'0 (hle2 (firstChart_subset_secondChart X hx))) (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hvars0 i))
  have hden0 : C₀.HasMonomialDenominators (X.C₁.R ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans C₀ hden20 (exists_isMonomial_mul_mem_of_mem_sup_adjoin C₀ _ A₂ _ (fun g hg => by
        have hg2 : g ∈ X.C₂.R := by show g ∈ (X.C₂.R : Set Ω); rw [hC₂A]; exact le_centerSubalgebra A₂ hg
        obtain ⟨m, hm, hmM, hgm⟩ := (X.h₂ true).le.1.2 g hg2
        exact ⟨m, (le_sup_left : X.C₁.R ≤ _) hm, hmonoC20 hmM, (le_sup_left : X.C₁.R ≤ _) hgm⟩)
      (fun g hg => ⟨1, one_mem _, hone0, by
        rw [mul_one]; exact (le_sup_right : Algebra.adjoin k _ ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin hg)⟩)) hA0C0
  have hmono0 : ∀ i, C₀.IsMonomial (X.C₂.x i) := fun i => hmono20 (hmono2 i)
  have hC₂0 : (X.C₂.R : Set Ω) ⊆ C₀.R := fun x hx => hC'0 (hle2 hx)
  obtain ⟨R₀', hTR', hstab⟩ := hT Z' D hLev hΘ hΘi hCl hE0 hE1 hGen hb1 hsm hti hB ‹_› ‹_› ‹_› hGa hp hch J
    hJ' hTor' C₀ _ hBall0 hden0 le_rfl hmono0 hC₂0
  have hmono0' : ∀ {f}, C₀.IsMonomial f → R₀'.IsMonomial f := fun h => isMonomial_of_isDominatedBy hTR'.1 h
  let Ψ₀ : Finset Ω := Ψ ∪ Finset.univ.image (allGaussVars Z)
  have hΨ₀ : ∀ ψ ∈ Ψ₀, R₀'.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨μ, e₀, e, hμ, rfl⟩ := hΨ ψ h
      apply hmono0'
      exact isMonomial_mul C₀ (isMonomial_mul C₀ (hmonoC20 hμ) (isMonomial_zpow C₀ (hmono20 (hmonov 0)) e₀))
        (isMonomial_prod C₀ _ _ fun i _ => isMonomial_zpow C₀ (hmono20 (hmonov i.succ)) (e i))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hmono0' (hmono20 (hmonov i))
  obtain ⟨R₀'', hLE'', hSees'', -, hx'', hxy'', hW'', hR''⟩ := LocalUniformizationCharts.TrivialOnGroundField.toricRefinement_of_isTrivialOn hw _ R₀' Ψ₀ hΨ₀
  have hTR'' : IsToricRefinement R₀' R₀'' := ⟨hLE'', hx'', hxy'', hW'', hR''⟩
  have hden' : R₀'.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans R₀' hTR'.1.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := hden20.2 g hg
      exact ⟨m, hm, hmono0' hmM, hgm⟩) (hden20.1.trans hTR'.1.1.1)
  have hden'' : R₀''.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans R₀'' hLE''.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := hden'.2 g hg
      exact ⟨m, hm, isMonomial_of_isDominatedBy hLE'' hmM, hgm⟩) (hden'.1.trans hLE''.1.1)
  have h0'' : C₀.R ≤ R₀''.R := hTR'.1.1.1.trans hLE''.1.1
  refine ⟨R₀'', by rw [← range_variables Z]; exact hden'', fun i => isMonomial_of_isDominatedBy hLE'' (hmono0' (hmono0 i)),
    hSees'' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))),
    fun i => hSees'' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.succ))),
    fun ψ hψ => hSees'' ψ (Finset.mem_union_left _ hψ), (hstab R₀'' (Or.inr hTR'')).1,
    (hstab R₀'' (Or.inr hTR'')).2, fun π hπ => ?_⟩
  have hres0 : ∀ π', IsInUnitBall (normValuation Ω) R₀''.R R₀''.x π' →
      IsInUnitBall (normValuation Ω) C₀.R C₀.x (π'.comp (Subalgebra.inclusion h0'')) := fun π' hπ' =>
    isInUnitBall_comp_inclusion C₀ R₀'' h0'' (fun i => isMonomial_of_isDominatedBy hLE'' (hmono0' (isMonomial_monomialCoords C₀ i))) π' hπ'
  have hext0 : ∀ π', IsInUnitBall (normValuation Ω) C₀.R C₀.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₀''.R R₀''.x π'' ∧ π''.comp (Subalgebra.inclusion h0'') = π' := fun π' hπ' => by
    obtain ⟨ρ₁, hρ₁, hc₁⟩ := exists_inBall_comp_inclusion_eq hTP C₀ R₀' hTR' hTR'.1.1.1 π' hπ'
    obtain ⟨ρ₂, hρ₂, hc₂⟩ := exists_inBall_comp_inclusion_eq hTP R₀' R₀'' hTR'' hLE''.1.1 ρ₁ hρ₁
    refine ⟨ρ₂, hρ₂, ?_⟩
    rw [← comp_inclusion_comp_inclusion hTR'.1.1.1 hLE''.1.1 ρ₂, hc₂, hc₁]
  have hres1 : ∀ π', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π' →
      IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (π'.comp (Subalgebra.inclusion hLE1.1.1)) := fun π' hπ' =>
    isInUnitBall_comp_inclusion Z.R₁ R₁' hLE1.1.1 hLE1.2 π' hπ'
  have hext1 : ∀ π', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π'' ∧ π''.comp (Subalgebra.inclusion hLE1.1.1) = π' := fun π' hπ' =>
    exists_inBall_comp_inclusion_eq hTP Z.R₁ R₁' hT1 hLE1.1.1 π' hπ'
  have hax : BallConclusion Z' C₀ (π.comp (Subalgebra.inclusion h0'')) :=
    unitBallMovesCorrespond_of_isUnitBallOfDynamics hPointsExtend hGI Z' D hLev hΘ hCl hE0 hGen hb1 hB hGa hGb C₀ hBall0 hC₂0 hmono0 hvars0 _ (hres0 π hπ)
  have hax' : BallConclusion Z' R₀'' π := ballConclusion_of_comp_inclusion Z' C₀ R₀'' h0'' hres0 hext0 hvars0 hC₂0 π hax
  exact ballConclusion_of_ballConclusionOnChart Z R₁' hLE1.1.1 hres1 hext1 R₀'' π hax'

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end AffineModelCenterToHenselization

universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves

theorem hasChartDescent_of_henselianAndToricPoints
    (hD : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → DynamicsExists (X := X) (Y := Y))
    (hS : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → SpecialisationWithChartsExists (X := X) (Y := Y))
    (hT : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinementExists (X := X) (Y := Y))
    (hC2 : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ExistsRefinedSecondChart (X := X) (Y := Y))
    (hGI : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ∀ Z : GaussExtension Y, IsGenericParam Z (identityPoint Z) (Y.s' / fun _ => Y.u))
    (hPointsExtend : StandingHypotheses.{u} fun k κ _ _ _ _ => PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTP : StandingHypotheses.{u} fun k κ _ _ _ _ => PointsExtendToToricRefinement k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hStabilityCriteria : StandingHypotheses.{u} fun k κ _ _ _ _ => StabilityProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hP1 : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : HasChartDescent.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K hvff N a _ ha n FF nA ℓA X Y Z hOK hstar J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ
  obtain ⟨j, hj⟩ := hstar
  obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact of_isAffineModel_of_mapsCenterToHenselization hB (Fact.out) ‹CharP k p› (hD k κ p hinf κg K N a n FF nA ℓA X Y hvff ha)
    (hS k κ p hinf κg K N a n FF nA ℓA X Y hvff ha) (hT k κ p hinf κg K N a n FF nA ℓA X Y hvff ha)
    (hC2 k κ p hinf κg K N a n FF nA ℓA X Y hvff ha) gaussTuplesOfAdjunctions (hGI k κ p hinf κg K N a n FF nA ℓA X Y hvff ha)
    (hPointsExtend k κ p hinf) (hTP k κ p hinf) (hStabilityCriteria k κ p hinf) (hP1 k κ p hinf) hvff ha Z hOK j hj J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ

end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
