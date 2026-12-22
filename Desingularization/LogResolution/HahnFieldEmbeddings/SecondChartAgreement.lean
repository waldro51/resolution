module

public import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartRestrictionOfNear
public import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
public import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendedPointGaussVariable

@[expose] public section

section FirstChartAgreement

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SecondChartExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_on_firstChart_of_eq_on_affineModel (Z : GaussExtension Y) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP₁le : ∀ f, ‖P₁ f‖ ≤ 1)
    (Λ : X.C₂.R →ₐ[k] Ω) (hΛle : ∀ f, ‖Λ f‖ ≤ 1)
    (hA : ∀ (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (_ : (f₀ : Ω) ∈ Z.A₁) (hR : (f₀ : Ω) ∈ X.C₂.R), P₁ f₀ = Λ ⟨f₀, hR⟩)
    (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R) : P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩ := by
  have hC : ∀ x : Ω, x ∈ X.C₁.R ↔ x ∈ centerLocalization (normValuation Ω) Z.A₁ := fun x => by
    rw [← Z.hA₁.2]; rfl
  obtain ⟨g, hg, h, hh, h1, e⟩ := (hC _).1 hf
  have hgC : g ∈ X.C₁.R := (hC _).2 ⟨g, hg, 1, one_mem _, map_one _, by simp⟩
  have hhC : h ∈ X.C₁.R := (hC _).2 ⟨h, hh, 1, one_mem _, map_one _, by simp⟩
  have hiC : h⁻¹ ∈ X.C₁.R := (hC _).2 ⟨1, one_mem _, h, hh, h1, by simp⟩
  have h0 : h ≠ 0 := fun e0 => by rw [e0, map_zero] at h1; exact zero_ne_one h1
  have R1 : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let gR : centerSubalgebraSupAdjoin X.C₁ a := ⟨g, R1 hgC⟩
  let hR : centerSubalgebraSupAdjoin X.C₁ a := ⟨h, R1 hhC⟩
  let iR : centerSubalgebraSupAdjoin X.C₁ a := ⟨h⁻¹, R1 hiC⟩
  have hmul : f * hR = gR := Subtype.ext (by
    show (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have hinv : hR * iR = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  let f2 : X.C₂.R := ⟨f, h12 hf⟩
  let g2 : X.C₂.R := ⟨g, h12 hgC⟩
  let h2 : X.C₂.R := ⟨h, h12 hhC⟩
  have hmul2 : f2 * h2 = g2 := Subtype.ext (by
    show (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have hPg : P₁ gR = Λ g2 := hA gR hg (h12 hgC)
  have hPh : P₁ hR = Λ h2 := hA hR hh (h12 hhC)
  have hPh0 : P₁ hR ≠ 0 := fun e0 => by
    have := congrArg P₁ hinv
    rw [map_mul, map_one, e0, zero_mul] at this
    exact zero_ne_one this
  have e1 : P₁ f * P₁ hR = P₁ gR := by rw [← map_mul, hmul]
  have e2 : Λ f2 * Λ h2 = Λ g2 := by rw [← map_mul, hmul2]
  rw [hPg, hPh] at e1
  rw [hPh] at hPh0
  exact mul_right_cancel₀ hPh0 (e1.trans e2.symm)

end
end Desingularization.LogResolution.AdditiveWords.SecondChartExtension

end FirstChartAgreement

section SecondChartNearExtension

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SecondChartExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.CenterSubalgebra

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_secondChart_algHom_near_extending (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₀ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₀)
    (hπ₀ϑ2 : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₂ : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) ∈ X.C₂.R → (f : Ω) = f₂ → π₀ f₂ = ϑ f)
    (A₂ : Subalgebra k Ω) (hA₂K : A₂ ≤ K.toSubalgebra) (hA₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (T : Subalgebra k Ω) (Γ : T →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hA₂T : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ T)
    (hΓA₂ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) ∈ A₂ → ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1) :
    ∃ Λ : X.C₂.R →ₐ[k] Ω, (∀ f : X.C₂.R, ‖Λ f - π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f)‖ < 1) ∧
      ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T) (hR : (f : Ω) ∈ X.C₂.R), Λ ⟨f, hR⟩ = Γ ⟨_, hf⟩ := by
  have hKL : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hAL : A₂ ≤ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubalgebra := fun f hf => hKL (hA₂K hf)
  let q : A₂ →ₐ[k] Ω := Z.Qb.comp (Subalgebra.inclusion hAL)
  have hq : ∀ f : A₂, q f ∈ T := fun f => hA₂T ⟨f, hAL f.2⟩ f.2
  let φ : A₂ →ₐ[k] Ω := Γ.comp (q.codRestrict T hq)
  have hφ : ∀ f : A₂, φ f = Γ ⟨Z.Qb ⟨f, hAL f.2⟩, hA₂T ⟨f, hAL f.2⟩ f.2⟩ := fun f => rfl
  have hRc : centerSubalgebra (normValuation Ω) A₂ ≤ X.C₂.R := fun f hf => by
    show f ∈ (X.C₂.R : Set Ω)
    rw [hA₂]
    exact hf
  have hcR : X.C₂.R ≤ centerSubalgebra (normValuation Ω) A₂ := fun f hf => by
    have h' : f ∈ (X.C₂.R : Set Ω) := hf
    rw [hA₂] at h'
    exact h'
  have hAR : ∀ f ∈ A₂, f ∈ X.C₂.R := fun f hf => hRc ⟨f, hf, 1, one_mem _, by simp, by simp⟩
  let π₁ : centerSubalgebra (normValuation Ω) A₂ →ₐ[k] Ω :=
    π₀.comp (Subalgebra.inclusion (hRc.trans (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a)))
  have hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1 := fun f => (hπ₀.1 _).1
  have hφπ : ∀ f : A₂, ‖φ f - π₁ (Subalgebra.inclusion (CenterSubalgebra.le_centerSubalgebra A₂) f)‖ < 1 := by
    intro f
    rw [hφ f]
    have e : π₁ (Subalgebra.inclusion (CenterSubalgebra.le_centerSubalgebra A₂) f) = ϑ ⟨f, hAL f.2⟩ :=
      hπ₀ϑ2 ⟨f, hAL f.2⟩ _ (hAR f f.2) rfl
    rw [e]
    exact hΓA₂ ⟨f, hAL f.2⟩ _ f.2
  obtain ⟨φ', hφ'1, hφ'2⟩ := PulledPointFunction.exists_extend_centerSubalgebra_near π₁ hπ₁ φ hφπ
  refine ⟨φ'.comp (Subalgebra.inclusion hcR), fun f => ?_, fun f hf hR => ?_⟩
  · exact hφ'2 _
  · obtain ⟨g, h, h1, e⟩ := PulledPointFunction.exists_eq_div_of_mem_centerSubalgebra (hcR hR)
    have hn : ‖φ h‖ = 1 := PulledPointFunction.norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφπ h1
    have h0 : φ h ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hn
    have hh0 : (h : Ω) ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one h1
    have e1 : (φ'.comp (Subalgebra.inclusion hcR)) ⟨f, hR⟩ * φ h = φ g := by
      rw [← hφ'1 h, ← hφ'1 g, AlgHom.comp_apply, ← map_mul]
      congr 1
      apply Subtype.ext
      show (f : Ω) * (h : Ω) = (g : Ω)
      rw [e, div_mul_cancel₀ _ hh0]
    have e2 : Γ ⟨_, hf⟩ * φ h = φ g := by
      rw [hφ h, hφ g, ← map_mul]
      congr 1
      apply Subtype.ext
      show Z.Qb f * Z.Qb ⟨h, hAL h.2⟩ = Z.Qb ⟨g, hAL g.2⟩
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show (f : Ω) * (h : Ω) = (g : Ω)
      rw [e, div_mul_cancel₀ _ hh0]
    exact mul_right_cancel₀ h0 (e1.trans e2.symm)

end
end Desingularization.LogResolution.AdditiveWords.SecondChartExtension

end SecondChartNearExtension

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SecondChartExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_on_secondChart_of_eq_on_firstChart (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (hπ₀ϑ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) = ϑ f)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₂ : centerSubalgebraSupAdjoin X.C₂ a) (hf : (f : Ω) ∈ X.C₂.R) (e : (f : Ω) = f₂) :
    π₀ f₂ = ϑ f := by
  obtain ⟨b, hb, hbm, hfb⟩ := (X.h₂ true).le.1.2 _ hf
  have hbK : b ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hb
  let bL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨b, LocalHenselizationCharts.le_adjoinTuple_gaussVars Z hbK⟩
  let fbL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := f * bL
  have h1 := hπ₀ϑ bL ⟨b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hb⟩ hb rfl
  have h2 := hπ₀ϑ fbL ⟨(f : Ω) * b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hfb⟩ hfb rfl
  have h3 : π₀ f₂ * π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hb⟩) =
      π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨(f : Ω) * b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hfb⟩) := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show (f₂ : Ω) * b = (f : Ω) * b
    rw [e]
  rw [h1, h2, map_mul] at h3
  have hb0 : ϑ bL ≠ 0 := by
    intro h0
    have : bL = 0 := ϑ.toRingHom.injective (by rw [map_zero]; exact h0)
    exact LocalHenselizationCharts.ne_zero_of_isMonomial X.C₂ hbm (congrArg Subtype.val this)
  exact mul_right_cancel₀ hb0 h3

theorem isRestrictionSecondChart_of_near_on_affineModel (hG : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₀ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₀)
    (hπ₀ϑ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) = ϑ f)
    (hπ₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → π₀ f = a i)
    (A₂ : Subalgebra k Ω) (hA₂K : A₂ ≤ K.toSubalgebra) (hA₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (T : Subalgebra k Ω) (Γ : T →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hA₂T : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ T)
    (hΓA₂ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) ∈ A₂ → ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1)
    (hx : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) = X.C₂.x i ∧
      ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP₁le : ∀ f, ‖P₁ f‖ ≤ 1)
    (hA₁T : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ T)
    (hP₁ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T) (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) ∈ Z.A₁ →
      (f : Ω) = f₀ → P₁ f₀ = Γ ⟨_, hf⟩)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P₁ f - a i‖ < 1) : SecondChartExtension.IsRestrictionSecondChart X P₁ := by
  have h2 := eq_on_secondChart_of_eq_on_firstChart Z ϑ π₀ hπ₀ϑ
  obtain ⟨Λ, hΛc, hΛΓ⟩ := exists_secondChart_algHom_near_extending Z ϑ π₀ hπ₀ h2 A₂ hA₂K hA₂ T Γ hΓ1 hA₂T hΓA₂
  have hΛle : ∀ f, ‖Λ f‖ ≤ 1 := fun f => by
    have e : Λ f = (Λ f - π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f)) +
        π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hΛc f).le (hπ₀.1 _).1)
  have hΛx : ∀ i, ‖Λ ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖ := by
    intro i
    obtain ⟨f, hf, hfx, hrel⟩ := hx i
    have hR : (f : Ω) ∈ X.C₂.R := hfx ▸ (X.C₂.x_mem i).1
    have e1 : (⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ : X.C₂.R) = ⟨f, hR⟩ := Subtype.ext hfx.symm
    rw [e1, hΛΓ f hf hR]
    have hn : ‖Γ ⟨_, hf⟩‖ = ‖ϑ f‖ := by
      have e : Γ ⟨_, hf⟩ = (Γ ⟨_, hf⟩ - ϑ f) + ϑ f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrel.ne).trans (max_eq_right hrel.le)
    rw [hn, ← h2 f ⟨_, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a hR⟩ hR rfl]
    exact hπ₀.2 i _ hfx
  have haR : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => P₁ ⟨a i, haR i⟩
  have hv : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1 := fun i f hf => by
    rw [hπ₀a i f hf]; exact hPa i _ rfl
  have hPa' : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₁ f = v i := fun i f hf => by
    show P₁ f = P₁ ⟨a i, haR i⟩
    congr 1; exact Subtype.ext hf
  have hP₁' : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩ := by
    refine eq_on_firstChart_of_eq_on_affineModel Z P₁ hP₁le Λ hΛle ?_
    intro f₀ hA hR
    have hK : (f₀ : Ω) ∈ K := (Z.hA₁.1.2.2 _).2 ⟨f₀, hA, 1, one_mem _, by simp⟩
    let fL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f₀, LocalHenselizationCharts.le_adjoinTuple_gaussVars Z hK⟩
    rw [hP₁ fL (hA₁T fL hA) f₀ hA rfl]
    exact (hΛΓ fL (hA₁T fL hA) hR).symm
  exact Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.isRestrictionSecondChart_of_near X hG π₀ hπ₀ Λ hΛc hΛx v hv P₁ hP₁' hPa'

end
end Desingularization.LogResolution.AdditiveWords.SecondChartExtension
