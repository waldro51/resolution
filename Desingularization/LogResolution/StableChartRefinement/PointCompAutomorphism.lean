module

public import Desingularization.LogResolution.StableChartRefinement.UniquePointOfImage
public import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup

@[expose] public section

section InjectiveAlgHomExtension

open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_algHom_extend_of_injective {B : Subalgebra k Ω} {F : IntermediateField k Ω} (hBSubF : ∀ z ∈ B, z ∈ F)
    (hfrac : ∀ x ∈ F, ∃ y ∈ B, ∃ z ∈ B, z ≠ 0 ∧ x = y / z) (ρ : B →ₐ[k] Ω) (hρ : ∀ z : B, ρ z = 0 → z = 0) :
    ∃ σ : F →ₐ[k] Ω, ∀ z : B, σ ⟨z, hBSubF z z.2⟩ = ρ z := by
  classical
  have hρ' : ∀ z : B, (z : Ω) ≠ 0 → ρ z ≠ 0 := fun z hz h => hz (by rw [hρ z h]; rfl)
  have wd : ∀ (y z y' z' : B), (z : Ω) ≠ 0 → (z' : Ω) ≠ 0 → (y : Ω) / z = y' / z' → ρ y / ρ z = ρ y' / ρ z' := by
    intro y z y' z' hz hz' h
    have e : y * z' = y' * z := Subtype.ext (by
      push_cast; rw [div_eq_div_iff hz hz'] at h; exact h)
    have e' := congrArg ρ e
    rw [map_mul, map_mul] at e'
    rw [div_eq_div_iff (hρ' z hz) (hρ' z' hz')]; exact e'
  choose y hy z hz hz0 hyz using hfrac
  let f : F → Ω := fun x => ρ ⟨y x x.2, hy x x.2⟩ / ρ ⟨z x x.2, hz x x.2⟩
  have hf : ∀ (x : F) (y' z' : B), (z' : Ω) ≠ 0 → (x : Ω) = y' / z' → f x = ρ y' / ρ z' := by
    intro x y' z' hz' hx
    exact wd _ _ _ _ (hz0 x x.2) hz' ((hyz x x.2).symm.trans hx)
  have hB : ∀ w : B, f ⟨w, hBSubF w w.2⟩ = ρ w := by
    intro w
    rw [hf _ w 1 (by simp) (by simp)]; simp
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, hB⟩
  · have := hB 1; rw [map_one] at this; exact this
  · intro x x'
    have h0 := hz0 x x.2
    have h0' := hz0 x' x'.2
    have e1 : ((x * x' : F) : Ω) = ((⟨y x x.2, hy x x.2⟩ * ⟨y x' x'.2, hy x' x'.2⟩ : B) : Ω) /
        ((⟨z x x.2, hz x x.2⟩ * ⟨z x' x'.2, hz x' x'.2⟩ : B) : Ω) := by
      push_cast
      conv_lhs => rw [hyz x x.2, hyz x' x'.2]
      field_simp
    rw [hf x ⟨y x x.2, hy x x.2⟩ ⟨z x x.2, hz x x.2⟩ h0 (hyz x x.2),
      hf x' ⟨y x' x'.2, hy x' x'.2⟩ ⟨z x' x'.2, hz x' x'.2⟩ h0' (hyz x' x'.2),
      hf (x * x') _ _ (by push_cast; exact mul_ne_zero h0 h0') e1]
    have r0 := hρ' ⟨z x x.2, hz x x.2⟩ h0
    have r0' := hρ' ⟨z x' x'.2, hz x' x'.2⟩ h0'
    rw [map_mul, map_mul]; field_simp
  · have := hB 0; rw [map_zero] at this; exact this
  · intro x x'
    have h0 := hz0 x x.2
    have h0' := hz0 x' x'.2
    have e1 : ((x + x' : F) : Ω) = ((⟨y x x.2, hy x x.2⟩ * ⟨z x' x'.2, hz x' x'.2⟩ +
        ⟨z x x.2, hz x x.2⟩ * ⟨y x' x'.2, hy x' x'.2⟩ : B) : Ω) /
        ((⟨z x x.2, hz x x.2⟩ * ⟨z x' x'.2, hz x' x'.2⟩ : B) : Ω) := by
      push_cast
      conv_lhs => rw [hyz x x.2, hyz x' x'.2]
      field_simp
    rw [hf x ⟨y x x.2, hy x x.2⟩ ⟨z x x.2, hz x x.2⟩ h0 (hyz x x.2),
      hf x' ⟨y x' x'.2, hy x' x'.2⟩ ⟨z x' x'.2, hz x' x'.2⟩ h0' (hyz x' x'.2),
      hf (x + x') _ _ (by push_cast; exact mul_ne_zero h0 h0') e1]
    have r0 := hρ' ⟨z x x.2, hz x x.2⟩ h0
    have r0' := hρ' ⟨z x' x'.2, hz x' x'.2⟩ h0'
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  · intro c
    have := hB (algebraMap k B c)
    rw [AlgHom.commutes] at this
    rw [← this]; rfl

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end InjectiveAlgHomExtension

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def AutomorphismPreservesGaussNorm (Y : PushedValuation X) : Prop := ∀ (t : Fin n) (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
  ∀ π, IsPointOfImage Y S π → ∀ (q : MvPolynomial (Fin N) K), (∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) → ∀ f' : S,
    (f' : Ω) = (FF t).g (eval₂ (K.val : K →+* Ω) a q) → ‖π f'‖ = ‖eval₂ (imageOnBase Y : K →+* Ω) a q‖

abbrev firstChartRingAdjoin (X : ChartTower p K a FF ℓA) : Subalgebra k Ω := X.C₁.R ⊔ Algebra.adjoin k (range a)

theorem mem_centerSubalgebraAdjoin_secondChart (X : ChartTower p K a FF ℓA) (i : Fin N) : a i ∈ centerSubalgebraSupAdjoin X.C₂ a :=
  ⟨a i, (le_sup_right : Algebra.adjoin k (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩), 1, Subalgebra.one_mem _,
    by simp, by simp⟩

theorem toAlgEquiv_mem_of_mem_firstChartRingAdjoin (X : ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    ∀ z ∈ firstChartRingAdjoin X, (FF t).g z ∈ S := by
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have h1 : X.C₁.R ≤ S.comap ((FF t).g : Ω →ₐ[k] Ω) := fun z hz => by
    show (FF t).g z ∈ S
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t z hz).1
  have h2 : Algebra.adjoin k (range a) ≤ S.comap ((FF t).g : Ω →ₐ[k] Ω) := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    show (FF t).g (a i) ∈ S
    rw [(FF t).apply_param_eq i]; exact hRS _ (mem_centerSubalgebraAdjoin_secondChart X i)
  exact fun z hz => sup_le h1 h2 hz

noncomputable def pointCompAutomorphism (X : ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) : firstChartRingAdjoin X →ₐ[k] Ω :=
  π.comp ((((FF t).g : Ω →ₐ[k] Ω).comp (firstChartRingAdjoin X).val).codRestrict S fun z => toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z z.2)

theorem pointCompAutomorphism_apply (X : ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (z : firstChartRingAdjoin X) :
    pointCompAutomorphism X t S hS π z = π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z z.2⟩ := rfl

theorem exists_eq_div_of_mem_firstChartRingAdjoin (X : ChartTower p K a FF ℓA) :
    ∀ x ∈ adjoinTuple K a, ∃ y ∈ firstChartRingAdjoin X, ∃ z ∈ firstChartRingAdjoin X, z ≠ 0 ∧ x = y / z := by
  classical
  let F' : IntermediateField k Ω :=
    { carrier := {x | ∃ y ∈ firstChartRingAdjoin X, ∃ z ∈ firstChartRingAdjoin X, z ≠ 0 ∧ x = y / z}
      mul_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * y', mul_mem hy hy', z * z', mul_mem hz hz', mul_ne_zero hz0 hz0', by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * z' + z * y', add_mem (mul_mem hy hz') (mul_mem hz hy'), z * z', mul_mem hz hz',
          mul_ne_zero hz0 hz0', by rw [div_add_div _ _ hz0 hz0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k Ω c, Subalgebra.algebraMap_mem _ c, 1, one_mem _, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨y, hy, z, hz, hz0, rfl⟩
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hy0]⟩
        · exact ⟨z, hz, y, hy, hy0, by rw [inv_div]⟩ }
  have hK : K ≤ F' := by
    intro x hx
    obtain ⟨_, B, hB, hR⟩ := X.C₁.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
    have hBR : ∀ y ∈ B, y ∈ firstChartRingAdjoin X := fun y hy => (le_sup_left : X.C₁.R ≤ firstChartRingAdjoin X) (by
      rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
    · exact ⟨g, hBR g hg, h, hBR h hh, h0, rfl⟩
  have ha : adjoin k (range a) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, (le_sup_right : Algebra.adjoin k (range a) ≤ firstChartRingAdjoin X) (Algebra.subset_adjoin ⟨i, rfl⟩), 1, one_mem _,
      one_ne_zero, by simp⟩
  intro x hx
  exact sup_le hK ha hx

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
