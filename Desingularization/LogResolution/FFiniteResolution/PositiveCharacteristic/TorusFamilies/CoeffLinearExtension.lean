module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan

@[expose] public section

section TriangularSystem

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [CommRing K] {σ ι : Type*}
variable (t : (σ →₀ ℕ) → Finset ι) (g : (σ →₀ ℕ) → ι → (σ →₀ ℕ)) (φ : (σ →₀ ℕ) → ι → K →+ K)
  (hg : ∀ d, ∀ i ∈ t d, (g d i).degree < d.degree)

noncomputable def triangularSolution (G : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => WellFounded.fix (measure Finsupp.degree).wf (C := fun _ => K)
    (fun d rec => coeff d G - ∑ i ∈ (t d).attach, φ d i (rec (g d i) (hg d i i.2))) d

theorem coeff_triangularSolution (G : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (triangularSolution t g φ hg G) = coeff d G - ∑ i ∈ t d, φ d i (coeff (g d i) (triangularSolution t g φ hg G)) := by
  show WellFounded.fix (measure (Finsupp.degree : (σ →₀ ℕ) → ℕ)).wf _ d = _
  rw [WellFounded.fix_eq]
  congr 1
  rw [← Finset.sum_attach (t d)]
  rfl

variable (T : MvPowerSeries σ K →+ MvPowerSeries σ K)
  (hT : ∀ F d, coeff d (T F) = coeff d F + ∑ i ∈ t d, φ d i (coeff (g d i) F))
include hg hT

theorem triangular_coeff_mem_iff (S : AddSubgroup K) (hS : ∀ d, ∀ i ∈ t d, ∀ x ∈ S, φ d i x ∈ S) (F : MvPowerSeries σ K) :
    (∀ d, coeff d (T F) ∈ S) ↔ (∀ d, coeff d F ∈ S) := by
  constructor
  · intro h d
    induction hn : d.degree using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      have e := hT F d
      have : coeff d F = coeff d (T F) - ∑ i ∈ t d, φ d i (coeff (g d i) F) := by rw [e]; ring
      rw [this]
      refine S.sub_mem (h d) (S.sum_mem fun i hi => hS d i hi _ (ih _ ?_ _ rfl))
      rw [← hn]; exact hg d i hi
  · intro h d
    rw [hT]
    exact S.add_mem (h d) (S.sum_mem fun i hi => hS d i hi _ (h _))

theorem triangular_injective : Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  ext d
  induction hn : d.degree using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have e := hT F d
    rw [hF] at e
    have hs : ∑ i ∈ t d, φ d i (coeff (g d i) F) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ih _ (by rw [← hn]; exact hg d i hi) _ rfl]
      simp
    rw [hs] at e
    simpa using e.symm

theorem triangular_surjective : Function.Surjective T := by
  intro G
  refine ⟨triangularSolution t g φ hg G, ?_⟩
  ext d
  rw [hT, coeff_triangularSolution t g φ hg G d]
  ring

theorem triangular_bijective : Function.Bijective T := ⟨triangular_injective t g φ hg T hT, triangular_surjective t g φ hg T hT⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end TriangularSystem

open MvPowerSeries MvPowerSeries.WithPiTopology Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K] {σ : Type} [Finite σ]

noncomputable def evalCoeffsHom (τ : K →+* MvPowerSeries σ K) : MvPowerSeries σ K →+* MvPowerSeries σ K :=
  letI : UniformSpace K := ⊥
  eval₂Hom (φ := τ) (a := X) continuous_of_discreteTopology
    (HasSubst.X (S := K) (σ := σ)).hasEval

theorem coeff_evalCoeffsHom [DecidableEq σ] (τ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (evalCoeffsHom τ F) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.1 (τ (coeff p.2 F)) := by
  let : UniformSpace K := ⊥
  have hs := (hasSum_eval₂ (φ := τ) (a := X) continuous_of_discreteTopology
    (HasSubst.X (S := K) (σ := σ)).hasEval F).map (coeff d) (continuous_coeff K d)
  have h1 : evalCoeffsHom τ F = eval₂ τ X F := by
    simp only [evalCoeffsHom]; rw [coe_eval₂Hom]
  rw [h1]
  set f : (σ →₀ ℕ) → K := fun e => coeff d (τ (coeff e F) * e.prod fun s n => X s ^ n) with hf
  have hfe : ∀ e, f e = if e ≤ d then coeff (d - e) (τ (coeff e F)) else 0 := by
    intro e
    simp only [hf, ← monomial_one_eq, coeff_mul_monomial, mul_one]
  have hs2 : HasSum f (∑ e ∈ (Finset.HasAntidiagonal.antidiagonal d).image Prod.snd, f e) := by
    apply hasSum_sum_of_ne_finset_zero
    intro e he
    rw [hfe, if_neg]
    intro hle
    apply he
    rw [Finset.mem_image]
    exact ⟨(d - e, e), by simp [tsub_add_cancel_of_le hle], rfl⟩
  have := hs.unique hs2
  rw [this, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hfe, if_pos (by rw [← hp]; exact le_add_self)]
    congr 2
    rw [← hp, add_tsub_cancel_right]
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    ext1
    · have : p.1 + p.2 = q.1 + q.2 := by rw [hp, hq]
      rw [hpq] at this; exact add_right_cancel this
    · exact hpq

theorem evalCoeffsHom_eq_coeffLinearExtension (τ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ K) : evalCoeffsHom τ F = coeffLinearExtension (⇑τ) F := by
  classical
  ext d
  rw [coeff_evalCoeffsHom]
  unfold coeffLinearExtension
  convert rfl using 0
  rfl
end

section
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} [Finite σ]

theorem evalCoeffsHom_C (τ : K →+* MvPowerSeries σ K) (f : K) : evalCoeffsHom τ (C f) = τ f := by
  let : UniformSpace K := ⊥
  simp only [evalCoeffsHom]; rw [coe_eval₂Hom, eval₂_C]

theorem evalCoeffsHom_X (τ : K →+* MvPowerSeries σ K) (i : σ) : evalCoeffsHom τ (X i) = X i := by
  let : UniformSpace K := ⊥
  simp only [evalCoeffsHom]; rw [coe_eval₂Hom, eval₂_X]

theorem exists_algEquiv_eq_coeffLinearExtension_of_isConstantCoeffSection (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection (⇑τ)) :
    ∃ θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K, (∀ F, θ F = coeffLinearExtension (⇑τ) F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, Preserves (⇑τ) S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F := by
  classical
  let T0 := evalCoeffsHom (τ : K →+* MvPowerSeries σ K)
  let θa : MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K :=
    AlgHom.mk T0 (Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot T0)
  let t : (σ →₀ ℕ) → Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) := fun d =>
    (Finset.HasAntidiagonal.antidiagonal d).erase (0, d)
  let φ : (σ →₀ ℕ) → ((σ →₀ ℕ) × (σ →₀ ℕ)) → K →+ K := fun _ p =>
    (coeff p.1 : MvPowerSeries σ K →ₗ[K] K).toAddMonoidHom.comp (τ : K →+* MvPowerSeries σ K).toAddMonoidHom
  have hg : ∀ d, ∀ p ∈ t d, (p.2).degree < d.degree := by
    intro d p hp
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : p.1 ≠ 0 := by
      intro h
      apply hp.1
      ext1
      · exact h
      · rw [← hp.2, h, zero_add]
    rw [← hp.2, map_add]
    have : 0 < p.1.degree := Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    omega
  have hT : ∀ F d, coeff d (T0.toAddMonoidHom F) = coeff d F + ∑ p ∈ t d, φ d p (coeff p.2 F) := by
    intro F d
    show coeff d (T0 F) = _
    have hmem : ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d := by simp
    rw [coeff_evalCoeffsHom, ← Finset.add_sum_erase _ _ hmem]
    congr 1
    rw [coeff_zero_eq_constantCoeff_apply]; exact hτ _
  have hbij := triangular_bijective t (fun _ p => p.2) φ hg T0.toAddMonoidHom hT
  refine ⟨AlgEquiv.ofBijective θa hbij, fun F => evalCoeffsHom_eq_coeffLinearExtension _ F, fun i => evalCoeffsHom_X _ i,
    fun f => evalCoeffsHom_C _ f, ?_, ?_⟩
  · intro F
    show constantCoeff (T0 F) = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalCoeffsHom, Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.sum_singleton]
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    exact hτ _
  · intro S hS F
    exact triangular_coeff_mem_iff t (fun _ p => p.2) φ hg T0.toAddMonoidHom hT S (fun d p _ x hx => hS x hx p.1) F
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution
