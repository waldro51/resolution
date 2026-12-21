module

public import Desingularization.LogResolution.StableChartRefinement.LetterExtensionUpTower

@[expose] public section

section ResidueOnePresentedFunctions

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

section
variable {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] {I : Ideal A}

theorem isPresentedFunctionWithResidue_one_pow {y : (A →+* F) → F} (hy : IsPresentedFunctionWithResidue gA I y 1) : ∀ n : ℕ, IsPresentedFunctionWithResidue gA I (fun π => y π ^ n) 1 := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  intro n
  induction n with
  | zero => exact hR.2.2.2.1 _ _ _ (hR.1 1) fun π _ => by simp
  | succ n ih =>
    have h := (hR.2.1 _ _ _ _ ih hy).2.1
    rw [mul_one] at h
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [pow_succ]

theorem isPresentedFunctionWithResidue_one_zpow {y : (A →+* F) → F} (hy : IsPresentedFunctionWithResidue gA I y 1) : ∀ n : ℤ, IsPresentedFunctionWithResidue gA I (fun π => y π ^ n) 1 := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  intro n
  cases n with
  | ofNat n => exact hR.2.2.2.1 _ _ _ (isPresentedFunctionWithResidue_one_pow hy n) fun π _ => by simp
  | negSucc n =>
    have h := hR.2.2.2.2.2 _ _ 1 (isPresentedFunctionWithResidue_one_pow hy (n+1)) (by simp)
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [zpow_negSucc]

theorem isPresentedFunctionWithResidue_one_prod {ι : Type*} (s : Finset ι) (f : ι → (A →+* F) → F) (hf : ∀ i ∈ s, IsPresentedFunctionWithResidue gA I (f i) 1) :
    IsPresentedFunctionWithResidue gA I (fun π => ∏ i ∈ s, f i π) 1 := by
  classical
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  induction s using Finset.induction_on with
  | empty => exact hR.2.2.2.1 _ _ _ (hR.1 1) fun π _ => by simp
  | insert a s ha ih =>
    have h := (hR.2.1 _ _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).2.1
    rw [mul_one] at h
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [Finset.prod_insert ha]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem apply_eq_of_eq_at_gaussPoints (hL : HasIsometricGaussPoints k v F) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0)
    {f g : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {a b : MvPolynomial (Fin e) (𝒜.R j)}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f a) (hg : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) g b)
    (h0 : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ s : Fin e → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s →
      f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) = g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l))
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : f π = g π := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  exact eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j ν hν ⟨_, hf⟩ ⟨_, hg⟩ (h0 P hP s₀ hs₀) π hπ

end
end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

end ResidueOnePresentedFunctions

section ResidueOneScaling

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

def IsGradedTrivial (ℓ : ParametrizedPointMap k v F e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖

theorem norm_act_sub_lt_one {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F}
    (hs : ∀ l, ‖s l‖ ≤ 1) {f : K} (hf : v f ≤ 1) : ‖ℓ.act P s f - P f‖ < 1 := by
  by_cases h0 : f = 0
  · subst h0; simp
  refine (hgr P s hP hs f h0).trans_le ?_
  have : ‖P f‖₊ ≤ 1 := (hP f).trans_le hf
  exact_mod_cast this

theorem isPresentedFunctionWithResidue_isLetterExtension_apply (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T)
    (b : 𝒜.R i) : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => T π b) (C ⟨b, 𝒜.le_R i j hij b.2⟩) := by
  obtain ⟨⟨τ, h1, -, h3, -⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := h3 b
  have hb := h1 b (C c) hc.symm
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  refine hR.2.2.1 _ _ _ hb (Ideal.subset_span ⟨c - ⟨b, 𝒜.le_R i j hij b.2⟩, ?_, by rw [map_sub]⟩)
  obtain ⟨P, hP, -, -⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have hs0 : ∀ l, ‖(0 : Fin e → F) l‖ ≤ 1 := fun l => by simp
  have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) (fun l => P (ν : K) * (0 : Fin e → F) l)
    (fun l => by simp)
  have hn := (hR.2.2.2.2.1 _ _ hb _ hadm).1
  rw [hact P 0 hP hs0] at hn
  have e1 : Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) (fun l => P (ν : K) * (0 : Fin e → F) l) (C c) = P (c : K) := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [e1] at hn
  have e2 := norm_act_sub_lt_one hgr hP hs0 ((v.mem_integer_iff _).1 (𝒜.R_le i b.2))
  have e3 : ‖P (c : K) - P (b : K)‖ < 1 := by
    have : P (c : K) - P (b : K) = -(restrictPoint (ℓ.act P 0) (𝒜.R i) b - P (c : K)) + (ℓ.act P 0 (b : K) - P (b : K)) := by
      simp [restrictPoint]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact hn) e2)
  have e4 : ‖P ((c : K) - b)‖₊ < 1 := by rw [map_sub]; exact_mod_cast e3
  rw [hP] at e4
  simpa using e4

end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem isLetterExtension_apply_const (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} (hν : (ν : K) ≠ 0) {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)}
    (hT : IsLetterExtension 𝒜 ℓ i j ν T) (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π)
    (c : k) (b : 𝒜.R i) (hb : (b : K) = algebraMap k K c) :
    T π b = π (C ⟨b, 𝒜.le_R i j hij b.2⟩) := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  refine apply_eq_of_eq_at_gaussPoints 𝒜 hL j ν hν (isPresentedFunctionWithResidue_isLetterExtension_apply 𝒜 hL hgr hij hT b) (hR.1 _) (fun P hP s hs => ?_) π hπ
  rw [hT.2.2 P s hP hs.1]
  simp [restrictPoint, Desingularization.HenselianFunctions.evalPoint, hb]

def IsResidueOneScaling (ℓ : ParametrizedPointMap k v F e) (j : 𝒜.ι) (ν : 𝒜.R j) (g : K) (y : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F) : Prop :=
  IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) y 1 ∧ ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ s : Fin e → F, (∀ l, ‖s l‖ ≤ 1) →
    ℓ.act P s g = P g * y (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l)

theorem exists_isResidueOneScaling_of_valuation_eq_one (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)}
    (hT : IsLetterExtension 𝒜 ℓ i j ν T) (u : 𝒜.R i) (hu : v (u : K) = 1) :
    ∃ y, IsResidueOneScaling 𝒜 ℓ j ν u y ∧ ∀ π, T π u = π (C ⟨u, 𝒜.le_R i j hij u.2⟩) * y π := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hu0 : (u : K) ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hi : (u : K)⁻¹ ∈ 𝒜.R j := 𝒜.le_R i j hij (𝒜.inv_mem i _ u.2 hu)
  have h1 : (C ⟨u, 𝒜.le_R i j hij u.2⟩ : MvPolynomial (Fin e) (𝒜.R j)) * C ⟨_, hi⟩ = 1 := by
    rw [← map_mul, ← map_one C]; congr 1; exact Subtype.ext (by simp [hu0])
  have hy := (hR.2.1 _ _ _ _ (isPresentedFunctionWithResidue_isLetterExtension_apply 𝒜 hL hgr hij hT u) (hR.1 (C ⟨_, hi⟩))).2.1
  rw [h1] at hy
  have hid : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F,
      T π u = π (C ⟨u, 𝒜.le_R i j hij u.2⟩) * (T π u * π (C ⟨_, hi⟩)) := by
    intro π
    rw [mul_comm (T π u), ← mul_assoc, ← map_mul, h1, map_one, one_mul]
  refine ⟨fun π => T π u * π (C ⟨_, hi⟩), ⟨hy, fun P hP s hs => ?_⟩, hid⟩
  have := hid (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l)
  beta_reduce
  rw [hT.2.2 P s hP hs] at this ⊢
  simpa [restrictPoint, Desingularization.HenselianFunctions.evalPoint] using this

end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

end ResidueOneScaling

section LetterExtensionOfMonomial

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem isResidueOneScaling_of_act_eq (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) (j : 𝒜.ι) (ν : 𝒜.R j) (g : K)
    (hg : g ≠ 0) (c : K) (hc : c ∈ 𝒜.R j) (f' : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (hf' : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f' 0)
    (hfe : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
      ℓ.act P σ g = P g * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * σ l))) :
    IsResidueOneScaling 𝒜 ℓ j ν g (fun π => π (C ⟨c, hc⟩) + f' π) := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hy0 := (hR.2.1 _ _ _ _ (hR.1 (C ⟨c, hc⟩)) hf').1
  have hpt : ∀ (P : K →ₐ[k] F) (σ : Fin e → F),
      (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * σ l) (C ⟨c, hc⟩) = P c := by
    intro P σ; simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  refine ⟨hR.2.2.1 _ _ _ hy0 (Ideal.subset_span ⟨⟨c, hc⟩ - 1, ?_, by rw [map_sub, map_one, add_zero]⟩),
    fun P hP s hs => by beta_reduce; rw [hfe P hP s hs, hpt]⟩
  obtain ⟨P, hP, -, -⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have hs0 : ∀ l, ‖(0 : Fin e → F) l‖ ≤ 1 := fun l => by simp
  have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) (fun l => P (ν : K) * (0 : Fin e → F) l)
    (fun l => by simp)
  have hn := (hR.2.2.2.2.1 _ _ hf' _ hadm).1
  rw [map_zero, sub_zero] at hn
  have hgr1 := hgr P 0 hP hs0 g hg
  rw [hfe P hP 0 hs0] at hgr1
  have hPg : 0 < ‖P g‖ := by
    have : ‖P g‖₊ ≠ 0 := by rw [hP g]; exact (v.ne_zero_iff).2 hg
    exact norm_pos_iff.2 (fun h => this (by rw [h, nnnorm_zero]))
  have h2 : ‖P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) - 1‖ < 1 := by
    have : P g * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l)) - P g =
        P g * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) - 1) := by ring
    rw [this, norm_mul] at hgr1
    by_contra h
    push Not at h
    nlinarith
  have h3 : ‖P c - 1‖ < 1 := by
    have : P c - 1 = (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) - 1) +
        -f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 (by rw [norm_neg]; exact hn))
  have h4 : ‖P (c - 1)‖₊ < 1 := by rw [map_sub, map_one]; exact_mod_cast h3
  rw [hP] at h4
  simpa using h4

end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem exists_isLetterExtension_apply_eq_mul_of_monomial (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} (hν : (ν : K) ≠ 0) {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)}
    (hT : IsLetterExtension 𝒜 ℓ i j ν T) (b : 𝒜.R i) {r : ℕ} (u : K) (x : Fin r → K) (a : Fin r → ℤ)
    (hb : (b : K) = u * ∏ l, x l ^ a l) (yu : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (hyu : IsResidueOneScaling 𝒜 ℓ j ν u yu) (y : Fin r → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (hy : ∀ l, IsResidueOneScaling 𝒜 ℓ j ν (x l) (y l)) :
    ∃ Y, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) Y 1 ∧ ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π →
      T π b = π (C ⟨b, 𝒜.le_R i j hij b.2⟩) * Y π := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hY : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => yu π * ∏ l, y l π ^ a l) 1 := by
    have h := (hR.2.1 _ _ _ _ hyu.1 (isPresentedFunctionWithResidue_one_prod Finset.univ (fun l π => y l π ^ a l)
      fun l _ => isPresentedFunctionWithResidue_one_zpow (hy l).1 (a l))).2.1
    rwa [mul_one] at h
  have hbY := (hR.2.1 _ _ _ _ (hR.1 (C ⟨b, 𝒜.le_R i j hij b.2⟩)) hY).2.1
  rw [mul_one] at hbY
  refine ⟨_, hY, fun π hπ => apply_eq_of_eq_at_gaussPoints 𝒜 hL j ν hν (isPresentedFunctionWithResidue_isLetterExtension_apply 𝒜 hL hgr hij hT b) hbY (fun P hP s hs => ?_) π hπ⟩
  rw [hT.2.2 P s hP hs.1]
  have h1 : restrictPoint (ℓ.act P s) (𝒜.R i) b = ℓ.act P s (b : K) := rfl
  have h2 : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) (C ⟨b, 𝒜.le_R i j hij b.2⟩) = P b := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  have hx := fun l => (hy l).2 P hP s hs.1
  rw [h1, h2, hb, map_mul, map_mul, map_prod, map_prod, hyu.2 P hP s hs.1]
  simp only [map_zpow₀, hx, mul_zpow, Finset.prod_mul_distrib]
  ring

end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

end LetterExtensionOfMonomial
