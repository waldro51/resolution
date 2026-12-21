import Desingularization.LogResolution.RootApproximation.GoodCharts

section MinpolyRootInvariants

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.GoodCharts
namespace GaloisDisplacement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (E : IntermediateField k Ω) (M : IntermediateField E Ω)

noncomputable def invariantsIntermediateField (H : Subgroup (M ≃ₐ[E] M)) : IntermediateField k Ω :=
  ((fixedField H).map M.val).restrictScalars k

variable {E M}

theorem mem_invariantsIntermediateField_iff {H : Subgroup (M ≃ₐ[E] M)} {z : Ω} :
    z ∈ invariantsIntermediateField E M H ↔ ∃ x : M, (∀ σ ∈ H, σ x = x) ∧ (x : Ω) = z := by
  simp only [invariantsIntermediateField, mem_restrictScalars, mem_map, mem_fixedField_iff]
  rfl

theorem le_invariantsIntermediateField (H : Subgroup (M ≃ₐ[E] M)) : E ≤ invariantsIntermediateField E M H := by
  intro c hc
  rw [mem_invariantsIntermediateField_iff]
  exact ⟨algebraMap E M ⟨c, hc⟩, fun σ _ => σ.commutes _, rfl⟩

theorem mem_of_mem_invariantsIntermediateField {H : Subgroup (M ≃ₐ[E] M)} {z : Ω} (hz : z ∈ invariantsIntermediateField E M H) : z ∈ M := by
  obtain ⟨x, -, rfl⟩ := mem_invariantsIntermediateField_iff.1 hz
  exact x.2

theorem exists_mem_apply_eq_of_root_minpoly_invariants [FiniteDimensional E M] (H : Subgroup (M ≃ₐ[E] M)) (t : M) (z : Ω)
    (hz : aeval z (minpoly (invariantsIntermediateField E M H) (t : Ω)) = 0) : ∃ σ ∈ H, ((σ t : M) : Ω) = z := by
  classical
  let Q : M[X] := ∏ σ : H, (X - C ((σ : M ≃ₐ[E] M) t))
  have hQ : ∀ τ ∈ H, ∀ i, τ (Q.coeff i) = Q.coeff i := by
    intro τ hτ i
    have hm : Q.map (τ : M →+* M) = Q := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Equiv.prod_comp (Equiv.mulLeft (⟨τ, hτ⟩ : H)) (fun σ : H => X - C ((σ : M ≃ₐ[E] M) t))
    have := congrArg (fun P => P.coeff i) hm
    simpa [coeff_map] using this
  let Q' : Polynomial Ω := Q.map (algebraMap M Ω)
  have hlift : Q' ∈ lifts (algebraMap (invariantsIntermediateField E M H) Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hn : Q'.coeff n ∈ invariantsIntermediateField E M H := by
      rw [mem_invariantsIntermediateField_iff]
      exact ⟨Q.coeff n, fun σ hσ => hQ σ hσ n, by simp [Q', coeff_map]⟩
    exact ⟨⟨Q'.coeff n, hn⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts _).1 hlift
  have hev : ∀ y : Ω, aeval y R = Q'.eval y := by
    intro y; rw [← hR, eval_map, aeval_def]
  have ht : aeval (t : Ω) R = 0 := by
    rw [hev]
    show eval (algebraMap M Ω t) (Q.map (algebraMap M Ω)) = 0
    rw [eval_map, eval₂_at_apply]
    have : Q.eval t = 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
    rw [this, map_zero]
  have hdvd := minpoly.dvd (invariantsIntermediateField E M H) (t : Ω) ht
  have hzR : aeval z R = 0 := by
    obtain ⟨S, hS⟩ := hdvd
    rw [hS, map_mul, hz, zero_mul]
  rw [hev] at hzR
  simp only [Q', Q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub,
    eval_X, eval_C] at hzR
  obtain ⟨σ, -, hσ⟩ := Finset.prod_eq_zero_iff.1 hzR
  exact ⟨σ, σ.2, (sub_eq_zero.1 hσ).symm⟩

end GaloisDisplacement
end Desingularization.LogResolution.GoodCharts

namespace Desingularization.LogResolution.GoodCharts
namespace GaloisDisplacement
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable {E : IntermediateField k Ω} {M : IntermediateField E Ω}

theorem minpoly_coe (x : M) : minpoly E (x : Ω) = minpoly E x :=
  minpoly.algebraMap_eq (algebraMap M Ω).injective x

theorem isIntegral_coe [FiniteDimensional E M] (x : M) : IsIntegral E (x : Ω) :=
  (Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom E M Ω)

theorem isSeparable_coe [IsGalois E M] (x : M) : IsSeparable E (x : Ω) := by
  unfold IsSeparable; rw [minpoly_coe]; exact Algebra.IsSeparable.isSeparable E x

theorem exists_algEquiv_apply_eq_of_root_minpoly [IsGalois E M] (x : M) (y : Ω) (hy : aeval y (minpoly E (x : Ω)) = 0) :
    ∃ σ : M ≃ₐ[E] M, ((σ x : M) : Ω) = y := by
  have hyi : IsIntegral E y := by
    refine ⟨_, (minpoly.monic (isSeparable_coe x).isIntegral), ?_⟩
    rwa [← aeval_def]
  have hmy : minpoly E (x : Ω) = minpoly E y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (isSeparable_coe x).isIntegral) hy
      (minpoly.monic (isSeparable_coe x).isIntegral)
  have hyM : y ∈ M := by
    apply hyi.mem_intermediateField_of_minpoly_splits
    rw [← hmy, minpoly_coe]
    exact Normal.splits inferInstance x
  have h2 : minpoly E (⟨y, hyM⟩ : M) = minpoly E x := by
    rw [← minpoly_coe, ← minpoly_coe]; exact hmy.symm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := M)).1 h2
  exact ⟨σ, congrArg Subtype.val hσ⟩

theorem valuation_algEquiv_apply_coe_eq (w : Valuation Ω ℝ≥0) (hG : HasIsometricConjugates w E) [FiniteDimensional E M] (σ : M ≃ₐ[E] M) (x : M) :
    w ((σ x : M) : Ω) = w (x : Ω) := by
  apply hG _ _ (isIntegral_coe x)
  rw [minpoly_coe, ← minpoly.algEquiv_eq σ x]
  have : aeval (σ x) (minpoly E (σ x)) = 0 := minpoly.aeval _ _
  rw [show ((σ x : M) : Ω) = algebraMap M Ω (σ x) from rfl, aeval_algebraMap_apply, this, map_zero]

noncomputable def adjoinMinpolyRootSet (E : IntermediateField k Ω) (t : Ω) : IntermediateField E Ω :=
  adjoin E ((minpoly E t).rootSet Ω)

theorem isSplittingField_adjoinMinpolyRootSet [IsAlgClosed Ω] (E : IntermediateField k Ω) (t : Ω) :
    (minpoly E t).IsSplittingField E (adjoinMinpolyRootSet E t) :=
  adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem finiteDimensional_adjoinMinpolyRootSet [IsAlgClosed Ω] (E : IntermediateField k Ω) (t : Ω) :
    FiniteDimensional E (adjoinMinpolyRootSet E t) := by
  have := isSplittingField_adjoinMinpolyRootSet E t
  exact IsSplittingField.finiteDimensional _ (minpoly E t)

theorem isGalois_adjoinMinpolyRootSet_of_isSeparable [IsAlgClosed Ω] (E : IntermediateField k Ω) (t : Ω) (ht : IsSeparable E t) :
    IsGalois E (adjoinMinpolyRootSet E t) := by
  have := isSplittingField_adjoinMinpolyRootSet E t
  exact IsGalois.of_separable_splitting_field ht

theorem self_mem_adjoinMinpolyRootSet (E : IntermediateField k Ω) (t : Ω) (ht : IsSeparable E t) : t ∈ adjoinMinpolyRootSet E t := by
  apply subset_adjoin
  rw [mem_rootSet]
  exact ⟨minpoly.ne_zero ht.isIntegral, minpoly.aeval _ _⟩

end GaloisDisplacement
end Desingularization.LogResolution.GoodCharts

end MinpolyRootInvariants

section ValuationDisplacement

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.GoodCharts
namespace GaloisDisplacement
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem valDist_le_of_mem {E : IntermediateField k Ω} {T c : Ω} (hc : c ∈ E) : valDist w T E ≤ w (T - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : E)

theorem valDist_antitone {E E' : IntermediateField k Ω} (h : E ≤ E') (T : Ω) : valDist w T E' ≤ valDist w T E :=
  le_ciInf fun c => valDist_le_of_mem w (h c.2)

theorem exists_mem_lt_of_valDist_lt {E : IntermediateField k Ω} {T : Ω} {r : ℝ≥0} (h : valDist w T E < r) :
    ∃ c ∈ E, w (T - c) < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

theorem valuation_sub_lt_of_lt_of_lt {x y g : Ω} {c : ℝ≥0} (hx : w (x - g) < c) (hy : w (g - y) < c) : w (x - y) < c := by
  have : x - y = (x - g) + (g - y) := by ring
  rw [this]; exact w.map_add_lt hx hy

theorem isIntegral_of_le {F F' : IntermediateField k Ω} (h : F ≤ F') {x : Ω} (hx : IsIntegral F x) :
    IsIntegral F' x := by
  let _ : Algebra F F' := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F F' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_of_mem_sup_adjoin {F : IntermediateField k Ω} {x : Ω} (hx : IsIntegral F x) :
    ∀ y ∈ F ⊔ k⟮x⟯, IsIntegral F y := by
  intro y hy
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hy
  have := adjoin.finiteDimensional hx
  exact (Algebra.IsIntegral.isIntegral (⟨y, hy⟩ : F⟮x⟯)).map (IsScalarTower.toAlgHom F F⟮x⟯ Ω)

section
variable (p : ℕ) [Fact p.Prime] [CharP Ω p]

theorem valuation_pow_char_pow_sub (x y : Ω) (n : ℕ) : w (x ^ p ^ n - y ^ p ^ n) = w (x - y) ^ p ^ n := by
  rw [← sub_pow_char_pow, map_pow]

theorem pow_char_pow_lt_pow_char_pow_iff {a b : ℝ≥0} (n : ℕ) : a ^ p ^ n < b ^ p ^ n ↔ a < b :=
  pow_lt_pow_iff_left₀ (by positivity) (by positivity) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end

theorem exists_isSeparable_pow_char_pow (p : ℕ) [Fact p.Prime] {F : Type u} [Field F] [Algebra F Ω] [CharP F p] {τ : Ω}
    (hτ : IsIntegral F τ) : ∃ e : ℕ, IsSeparable F (τ ^ p ^ e) := by
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible p (minpoly.irreducible hτ)
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, hg.of_dvd (minpoly.dvd _ _ ?_)⟩
  rw [← expand_aeval, hgf, minpoly.aeval]

def subgroupDisplacementLt {E : IntermediateField k Ω} {M : IntermediateField E Ω} [FiniteDimensional E M]
    (hG : HasIsometricConjugates w E) (t : M) (R : ℝ≥0) (hR : 0 < R) : Subgroup (M ≃ₐ[E] M) where
  carrier := {σ | w ((σ t : M) - (t : Ω)) < R}
  one_mem' := by simpa using hR
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at *
    have e : ((σ (τ t) : M) : Ω) - t = ((σ (τ t - t) : M) : Ω) + (((σ t : M) : Ω) - t) := by
      simp [map_sub]
    rw [e]
    refine w.map_add_lt ?_ hσ
    rw [valuation_algEquiv_apply_coe_eq w hG]; simpa using hτ
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq, AlgEquiv.aut_inv] at *
    have e : ((σ.symm t : M) : Ω) - t = ((σ.symm t - t : M) : Ω) := by simp
    rw [e, ← valuation_algEquiv_apply_coe_eq w hG σ, map_sub, AlgEquiv.apply_symm_apply]
    push_cast
    rw [w.map_sub_swap]; exact hσ

theorem mem_subgroupDisplacementLt_iff {E : IntermediateField k Ω} {M : IntermediateField E Ω} [FiniteDimensional E M]
    {hG : HasIsometricConjugates w E} {t : M} {R : ℝ≥0} {hR : 0 < R} {σ : M ≃ₐ[E] M} :
    σ ∈ subgroupDisplacementLt w hG t R hR ↔ w ((σ t : M) - (t : Ω)) < R := Iff.rfl

end GaloisDisplacement
end Desingularization.LogResolution.GoodCharts

end ValuationDisplacement
