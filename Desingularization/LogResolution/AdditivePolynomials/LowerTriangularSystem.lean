import Desingularization.LogResolution.AdditivePolynomials.IsometricAutomorphism

section LiftedMatrixEntry

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂) (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
  (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))} (F : WeightEchelonBasis U.I Cb)
  (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Yx : Fin F.m → MvPolynomial (Fin U.M) (coeffValuationSubring U.K'))

noncomputable def residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : coeffValuationSubring U.K' := Classical.choose (IsLocalRing.residue_surjective c)

lemma residue_residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : IsLocalRing.residue _ (residueLift c) = c :=
  Classical.choose_spec (IsLocalRing.residue_surjective c)

noncomputable def liftedMatrixEntry (i i' : Fin F.m) : integralSubring U :=
  (l i').sum fun β c => integralTaylorHom U (residueLift c) * (substitutedPolynomial Dh.Θ Dh.cc (Yx i)).coeff β

include hred hL hφ

lemma reductionHom_liftedMatrixEntry (hY : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i) (i i' : Fin F.m) :
    reductionHom hred (liftedMatrixEntry Dh F l Yx i i') = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) := by
  rw [liftedMatrixEntry, coeffPairing, map_finsuppSum, ← hY i, ← Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only []
  rw [map_mul, coeff_map, reductionHom_apply, coe_integralTaylorHom, ← hφ, residue_residueLift]

theorem norm_equiv_sub_liftedMatrixEntry_lt_one (hI : IsReductionKernelIdeal U.K' U.x U.I) (hY : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i)
    (Θ' : Matrix (Fin F.m) (Fin F.m) E) (hΘ' : ∀ i i', Θ' i i' = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))))
    (h3 : ∀ i, linearSubst Dh.residueMatrix (map φ₂ (F.y i)) - ∑ i', C (Θ' i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁))
    (yt : Fin F.m → U.AA) (hyt : ∀ i, IsCongrLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i)) (i : Fin F.m) :
    ‖Dh.H (U.jA (yt i)) - ∑ i', U.jO (liftedMatrixEntry Dh F l Yx i i') * U.jA (yt i')‖ < 1 := by
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    substitutedPolynomial Dh.Θ Dh.cc (Yx i) - ∑ i', C (liftedMatrixEntry Dh F l Yx i i') * map (integralTaylorHom U) (Yx i')
  have hmem : map (reductionHom hred) T ∈ U.I.map (map φ₁) := by
    simp only [T, map_sub, map_sum, map_mul, map_C, Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, map_reductionHom_map_integralTaylorHom hred φ₁ hφ, hY,
      reductionHom_liftedMatrixEntry Dh hred φ₁ hL hφ F l Yx hY, ← hΘ']
    exact h3 i
  have hT := (norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL T).2 hmem
  simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval₂_substitutedPolynomial hred φ₁ hL, eval₂_map_integralTaylorHom] at hT
  have hc : ∀ i, ‖((evalFrame U (Yx i) - yt i : U.AA) : P)‖ < 1 := fun i => by
    push_cast; rw [coe_evalFrame]
    have h1 := IsCongrLiftModIdeal.evalIntegral hI (Yx i)
    rw [hY] at h1
    exact h1.norm_sub_lt_one hI (hyt i)
  exact norm_sub_sum_lt_one_of_congr Dh.H Dh.iso (fun i' => liftedMatrixEntry Dh F l Yx i i') _ _ _ _ (hc i) hc hT
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end LiftedMatrixEntry

section LowerTriangularSystem

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {S : Type u} [Field S] {m : ℕ}

theorem eq_of_mulVec_eq_of_isLowerTriangular (Ω : Matrix (Fin m) (Fin m) S) (htri : ∀ i i', i < i' → Ω i i' = 0) (hd : ∀ i, Ω i i ≠ 0)
    (X Y : Fin m → S) (h : ∀ i, ∑ l, Ω i l * X l = ∑ l, Ω i l * Y l) : X = Y := by
  have hZ : ∀ i, ∑ l, Ω i l * (X l - Y l) = 0 := fun i => by
    simp only [mul_sub, Finset.sum_sub_distrib, h i, sub_self]
  suffices ∀ n : ℕ, ∀ i : Fin m, i.val = n → X i = Y i from funext fun i => this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    have h1 := hZ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ l ∈ Finset.univ.erase i, Ω i l * (X l - Y l) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with hlt | hlt
      · rw [ih l.val (hi ▸ hlt) l rfl, sub_self, mul_zero]
      · rw [htri i l hlt, zero_mul]
    rw [h2, add_zero] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hd i))

variable {κ : Type u} [Field κ]

lemma eval₂_eq_sum_range (f : κ →+* S) (T : S) (q : Polynomial κ) (N : ℕ) (hN : q.natDegree < N) :
    q.eval₂ f T = ∑ n ∈ Finset.range N, f (q.coeff n) * T ^ n :=
  Polynomial.eval₂_eq_sum_range' f hN T

theorem eq_sum_eval₂_mul_of_isLowerTriangular (Ω : Matrix (Fin m) (Fin m) S) (htri : ∀ i i', i < i' → Ω i i' = 0) (hd : ∀ i, Ω i i ≠ 0)
    (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε hε : κ →+* S) (χ T : S)
    (hcanon : ∀ n i i', ∑ l, hε ((γ i l).coeff n) * Ω l i' = χ ^ n * ∑ l, Ω i l * ε ((γ l i').coeff n))
    (r X : Fin m → S) (hX : ∀ i, ∑ i', Ω i i' * X i' = ∑ l, (γ i l).eval₂ hε T * ∑ i', Ω l i' * r i') :
    ∀ l, X l = ∑ i', (γ l i').eval₂ ε (χ * T) * r i' := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ a b, (γ a b).natDegree < N :=
    ⟨(∑ a, ∑ b, (γ a b).natDegree) + 1, fun a b => Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun b => (γ a b).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (γ a b).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)))⟩
  have key := eq_of_mulVec_eq_of_isLowerTriangular Ω htri hd X (fun l => ∑ i', (γ l i').eval₂ ε (χ * T) * r i') fun i => by
    rw [hX i]
    have eL : ∑ l, (γ i l).eval₂ hε T * ∑ i', Ω l i' * r i' =
        ∑ i', (∑ n ∈ Finset.range N, T ^ n * ∑ l, hε ((γ i l).coeff n) * Ω l i') * r i' := by
      simp only [eval₂_eq_sum_range _ _ _ N (hN _ _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have eR : ∑ l, Ω i l * ∑ i', (γ l i').eval₂ ε (χ * T) * r i' =
        ∑ i', (∑ n ∈ Finset.range N, T ^ n * (χ ^ n * ∑ l, Ω i l * ε ((γ l i').coeff n))) * r i' := by
      simp only [eval₂_eq_sum_range _ _ _ N (hN _ _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [eL, eR]
    simp only [hcanon]
  intro l
  exact congrFun key l
end
section
variable {R : Type*} [CommRing R] {E S : Type u} [Field E] [Field S] {m : ℕ}

theorem sum_mul_eq_div_pow_mul_of_factor_through (ρ : R →+* E) (ω : R →+* S) (hρω : ∀ a b, ρ a = ρ b → ω a = ω b)
    (a b c d : Fin m → Fin m → R) (u v : R) (hv : ρ v ≠ 0) (hωv : ω v ≠ 0) (n : ℕ)
    (h : ∀ i i', ∑ l, ρ (a i l) * ρ (b l i') = (ρ u / ρ v) ^ n * ∑ l, ρ (c i l) * ρ (d l i')) :
    ∀ i i', ∑ l, ω (a i l) * ω (b l i') = (ω u / ω v) ^ n * ∑ l, ω (c i l) * ω (d l i') := by
  intro i i'
  have h2 : ρ (v ^ n * ∑ l, a i l * b l i') = ρ (u ^ n * ∑ l, c i l * d l i') := by
    simp only [map_mul, map_pow, map_sum]
    rw [h i i', div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hv)]
  have h3 := hρω _ _ h2
  simp only [map_mul, map_pow, map_sum] at h3
  rw [div_pow, div_mul_eq_mul_div, ← h3, mul_div_cancel_left₀ _ (pow_ne_zero n hωv)]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end LowerTriangularSystem
