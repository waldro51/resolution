import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PthPowerGeneration

section WordExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [mul_one]
    exact hr
  · intro hx
    exact ⟨x, hx, (mul_one x).symm⟩

theorem isUnitMultiple_map_of_isBallTranslation (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (T : K') (y : Subalgebra k K)
    (z : Subalgebra k K') (hyz : y.map i ≤ z) (hTz : T ∈ z) {σ : Type} [Fintype σ] {x : σ → K}
    {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ} (hL : IsLogCoordinateSystem π y x ε τ₀) (q : LocalPresentation k K') (e : Fin q.N ≃ σ)
    (hq : IsBallTranslation i x ε T q e) {g : K} (hg : IsUnitMultiple y τ₀ g) : IsUnitMultiple z q.τ (i g) := by
  obtain ⟨u, hu, hu1, hτ⟩ := hg
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin q.N) K', ∀ d,
      coeff d u' = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) :=
    ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by
    rw [hcu]
    exact z.mul_mem (z.pow_mem hTz _) (hyz (Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩)), ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    simp
  · ext d
    rw [hBallTranslationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq g d, hτ, coeff_C_mul, coeff_C_mul, hcu,
      map_mul]
    ring

theorem preserves_of_isBallPresentationAt (hA : PowerSeriesMapProperties k) {i : K →ₐ[k] K'} {π : IdealSheaf k K} {V : BirationalSpace k K} {T : K'}
    {z : Subalgebra k K'}
    {q : LocalPresentation k K'} (hq : IsBallPresentationAt i π V ![T] T z q)
    (hkeep : ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i π y ![T] T p → Preserves p.τ z) :
    Preserves q.τ z := by
  obtain ⟨-, R, hR, hzR, p'', hp'', c, hc, hrep⟩ := hq
  have hk := hkeep R hR hzR p'' hp''
  intro f hf
  rw [hrep f]
  have h1 : HasCoeffsIn (spanIn z {1}) (p''.τ f) := by
    rw [spanIn_singleton_one]
    exact hk f hf
  have h2 := hA.coefIn_subst (S := {1}) (fun a => hc.1 a) h1
  rwa [spanIn_singleton_one] at h2

theorem coeff_inl_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) (s : σ₁) :
    coeff (Finsupp.single (Sum.inl s) 1) (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.single s 1) (τ₁ (constantCoeff (τ₂ f))) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).1 = Finsupp.single s 1 := by
    ext t
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).2 = 0 := by
    ext t
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply]

theorem coeff_inr_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h1m : IsConstantCoeffSection τ₁) (f : K) (t : σ₂) :
    coeff (Finsupp.single (Sum.inr t) 1) (compExpansion τ₁ τ₂ f) = coeff (Finsupp.single t 1) (τ₂ f) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).1 = 0 := by
    ext a
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).2 = Finsupp.single t 1 := by
    ext a
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply, h1m]

theorem constantCoeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h1m : IsConstantCoeffSection τ₁) (h2m : IsConstantCoeffSection τ₂) (f : K) : constantCoeff (compExpansion τ₁ τ₂ f) = f := by
  have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ₁ ⊕ σ₂) →₀ ℕ)) = (0, 0) := by
    ext a <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h]
  simp only [coeff_zero_eq_constantCoeff_apply]
  rw [h2m, h1m]

def wordTorusVar (t q : LocalPresentation k K) (s : Fin t.N) : (wordExpansion [t, q]).σ := Sum.inl s

def wordBallVar (t q : LocalPresentation k K) (a : Fin q.N) : (wordExpansion [t, q]).σ := Sum.inr (Sum.inl a)

theorem coeff_wordTorusVar_wordExpansion (t q : LocalPresentation k K) (f : K) (s : Fin t.N) :
    coeff (Finsupp.single (wordTorusVar t q s) 1) ((wordExpansion [t, q]).τ f) =
      coeff (Finsupp.single s 1) (t.τ f) := by
  refine (coeff_inl_compExpansion (K := K) t.τ (wordExpansion [q]).τ f s).trans ?_
  congr 2
  show constantCoeff (compExpansion q.τ (wordExpansion []).τ f) = f
  exact constantCoeff_compExpansion _ _ q.id0 (fun g => by show constantCoeff (C g) = g; simp) f

theorem coeff_wordBallVar_wordExpansion (t q : LocalPresentation k K) (f : K) (a : Fin q.N) :
    coeff (Finsupp.single (wordBallVar t q a) 1) ((wordExpansion [t, q]).τ f) =
      coeff (Finsupp.single a 1) (q.τ f) := by
  refine (coeff_inr_compExpansion (K := K) t.τ (wordExpansion [q]).τ t.id0 f (Sum.inl a : (wordExpansion [q]).σ)).trans ?_
  exact (coeff_inl_compExpansion (K := K) q.τ (wordExpansion []).τ f a).trans (by congr 2)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end WordExpansion

section LogJacobian

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_pow {z : Subalgebra k K} {T : K} (hT : IsUnitIn z T) (n : ℕ) : IsUnitIn z (T ^ n) := by
  refine ⟨z.pow_mem hT.1 n, pow_ne_zero n hT.2.1, ?_⟩
  rw [← inv_pow]
  exact z.pow_mem hT.2.2 n

theorem isUnitIn_det_logJacobian_wordExpansion {σ : Type} [Fintype σ] [DecidableEq σ] (t q : LocalPresentation k K) (e : Fin q.N ≃ σ) (x' : σ → K)
    (ε : σ → Bool) (T : K) (z : Subalgebra k K) (s0 : Fin t.N) (hT : IsUnitIn z T) (hx0 : ∀ j, ε j = true → x' j ≠ 0)
    (hq : Translates q.τ (fun a => x' (e a)) (fun a => ε (e a)) X T) (hqT : q.τ T = C T)
    (htT : t.τ T = C T * (1 + X s0)) (τ : K → MvPowerSeries (wordExpansion [t, q]).σ K) (hτ : ∀ f, τ f = (wordExpansion [t, q]).τ f) :
    IsUnitIn z (Matrix.det (Matrix.of fun (r l : σ ⊕ Unit) =>
      coeff (Finsupp.single ((Sum.elim (fun j => wordBallVar t q (e.symm j))
        (fun _ => wordTorusVar t q s0)) l) 1)
      (if Sum.elim ε (fun _ => true) r then C ((Sum.elim x' (fun _ => T)) r)⁻¹ * τ ((Sum.elim x' (fun _ => T)) r)
        else τ ((Sum.elim x' (fun _ => T)) r)))) := by
  set M := (Matrix.of fun (r l : σ ⊕ Unit) =>
      coeff (Finsupp.single ((Sum.elim (fun j => wordBallVar t q (e.symm j))
        (fun _ => wordTorusVar t q s0)) l) 1)
      (if Sum.elim ε (fun _ => true) r then C ((Sum.elim x' (fun _ => T)) r)⁻¹ * τ ((Sum.elim x' (fun _ => T)) r)
        else τ ((Sum.elim x' (fun _ => T)) r))) with hM
  have hqb : ∀ f a, coeff (Finsupp.single (wordBallVar t q a) 1) (τ f) = coeff (Finsupp.single a 1) (q.τ f) := by
    intro f a; rw [hτ]; exact coeff_wordBallVar_wordExpansion t q f a
  have htb : ∀ f s, coeff (Finsupp.single (wordTorusVar t q s) 1) (τ f) = coeff (Finsupp.single s 1) (t.τ f) := by
    intro f s; rw [hτ]; exact coeff_wordTorusVar_wordExpansion t q f s
  have hsne : ∀ a : Fin q.N, (Finsupp.single a 1 : Fin q.N →₀ ℕ) ≠ 0 :=
    fun a => Finsupp.single_ne_zero.2 one_ne_zero
  have h21 : M.toBlocks₂₁ = 0 := by
    ext r j
    simp only [Matrix.toBlocks₂₁, hM, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, if_true, Matrix.zero_apply]
    rw [coeff_C_mul, hqb, hqT, coeff_C, if_neg (hsne _), mul_zero]
  have h22 : M.toBlocks₂₂ = 1 := by
    ext r l
    simp only [Matrix.toBlocks₂₂, hM, Matrix.of_apply, Sum.elim_inr, if_true, Matrix.one_apply_eq,
      Subsingleton.elim r l]
    rw [coeff_C_mul, htb, htT, coeff_C_mul, map_add, coeff_one,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero), coeff_X, if_pos rfl, zero_add, mul_one,
      inv_mul_cancel₀ hT.2.1]
  have h11 : M.toBlocks₁₁ = T • (1 : Matrix σ σ K) := by
    ext j j'
    show coeff (Finsupp.single (wordBallVar t q (e.symm j')) 1)
      (if ε j = true then C (x' j)⁻¹ * τ (x' j) else τ (x' j)) = (T • (1 : Matrix σ σ K)) j j'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hqj := hq (e.symm j)
    simp only [Equiv.apply_symm_apply] at hqj
    have hX : coeff (Finsupp.single (e.symm j') 1) (X (e.symm j) : MvPowerSeries (Fin q.N) K) =
        if j = j' then 1 else 0 := by
      rw [coeff_X]
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'
        exact h (e.symm.injective (Finsupp.single_left_injective one_ne_zero h').symm)
    have hc1 : coeff (Finsupp.single (e.symm j') 1) (1 : MvPowerSeries (Fin q.N) K) = 0 := by
      rw [coeff_one, if_neg (hsne _)]
    have hcC : coeff (Finsupp.single (e.symm j') 1) (C (x' j) : MvPowerSeries (Fin q.N) K) = 0 := by
      rw [coeff_C, if_neg (hsne _)]
    by_cases hε : ε j = true
    · rw [if_pos hε] at hqj ⊢
      rw [coeff_C_mul, hqb, hqj, coeff_C_mul, map_add, hc1, coeff_C_mul, hX, zero_add,
        ← mul_assoc, inv_mul_cancel₀ (hx0 j hε), one_mul]
    · rw [if_neg hε] at hqj ⊢
      rw [hqb, hqj, map_add, hcC, coeff_C_mul, hX, zero_add]
  rw [← Matrix.fromBlocks_toBlocks M, h21, h11, h22, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  exact isUnitIn_pow hT _
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

end LogJacobian
