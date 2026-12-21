module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators

@[expose] public section

section SubstitutionComposition

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k : Type u} [Field k]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {K : Type u} [Field K] {σ σ' : Type} [Finite σ] (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst g F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h := constantCoeff_subst_eq_zero ha hg (f := F - C (constantCoeff F)) (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C] at h
  exact sub_eq_zero.1 h

noncomputable def substAlgHomComp {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ]
    (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (q : PowerSeriesHom k K σ) : PowerSeriesHom k K σ' :=
  ((substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hg)).restrictScalars (⊥ : Subfield k)).comp q

theorem substAlgHomComp_apply {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ]
    (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (q : PowerSeriesHom k K σ) (f : K) :
    substAlgHomComp g hg q f = subst g (q f) := by
  simp [substAlgHomComp]

theorem subst_ite_const_add_mul_X {K : Type u} [Field K] {σ σ' : Type} [Finite σ]
    (g : σ → MvPowerSeries σ' K) (hg : ∀ i, constantCoeff (g i) = 0) (i : σ) (a T : K) (e : Bool) :
    subst g (if e then C a * (1 + C T * X i) else C a + C T * X i : MvPowerSeries σ K) =
      if e then C a * (1 + C T * g i) else C a + C T * g i := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h1 : subst g (1 : MvPowerSeries σ K) = 1 := by
    rw [← substAlgHom_apply ha, map_one]
  cases e <;> simp [subst_mul ha, subst_add ha, subst_X ha, subst_C, h1]

theorem apply_eq_subst_apply_of_translates {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : PowerSeriesHom k K σ) (τ : PowerSeriesHom k K σ')
    (x : σ → K) (ε : σ → Bool) (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K) : IsConstantCoeffSection q → IsConstantCoeffSection τ →
    GeneratesOverPthPowers k (Sum.elim x v) → Translates q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) →
    (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f) := by
  intro hq hτ hsep htr hv hg hτx f
  have key : τ = substAlgHomComp g hg q := by
    refine ext_of_generatesOverPthPowers (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substAlgHomComp_apply, constantCoeff_subst_of_constantCoeff_eq_zero g hg, hq f, hτ f]
    · rcases j with i | b
      · simp only [Sum.elim_inl, substAlgHomComp_apply, htr i, subst_ite_const_add_mul_X g hg, hτx i]
      · simp only [Sum.elim_inr, substAlgHomComp_apply, (hv b).1, (hv b).2, subst_C]
  rw [key, substAlgHomComp_apply]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension

end SubstitutionComposition

section SumFinsuppEquivMonomials

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u

section
variable {σ : Type} [DecidableEq σ]

noncomputable abbrev sumFinsuppEquiv (σ : Type) : (σ ⊕ σ →₀ ℕ) ≃ (σ →₀ ℕ) × (σ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

theorem sumFinsuppEquiv_symm_zero_zero : (sumFinsuppEquiv σ).symm (0, 0) = 0 := by
  ext j; rcases j with j | j <;> simp

theorem sumFinsuppEquiv_symm_single_zero (i : σ) : (sumFinsuppEquiv σ).symm (Finsupp.single i 1, 0) = Finsupp.single (Sum.inl i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

theorem sumFinsuppEquiv_symm_zero_single (i : σ) : (sumFinsuppEquiv σ).symm (0, Finsupp.single i 1) = Finsupp.single (Sum.inr i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

theorem sumFinsuppEquiv_symm_single_single (i : σ) : (sumFinsuppEquiv σ).symm (Finsupp.single i 1, Finsupp.single i 1) =
    Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := by
  ext j; rcases j with j | j <;> simp [Finsupp.single_apply]

variable {K : Type u} [Field K]

theorem coeff_sumFinsuppEquiv_symm_monomial (a b a' b' : σ →₀ ℕ) (c : K) :
    coeff ((sumFinsuppEquiv σ).symm (a, b)) (monomial ((sumFinsuppEquiv σ).symm (a', b')) c) = if a = a' ∧ b = b' then c else 0 := by
  rw [coeff_monomial]
  exact if_congr ((sumFinsuppEquiv σ).symm.injective.eq_iff.trans Prod.ext_iff) rfl rfl

theorem C_mul_X_eq_monomial {τ : Type} (c : K) (i : τ) : (C c * X i : MvPowerSeries τ K) = monomial (Finsupp.single i 1) c := by
  rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

theorem monomial_sumFinsuppEquiv_symm_zero_zero (c : K) : (monomial ((sumFinsuppEquiv σ).symm (0, 0)) c : MvPowerSeries (σ ⊕ σ) K) = C c := by
  rw [sumFinsuppEquiv_symm_zero_zero, monomial_zero_eq_C_apply]

theorem monomial_sumFinsuppEquiv_symm_single_zero (i : σ) (c : K) : (monomial ((sumFinsuppEquiv σ).symm (Finsupp.single i 1, 0)) c : MvPowerSeries (σ ⊕ σ) K) =
    C c * X (Sum.inl i) := by rw [sumFinsuppEquiv_symm_single_zero, C_mul_X_eq_monomial]

theorem monomial_sumFinsuppEquiv_symm_zero_single (i : σ) (c : K) : (monomial ((sumFinsuppEquiv σ).symm (0, Finsupp.single i 1)) c : MvPowerSeries (σ ⊕ σ) K) =
    C c * X (Sum.inr i) := by rw [sumFinsuppEquiv_symm_zero_single, C_mul_X_eq_monomial]

theorem monomial_sumFinsuppEquiv_symm_single_single (i : σ) (c : K) : (monomial ((sumFinsuppEquiv σ).symm (Finsupp.single i 1, Finsupp.single i 1)) c :
    MvPowerSeries (σ ⊕ σ) K) = C c * X (Sum.inl i) * X (Sum.inr i) := by
  rw [sumFinsuppEquiv_symm_single_single, X_def, X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial]
  simp

theorem coeff_sumFinsuppEquiv_symm_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (a : σ₁ →₀ ℕ) (b : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (compExpansion τ₁ τ₂ f) = coeff a (τ₁ (coeff b (τ₂ f))) := by
  change compExpansion τ₁ τ₂ f _ = _
  simp [compExpansion]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension

end SumFinsuppEquivMonomials

section GroupLawOfTranslates

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k : Type u} [Field k]

theorem ext_sumFinsuppEquiv_symm {σ : Type} {K : Type u} [Field K] {F G : MvPowerSeries (σ ⊕ σ) K}
    (h : ∀ a b, coeff ((sumFinsuppEquiv σ).symm (a, b)) F = coeff ((sumFinsuppEquiv σ).symm (a, b)) G) : F = G := by
  ext d
  have := h (sumFinsuppEquiv σ d).1 (sumFinsuppEquiv σ d).2
  rwa [Prod.mk.eta, Equiv.symm_apply_apply] at this

theorem coeff_monomial_zero_add_monomial {σ : Type} [DecidableEq σ] {K : Type u} [Field K] (b s : σ →₀ ℕ) (hs : s ≠ 0) (u w : K) :
    coeff b (monomial 0 u + monomial s w : MvPowerSeries σ K) = if b = 0 then u else if b = s then w else 0 := by
  simp only [map_add, coeff_monomial]
  by_cases h0 : b = 0
  · subst h0; simp [Ne.symm hs]
  · simp [h0]

theorem isGroupLaw_of_generatesOverPthPowers_of_translates (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation k K) (x : Fin p.N → K)
    (v : ι → K) : GeneratesOverPthPowers k (Sum.elim x v) → Translates p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.IsGroupLaw := by
  intro hsep htr hv
  classical
  set L : Fin p.N → MvPowerSeries (Fin p.N ⊕ Fin p.N) K := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) with hLdef
  have hL : ∀ i, constantCoeff (L i) = 0 := by
    intro i; simp only [L]; split_ifs <;> simp
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL
  obtain ⟨τd, hτd⟩ := hA.exists_powerSeriesHom_compose p.τ p.τ
  have key : τd = substAlgHomComp L hL p.τ := by
    refine ext_of_generatesOverPthPowers (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substAlgHomComp_apply, constantCoeff_subst_of_constantCoeff_eq_zero L hL, p.id0, hτd]; exact hA.dbl_move p.id0 p.id0 f
    rw [hτd, substAlgHomComp_apply]
    rcases j with i | b
    · simp only [Sum.elim_inl]
      set s : Fin p.N →₀ ℕ := Finsupp.single i 1
      have hs : s ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : subst L (1 : MvPowerSeries (Fin p.N) K) = 1 := by
        rw [← substAlgHom_apply hLs, map_one]
      cases he : p.ε i
      · have hx : p.τ (x i) = monomial 0 (x i) + monomial s p.T := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial]; rfl
        have hR : subst L (p.τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) p.T + monomial ((sumFinsuppEquiv _).symm (0, s)) p.T := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, he]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, p.apply_radius, coeff_C]
            by_cases ha0 : a = 0 <;> simp [ha0, hb0]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
      · have hx : p.τ (x i) = monomial 0 (x i) + monomial s (x i * p.T) := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
          simp only [if_true, map_mul]; ring
        have hR : subst L (p.τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) (x i * p.T) + monomial ((sumFinsuppEquiv _).symm (0, s)) (x i * p.T) +
            monomial ((sumFinsuppEquiv _).symm (s, s)) (x i * p.T * p.T) := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, monomial_sumFinsuppEquiv_symm_single_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, he, h1]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, map_mul, p.apply_radius, coeff_mul_C, hx, coeff_monomial_zero_add_monomial a _ hs]
            by_cases ha0 : a = 0
            · subst ha0; simp [hb0, Ne.symm hs]
            · by_cases has : a = s <;> simp [ha0, has, hb0, hs, Ne.symm hs]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
    · simp only [Sum.elim_inr, hv b, subst_C]
      refine ext_sumFinsuppEquiv_symm fun a b' => ?_
      rw [coeff_sumFinsuppEquiv_symm_compExpansion, ← monomial_sumFinsuppEquiv_symm_zero_zero, coeff_sumFinsuppEquiv_symm_monomial, hv b, coeff_C]
      by_cases hb : b' = 0
      · subst hb; rw [if_pos rfl, hv b, coeff_C]; simp
      · rw [if_neg hb, map_zero, map_zero]; simp [hb]
  intro f
  rw [← hτd, key, substAlgHomComp_apply]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension

end GroupLawOfTranslates
