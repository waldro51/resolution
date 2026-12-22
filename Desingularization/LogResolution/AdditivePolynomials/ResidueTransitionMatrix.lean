module

public import Desingularization.LogResolution.AdditivePolynomials.BoundedSubalgebraResidue
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section CoordinateMonomial

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def monomialClass (β : Fin U.M →₀ ℕ) :
    MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') ⧸ U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
  (U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')).mkQ (monomial β 1)

lemma exists_linearIndependent_monomialClass_span (S : Finset (Fin U.M →₀ ℕ)) : ∃ (ι : Type u) (_ : Fintype ι) (e : ι → (Fin U.M →₀ ℕ)),
    LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (fun i => monomialClass U (e i)) ∧
    ∀ β ∈ S, monomialClass U β ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Set.range fun i => monomialClass U (e i)) := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (monomialClass U '' (S : Set _))
  have hfin : b.Finite := ((S.finite_toSet).image _).subset hbs
  letI : Fintype b := hfin.fintype
  have hex : ∀ v : b, ∃ β, monomialClass U β = v := fun v => by
    obtain ⟨β, -, hβ⟩ := hbs v.2
    exact ⟨β, hβ⟩
  choose e he using hex
  have hfe : (fun i => monomialClass U (e i)) = (Subtype.val : b → _) := funext he
  refine ⟨b, this, e, by rw [hfe]; exact hli, fun β hβ => ?_⟩
  rw [hfe, Subtype.range_coe, hspan]
  exact Submodule.subset_span ⟨β, hβ, rfl⟩

def coordMonomialAffine (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a n => coordAffine U a ^ n

lemma coe_coordMonomialAffine (β : Fin U.M →₀ ℕ) : (coordMonomialAffine U β : P) = β.prod fun a n => U.x a ^ n := by
  simp [coordMonomialAffine, Finsupp.prod, coordAffine]

lemma norm_coordMonomialAffine_le_one (β : Fin U.M →₀ ℕ) : ‖(coordMonomialAffine U β : P)‖ ≤ 1 := by
  rw [coe_coordMonomialAffine, Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (U.aff.1 a).2

lemma evalCoeffField_monomial (β : Fin U.M →₀ ℕ) (c : U.K') :
    evalCoeffField U.K' U.x (monomial β c) = (c : P) * (coordMonomialAffine U β : P) := by
  rw [evalCoeffField, eval₂_monomial, coe_coordMonomialAffine]; rfl

lemma evalCoeffField_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin U.M) U.K') :
    evalCoeffField U.K' U.x (∑ i ∈ s, f i) = ∑ i ∈ s, evalCoeffField U.K' U.x (f i) := by
  simp only [evalCoeffField]
  exact map_sum (eval₂Hom U.K'.subtype U.x) f s

lemma isReduction_sum_monomial {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (c : ι → U.K') (hc : ∀ i, ‖c i‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((∑ i, monomial (e i) (c i) : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (∑ i, monomial (e i) (residue (c i))) := by
  classical
  intro γ
  have hn : ‖AddMonoidAlgebra.coeff (∑ i, monomial (e i) (c i)) γ‖ ≤ 1 := by
    rw [coeff_sum]
    exact norm_sum_le_one _ _ fun i _ => by
      rw [coeff_monomial]; split_ifs
      · exact hc i
      · simp
  refine ⟨⟨_, mem_valuationSubring_iff.2 hn⟩, by rw [MvPolynomial.coeff_coe], ?_⟩
  rw [← residue_coe]
  change residue (AddMonoidAlgebra.coeff (∑ i, monomial (e i) (c i)) γ) = _
  rw [coeff_sum, coeff_sum, residue_sum _ _ fun i _ => by
    rw [coeff_monomial]; split_ifs
    · exact hc i
    · simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact residue_zero

lemma mkQ_sum_monomial {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (r : ι → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :
    (U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')).mkQ (∑ i, monomial (e i) (r i)) = ∑ i, r i • monomialClass U (e i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monomialClass, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem norm_coeff_le_norm_sum_mul_coordMonomialAffine {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ))
    (hli : LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (fun i => monomialClass U (e i))) (c : ι → U.K') :
    ∀ i, ‖(c i : P)‖ ≤ ‖∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)‖ := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => ‖(c i : P)‖
  set m := c i₁
  have hm : 0 < ‖(m : P)‖ := lt_of_le_of_lt (norm_nonneg _) (hi₀.trans_le (hi₁ i₀))
  have hm0 : m ≠ 0 := fun h => by rw [h] at hm; simp at hm
  set c' : ι → U.K' := fun i => c i / m
  have hc' : ∀ i, ‖c' i‖ ≤ 1 := fun i => by
    change ‖((c i / m : U.K') : P)‖ ≤ 1
    rw [Subfield.coe_div, norm_div, div_le_one hm]; exact hi₁ i
  set Gp : MvPolynomial (Fin U.M) U.K' := ∑ i, monomial (e i) (c' i)
  have hev : ‖evalCoeffField U.K' U.x Gp‖ < 1 := by
    have e1 : evalCoeffField U.K' U.x Gp = (∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)) / (m : P) := by
      rw [evalCoeffField_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalCoeffField_monomial]; simp only [c', Subfield.coe_div]; ring
    rw [e1, norm_div, div_lt_one hm]
    exact hi₀.trans_le (hi₁ i₀)
  have hI : (∑ i, monomial (e i) (residue (c' i))) ∈ U.I := (U.I_eq _).2 ⟨Gp, isReduction_sum_monomial U e c' hc', hev⟩
  have h0 : ∑ i, residue (c' i) • monomialClass U (e i) = 0 := by
    rw [← mkQ_sum_monomial, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI
  have := Fintype.linearIndependent_iff.1 hli _ h0 i₁
  have h1 : c' i₁ = 1 := div_self hm0
  rw [h1, residue_one] at this
  exact one_ne_zero this

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end CoordinateMonomial

section MonomialClassReduction

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma isReduction_of_coeff (Gp : MvPolynomial (Fin U.M) U.K') (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : ∀ γ, ‖Gp.coeff γ‖ ≤ 1 ∧ residue (Gp.coeff γ) = Gb.coeff γ) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (Gp : MvPowerSeries (Fin U.M) U.K') Gb := fun γ =>
  ⟨⟨_, mem_valuationSubring_iff.2 (h γ).1⟩, by rw [MvPolynomial.coeff_coe], by rw [← residue_coe]; exact (h γ).2⟩

lemma norm_evalCoeffField_lt_one (Gp : MvPolynomial (Fin U.M) U.K') (h : ∀ γ, ‖Gp.coeff γ‖ < 1) :
    ‖evalCoeffField U.K' U.x Gp‖ < 1 := by
  rw [evalCoeffField, eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul]
  have h2 : ‖∏ i ∈ d.support, U.x i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (U.aff.1 a).2
  calc ‖U.K'.subtype (Gp.coeff d)‖ * ‖∏ i ∈ d.support, U.x i ^ d i‖ ≤ ‖U.K'.subtype (Gp.coeff d)‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h d

theorem exists_coeffs_of_monomialClass_mem_span {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (β : Fin U.M →₀ ℕ)
    (hβ : monomialClass U β ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Set.range fun i => monomialClass U (e i))) :
    ∃ c : ι → U.K', (∀ i, ‖c i‖ ≤ 1) ∧
      ‖(coordMonomialAffine U β : P) - ∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)‖ < 1 ∧
      monomial β 1 - ∑ i, monomial (e i) (residue (c i)) ∈ U.I := by
  classical
  obtain ⟨cb, hcb⟩ := (Submodule.mem_span_range_iff_exists_fun (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')).1 hβ
  choose c hc1 hc2 using fun i => exists_residue_eq (cb i)
  refine ⟨c, hc1, ?_, ?_⟩
  swap
  · rw [← Submodule.restrictScalars_mem (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'), ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, map_sub, mkQ_sum_monomial]
    simp only [hc2, hcb]
    exact sub_eq_zero.2 rfl
  set Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') := monomial β 1 - ∑ i, monomial (e i) (residue (c i))
  have hI : Gb ∈ U.I := by
    rw [← Submodule.restrictScalars_mem (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'), ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, map_sub, mkQ_sum_monomial]
    simp only [hc2, hcb]
    exact sub_eq_zero.2 rfl
  set Gp : MvPolynomial (Fin U.M) U.K' := monomial β 1 - ∑ i, monomial (e i) (c i)
  have hcoef : ∀ γ, ‖Gp.coeff γ‖ ≤ 1 ∧ residue (Gp.coeff γ) = Gb.coeff γ := by
    intro γ
    have hs : ∀ i ∈ Finset.univ, ‖(monomial (e i) (c i) : MvPolynomial (Fin U.M) U.K').coeff γ‖ ≤ 1 :=
      fun i _ => by rw [coeff_monomial]; split_ifs; exacts [hc1 i, by simp]
    have hm : ‖(monomial β (1 : U.K')).coeff γ‖ ≤ 1 := by rw [coeff_monomial]; split_ifs <;> simp
    have hsum := norm_sum_le_one _ _ hs
    simp only [Gp, Gb, MvPolynomial.coeff_sub, coeff_sum] at hsum ⊢
    refine ⟨?_, ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hm (by rw [norm_neg]; exact hsum))
    · rw [residue_sub hm hsum, residue_sum _ _ hs]
      congr 1
      · rw [coeff_monomial, coeff_monomial]; split_ifs; exacts [residue_one, residue_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_monomial, coeff_monomial]; split_ifs; exacts [rfl, residue_zero]
  obtain ⟨G₁, hG₁, hlt⟩ := (U.I_eq Gb).1 hI
  have hdiff : ‖evalCoeffField U.K' U.x (Gp - G₁)‖ < 1 := by
    refine norm_evalCoeffField_lt_one U _ fun γ => ?_
    obtain ⟨a, ha1, ha2⟩ := isReduction_of_coeff U Gp Gb hcoef γ
    obtain ⟨b, hb1, hb2⟩ := hG₁ γ
    rw [MvPolynomial.coeff_coe] at ha1 hb1
    have hab : IsLocalRing.residue _ (a - b) = 0 := by rw [map_sub, ha2, hb2, sub_self]
    rw [isLocalRing_residue_eq_zero_iff] at hab
    rw [MvPolynomial.coeff_sub, ← ha1, ← hb1]
    exact hab
  have hsub : evalCoeffField U.K' U.x (Gp - G₁) = evalCoeffField U.K' U.x Gp - evalCoeffField U.K' U.x G₁ := by
    simp only [evalCoeffField]; exact map_sub (eval₂Hom U.K'.subtype U.x) Gp G₁
  have hGp : ‖evalCoeffField U.K' U.x Gp‖ < 1 := by
    have e : evalCoeffField U.K' U.x Gp = evalCoeffField U.K' U.x (Gp - G₁) + evalCoeffField U.K' U.x G₁ := by rw [hsub]; ring
    rw [e]; exact norm_add_lt_one hdiff hlt
  have e2 : evalCoeffField U.K' U.x Gp = (coordMonomialAffine U β : P) - ∑ i, (c i : P) * (coordMonomialAffine U (e i) : P) := by
    have hs2 : evalCoeffField U.K' U.x Gp = evalCoeffField U.K' U.x (monomial β 1) -
        evalCoeffField U.K' U.x (∑ i, monomial (e i) (c i)) := by
      simp only [Gp, evalCoeffField]; exact map_sub (eval₂Hom U.K'.subtype U.x) _ _
    rw [hs2, evalCoeffField_sum, evalCoeffField_monomial]
    simp_rw [evalCoeffField_monomial]
    simp
  rw [← e2]; exact hGp

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end MonomialClassReduction

section LinearExtensionDual

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

section
variable {σ : Type} {κ E : Type u} [Field κ] [Field E] (I : Ideal (MvPolynomial σ κ)) (φ : κ →+* E)

lemma exists_linearMap_vanishing_on_ideal_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → (σ →₀ ℕ))
    (li : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (monomial (e i) (1 : κ))) (i : ι) :
    ∃ f : MvPolynomial σ κ →ₗ[κ] κ, (∀ G ∈ I, f G = 0) ∧
      ∀ l, f (monomial (e l) 1) = if l = i then 1 else 0 := by
  classical
  obtain ⟨h, hh⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp li.repr)
  refine ⟨h.comp (I.restrictScalars κ).mkQ, ?_, ?_⟩
  · intro G hG
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.restrictScalars_mem _ _ _).mpr hG), map_zero]
  · intro l
    have hmem : (I.restrictScalars κ).mkQ (monomial (e l) (1 : κ)) ∈
        Submodule.span κ (Set.range fun i => (I.restrictScalars κ).mkQ (monomial (e i) (1 : κ))) :=
      Submodule.subset_span ⟨l, rfl⟩
    have := LinearMap.congr_fun hh ⟨_, hmem⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      li.repr_eq_single l _ rfl, Finsupp.lapply_apply, Finsupp.single_apply] at this
    rw [LinearMap.comp_apply, this]

noncomputable def linearExtension (f : MvPolynomial σ κ →ₗ[κ] κ) : MvPolynomial σ E →ₗ[E] E :=
  (basisMonomials σ E).constr E fun γ => φ (f (monomial γ 1))

variable {I φ}

lemma linearExtension_monomial (f : MvPolynomial σ κ →ₗ[κ] κ) (γ : σ →₀ ℕ) (a : E) :
    linearExtension φ f (monomial γ a) = a * φ (f (monomial γ 1)) := by
  have : (monomial γ a : MvPolynomial σ E) = a • basisMonomials σ E γ := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, linearExtension, (basisMonomials σ E).constr_basis, smul_eq_mul]

lemma linearExtension_map (f : MvPolynomial σ κ →ₗ[κ] κ) (g : MvPolynomial σ κ) :
    linearExtension φ f (MvPolynomial.map φ g) = φ (f g) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hm : (monomial γ (AddMonoidAlgebra.coeff g γ) : MvPolynomial σ κ) = AddMonoidAlgebra.coeff g γ • monomial γ (1 : κ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [map_monomial, linearExtension_monomial, hm, map_smul, smul_eq_mul, map_mul]

lemma linearExtension_eq_zero_of_mem_map (f : MvPolynomial σ κ →ₗ[κ] κ) (hf : ∀ G ∈ I, f G = 0) :
    ∀ F ∈ I.map (MvPolynomial.map φ), linearExtension φ f F = 0 := by
  have key : ∀ q : MvPolynomial σ E, ∀ g ∈ I, linearExtension φ f (q * MvPolynomial.map φ g) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => intro g hg; rw [C_mul', map_smul, linearExtension_map, hf g hg, map_zero, smul_zero]
    | add q₁ q₂ h₁ h₂ => intro g hg; rw [add_mul, map_add, h₁ g hg, h₂ g hg, add_zero]
    | mul_X q n ih =>
      intro g hg
      have e : q * X n * MvPolynomial.map φ g = q * MvPolynomial.map φ (X n * g) := by
        rw [map_mul, map_X]; ring
      rw [e]; exact ih _ (I.mul_mem_left _ hg)
  intro F hF
  have : ∀ q, linearExtension φ f (q * F) = 0 := by
    refine Submodule.span_induction (p := fun F _ => ∀ q, linearExtension φ f (q * F) = 0) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨g, hg, rfl⟩ q; exact key q g hg
    · intro q; rw [mul_zero, map_zero]
    · intro x y _ _ hx hy q; rw [mul_add, map_add, hx q, hy q, add_zero]
    · intro a x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using this 1

theorem coeffs_eq_zero_of_sum_monomial_mem_map {ι : Type*} [Fintype ι] (e : ι → (σ →₀ ℕ))
    (li : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (monomial (e i) (1 : κ)))
    (c : ι → E) (h : ∑ i, monomial (e i) (c i) ∈ I.map (MvPolynomial.map φ)) : c = 0 := by
  classical
  funext i
  obtain ⟨f, hf1, hf2⟩ := exists_linearMap_vanishing_on_ideal_dual I e li i
  have := linearExtension_eq_zero_of_mem_map (φ := φ) f hf1 _ h
  rw [map_sum] at this
  simp_rw [linearExtension_monomial, hf2] at this
  simpa using this

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end LinearExtensionDual

section CoordinateMonomialNorm

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma eval₂_coordAffine_eq_sum (G : MvPolynomial (Fin U.M) U.O) :
    MvPolynomial.eval₂ U.jO (fun a => U.jA (coordAffine U a)) G =
      ∑ β ∈ G.support, U.jO (G.coeff β) * U.jA (coordMonomialAffine U β) := by
  rw [eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coordMonomialAffine, Finsupp.prod, map_prod]
  simp_rw [map_pow]

lemma norm_sum_coordMonomialAffine_lt_one_iff {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ))
    (hli : LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (fun i => monomialClass U (e i))) (d : ι → U.O) :
    ‖∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i))‖ < 1 ↔ ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 := by
  classical
  set n := Fintype.card ι
  set eqv := Fintype.equivFin ι
  have horth : ∀ c : Fin n → P, (∀ t, c t ∈ U.K') →
      ∀ t, ‖c t‖ ≤ ‖∑ t, c t * ((fun t => coordMonomialAffine U (e (eqv.symm t))) t : P)‖ := by
    intro c hc t
    have := norm_coeff_le_norm_sum_mul_coordMonomialAffine U e hli (fun i => ⟨c (eqv i), hc _⟩) (eqv.symm t)
    simp only [Equiv.apply_symm_apply] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [← Equiv.sum_comp eqv (fun t => c t * (coordMonomialAffine U (e (eqv.symm t)) : P))]
    simp
  have key := U.orthO n (fun t => coordMonomialAffine U (e (eqv.symm t))) (fun t => norm_coordMonomialAffine_le_one U _) horth
    (fun t => d (eqv.symm t))
  have hsum : ∑ t, U.jO (d (eqv.symm t)) * U.jA (coordMonomialAffine U (e (eqv.symm t))) =
      ∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) :=
    Equiv.sum_comp eqv.symm (fun i => U.jO (d i) * U.jA (coordMonomialAffine U (e i)))
  rw [hsum] at key
  constructor
  · intro h i
    have := (key _ (norm_nonneg _)).1 le_rfl (eqv i)
    simp only [Equiv.symm_apply_apply] at this
    exact this.trans_lt h
  · intro h
    by_cases hne : Nonempty ι
    · obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => Desingularization.NonarchimedeanAnalysis.supNorm (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
      have := (key _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun t => hi₁ _
      exact this.trans_lt (h i₁)
    · rw [not_nonempty_iff] at hne
      simp

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end CoordinateMonomialNorm

section IntegralCoefficientReduction

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → U.O) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((∑ i ∈ s, f i : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have : ((∑ i ∈ s, f i : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ integralSubring j P := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Subring.sum_mem _ fun i hi => hf i hi
  exact this

lemma hasIntegralCoeffs_mul {f g : U.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((f * g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [MulMemClass.coe_mul]
  exact hasIntegralCoeffs_mul_of_hasIntegralCoeffs hf hg

variable {E : Type u} [Field E] {red : U.O → E}
  (hred : ∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
      red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧
        (red c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1))
include hred

lemma reduction_zero : red 0 = 0 :=
  ((hred 0 0 (fun I => by simp) (fun I => by simp)).2.2).2 (by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero])

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → U.O) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    red (∑ i ∈ s, f i) = ∑ i ∈ s, red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_zero U hred]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hred _ _ (hf a (Finset.mem_insert_self a s)) (hasIntegralCoeffs_sum U s f hs)).1, ih hs]

theorem norm_eval₂_frame_lt_one_iff_mem_map (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)
    (hφ : ∀ a : (NormedField.valuation (K := U.K')).valuationSubring,
      φ₁ (IsLocalRing.residue _ a) = red (U.taylor a))
    (G : MvPolynomial (Fin U.M) U.O) (hG : ∀ α, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((G.coeff α : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (Gb : MvPolynomial (Fin U.M) E) (hGb : ∀ α, Gb.coeff α = red (G.coeff α)) :
    ‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      Gb ∈ U.I.map (MvPolynomial.map φ₁) := by
  classical
  set S := G.support
  obtain ⟨ι, _, e, hli, hspan⟩ := exists_linearIndependent_monomialClass_span U S
  have hc : ∀ β ∈ S, ∃ c : ι → U.K', (∀ i, ‖c i‖ ≤ 1) ∧
      ‖(coordMonomialAffine U β : P) - ∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)‖ < 1 ∧
      monomial β 1 - ∑ i, monomial (e i) (residue (c i)) ∈ U.I := fun β hβ => exists_coeffs_of_monomialClass_mem_span U e β (hspan β hβ)
  choose! c hc1 hc2 hc3 using hc
  obtain ⟨r, hrdef⟩ : ∃ r : (Fin U.M →₀ ℕ) → U.AA,
      r = fun β => coordMonomialAffine U β - ∑ i, subfieldToAffine U (c β i) * coordMonomialAffine U (e i) := ⟨_, rfl⟩
  have hr : ∀ β ∈ S, ‖(r β : P)‖ < 1 := by
    intro β hβ
    have e1 : ((r β : U.AA) : P) = (coordMonomialAffine U β : P) - ∑ i, (c β i : P) * (coordMonomialAffine U (e i) : P) := by
      rw [hrdef]
      change ((coordMonomialAffine U β - ∑ i, subfieldToAffine U (c β i) * coordMonomialAffine U (e i) : U.AA) : P) = _
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [e1]
    exact hc2 β hβ
  obtain ⟨d, hddef⟩ : ∃ d : ι → U.O, d = fun i => ∑ β ∈ S, G.coeff β * U.taylor (c β i) := ⟨_, rfl⟩
  have htay : ∀ β ∈ S, ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U.taylor (c β i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun β hβ i => hasIntegralCoeffs_taylor U (hc1 β hβ i)
  have hdint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i => by
    rw [hddef]
    exact hasIntegralCoeffs_sum U _ _ fun β hβ => hasIntegralCoeffs_mul U (hG β) (htay β hβ i)
  have hxm : ∀ β, U.jA (coordMonomialAffine U β) = U.jA (r β) + ∑ i, U.jO (U.taylor (c β i)) * U.jA (coordMonomialAffine U (e i)) := by
    intro β
    rw [hrdef]
    dsimp only
    rw [map_sub, map_sum]
    have : ∀ i, U.jA (subfieldToAffine U (c β i) * coordMonomialAffine U (e i)) = U.jO (U.taylor (c β i)) * U.jA (coordMonomialAffine U (e i)) :=
      fun i => by rw [map_mul, ofAdjoinRange_subfieldToAffine]
    simp only [this]
    abel
  have hdec : MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G =
      ∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) + ∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β) := by
    rw [show (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) = fun a => U.jA (coordAffine U a) from rfl, eval₂_coordAffine_eq_sum]
    have hs : ∑ β ∈ S, U.jO (G.coeff β) * U.jA (coordMonomialAffine U β) = ∑ β ∈ S, (U.jO (G.coeff β) * U.jA (r β) +
        ∑ i, U.jO (G.coeff β) * (U.jO (U.taylor (c β i)) * U.jA (coordMonomialAffine U (e i)))) :=
      Finset.sum_congr rfl fun β _ => by rw [hxm β, mul_add, Finset.mul_sum]
    rw [hs, Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hddef, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  have herr : ‖∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)‖ < 1 := by
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun β hβ => ?_
    calc ‖U.jO (G.coeff β) * U.jA (r β)‖ ≤ ‖U.jO (G.coeff β)‖ * ‖U.jA (r β)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(r β : P)‖ := by
          refine mul_le_mul ?_ (norm_ofAdjoinRange_le U _) (norm_nonneg _) zero_le_one
          rw [norm_ofBoundedSeries]
          exact supNorm_le_one_of_hasIntegralCoeffs (hG β)
      _ < 1 := by rw [one_mul]; exact hr β hβ
  have hleft : ‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 := by
    rw [hdec, ← norm_sum_coordMonomialAffine_lt_one_iff U e hli d]
    constructor
    · intro h
      have e2 : ∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) =
          (∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) + ∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)) +
            -(∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)) := by ring
      rw [e2]
      exact norm_add_lt_one h (by rw [norm_neg]; exact herr)
    · intro h
      exact norm_add_lt_one h herr
  have hred0 := reduction_zero U hred
  have hGbs : Gb = ∑ β ∈ S, monomial β (red (G.coeff β)) := by
    ext γ
    rw [coeff_sum, hGb]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hγ
    · rfl
    · rw [notMem_support_iff.1 hγ, hred0]
  have hT : ∀ β ∈ S, monomial β 1 - ∑ i, monomial (e i) (red (U.taylor (c β i))) ∈
      U.I.map (MvPolynomial.map φ₁) := by
    intro β hβ
    have := Ideal.mem_map_of_mem (MvPolynomial.map φ₁) (hc3 β hβ)
    rw [map_sub, map_sum, map_monomial, map_one] at this
    simp_rw [map_monomial] at this
    convert this using 4 with i
    rw [residue_of_norm_le_one (hc1 β hβ i), hφ]
  have hrd : ∀ i, red (d i) = ∑ β ∈ S, red (G.coeff β) * red (U.taylor (c β i)) := by
    intro i
    rw [hddef, reduction_sum U hred _ _ fun β hβ => hasIntegralCoeffs_mul U (hG β) (htay β hβ i)]
    exact Finset.sum_congr rfl fun β hβ => (hred _ _ (hG β) (htay β hβ i)).2.1
  have hid : Gb - ∑ i, monomial (e i) (red (d i)) = ∑ β ∈ S, C (red (G.coeff β)) *
      (monomial β 1 - ∑ i, monomial (e i) (red (U.taylor (c β i)))) := by
    simp only [mul_sub, Finset.mul_sum, C_mul_monomial, mul_one, Finset.sum_sub_distrib]
    rw [hGbs, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrd, map_sum]
  have hmem : Gb - ∑ i, monomial (e i) (red (d i)) ∈ U.I.map (MvPolynomial.map φ₁) := by
    rw [hid]
    exact Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ (hT β hβ)
  rw [hleft]
  constructor
  · intro h
    have h0 : ∀ i, red (d i) = 0 := fun i => ((hred _ _ (hdint i) (hdint i)).2.2).2 (h i)
    have := hmem
    simp only [h0, monomial_zero, Finset.sum_const_zero, sub_zero] at this
    exact this
  · intro h i
    have hs : ∑ i, monomial (e i) (red (d i)) ∈ U.I.map (MvPolynomial.map φ₁) := by
      have := Ideal.sub_mem _ h hmem
      rwa [sub_sub_cancel] at this
    have := coeffs_eq_zero_of_sum_monomial_mem_map (I := U.I) (φ := φ₁) e hli _ hs
    exact ((hred _ _ (hdint i) (hdint i)).2.2).1 (congrFun this i)

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end IntegralCoefficientReduction

section TaylorJacobian

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma formalPartialDeriv_C_add (k : Fin j) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (C c + f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_C, zero_add]

lemma jacobian_C_add (c : Fin j → P) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    jacobian (fun l => C (c l) + σ l) = Matrix.of fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (σ l) := by
  ext l k
  simp only [jacobian, Matrix.of_apply, formalPartialDeriv_C_add]

lemma formalPartialDeriv_X_matrix_eq_one : Matrix.of (fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
  classical
  ext l k
  rw [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Matrix.one_apply]
  by_cases h : l = k
  · subst h
    rw [pderiv_X_self, if_pos rfl]
  · rw [pderiv_X_of_ne h, if_neg h]
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma charP_coeffField : CharP U.K' p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (Subtype.ext (by simp))

lemma norm_constantCoeff_det_jacobian_taylor : ‖constantCoeff (jacobian fun l => (U.taylor (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det‖ = 1 := by
  simp_rw [U.taylor_baseCoords]
  rw [jacobian_C_add, formalPartialDeriv_X_matrix_eq_one, Matrix.det_one, map_one, norm_one]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end TaylorJacobian

section ResidueTransitionMatrix

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

theorem existsResidueTransitionMatrix_of_gaussFieldExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hGaussFieldExists : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) : ExistsResidueTransitionMatrix k p := by
  intro K P _ _ _ _ _ _ v η j U hv
  obtain ⟨Gf⟩ := hGaussFieldExists j P U.big
  have hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r := U.big.onto
  have := charP_coeffField U
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hu1 : ∀ i, ‖U.u i‖ ≤ 1 := fun i => (U.opb.2 (fun _ => 0) (fun _ => 0)).2 i
  set θ₁ : U.K' →+* Gf.E := (psiRestrict U Gf).comp U.taylor with hθ₁def
  have hθ₁ : ∀ a, ‖θ₁ a‖ = ‖a‖ := fun a => by
    simp only [θ₁, RingHom.comp_apply]; rw [norm_psiRestrict, supNorm_taylor]; rfl
  have hred : ∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
      residue (psiRestrict U Gf (c + c')) = residue (psiRestrict U Gf c) + residue (psiRestrict U Gf c') ∧
      residue (psiRestrict U Gf (c * c')) = residue (psiRestrict U Gf c) * residue (psiRestrict U Gf c') ∧
      (residue (psiRestrict U Gf c) = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1) := fun c c' hc hc' =>
    ⟨by rw [map_add, residue_add (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc) (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc')],
     by rw [map_mul, residue_mul (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc) (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc')],
     by rw [residue_eq_zero_iff (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc), norm_psiRestrict]⟩
  refine ⟨Desingularization.NonarchimedeanAnalysis.NormResidueField Gf.E, inferInstance, fun c => residue (psiRestrict U Gf c), residueMap θ₁ hθ₁, hred,
    fun a => by rw [residueMap_residue_valuationSubring]; rfl, ⟨fun i => residue (U.u i), isPBasis_residue U.opb, ?_, ?_⟩, ?_⟩
  · have := isPBasis_residue_of_norm_det_jacobian_eq_one Gf hbig (fun l => Subalgebra.inclusion (boundedSeries_le_boundedSubalgebra U Gf) (U.taylor (U.u l)))
      (fun l => hasIntegralCoeffs_taylor U (hu1 l)) (norm_constantCoeff_det_jacobian_taylor U)
    convert this using 2 with i
    rw [residueMap_residue θ₁ hθ₁ (hu1 i)]; rfl
  · intro h H σ hiso hact
    have hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖ := fun x => hiso.1 x
    set T := twistedTaylor U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 with hTdef
    set θ₂ : U.K' →+* Gf.E := (psiRestrict U Gf).comp T with hθ₂def
    have hθ₂ : ∀ a, ‖θ₂ a‖ = ‖a‖ := fun a => by
      simp only [θ₂, RingHom.comp_apply]; rw [norm_psiRestrict, hTdef, supNorm_twistedTaylor hact hh]; rfl
    refine ⟨residueMap θ₂ hθ₂, transitionMatrix hact hh, ?_, ?_, ?_, isLowerTriangular_transitionMatrix hact hh, hasIntegralCoeffs_transitionMatrix hact hh, transitionMatrix_diag hact hh,
      fun a => apply_ofAdjoinRange_coordAffine hact hh a⟩
    · have hTint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (T (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun l =>
        hasIntegralCoeffs_of_supNorm_le_one ((U.O_eq _).1 (T _).2) (by rw [hTdef, supNorm_twistedTaylor hact hh]; exact hu1 l)
      have hJ : ‖constantCoeff (Desingularization.LogResolution.AnalyticFrames.TwistedTaylor.jacobian fun l => (T (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det‖ = 1 := by
        have e : (fun l => (T (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun l => C ((h : P →+* P) (U.u l)) + σ l :=
          funext fun l => by rw [hTdef]; exact twistedTaylor_baseCoords l
        rw [e, jacobian_C_add]; exact hact.2.2.1.2
      have := isPBasis_residue_of_norm_det_jacobian_eq_one Gf hbig (fun l => Subalgebra.inclusion (boundedSeries_le_boundedSubalgebra U Gf) (T (U.u l))) hTint hJ
      convert this using 2 with i
      rw [residueMap_residue θ₂ hθ₂ (hu1 i)]; rfl
    · intro a c hc
      rw [apply_ofBoundedSeries_taylor hact hh] at hc
      have hc' := ofBoundedSeries_injective U hc
      rw [residueMap_residue_valuationSubring, hc']
      rfl
    · intro a
      exact ⟨T a, (apply_ofBoundedSeries_taylor hact hh a).symm, supNorm_twistedTaylor hact hh a⟩
  · intro G hG Gb hGb
    exact norm_eval₂_frame_lt_one_iff_mem_map U (red := fun c => residue (psiRestrict U Gf c)) hred (residueMap θ₁ hθ₁)
      (fun a => by rw [residueMap_residue_valuationSubring]; rfl) G hG Gb hGb

end Desingularization.LogResolution.AnalyticFrames

end ResidueTransitionMatrix
