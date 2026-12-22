module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLaw

@[expose] public section

section SplitVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'')

noncomputable def leftExponent (m : ι'' →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain (e ∘ Sum.inl) m ((e.injective.comp Sum.inl_injective).injOn)

noncomputable def rightExponent (m : ι'' →₀ ℕ) : ι' →₀ ℕ :=
  Finsupp.comapDomain (e ∘ Sum.inr) m ((e.injective.comp Sum.inr_injective).injOn)

noncomputable def joinExponents (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) : ι'' →₀ ℕ := Finsupp.equivMapDomain e (Finsupp.sumElim d d')

theorem leftExponent_apply (m : ι'' →₀ ℕ) (a : ι) : leftExponent e m a = m (e (Sum.inl a)) := by
  unfold leftExponent; rw [Finsupp.comapDomain_apply]; rfl

theorem rightExponent_apply (m : ι'' →₀ ℕ) (a : ι') : rightExponent e m a = m (e (Sum.inr a)) := by
  unfold rightExponent; rw [Finsupp.comapDomain_apply]; rfl

theorem joinExponents_apply (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) (b : ι'') : joinExponents e d d' b = Sum.elim d d' (e.symm b) := by
  unfold joinExponents; rw [Finsupp.equivMapDomain_apply, Finsupp.sumElim_apply]

theorem joinExponents_leftExponent_rightExponent (m : ι'' →₀ ℕ) : joinExponents e (leftExponent e m) (rightExponent e m) = m := by
  ext b; rw [joinExponents_apply]; obtain ⟨s, rfl⟩ := e.surjective b; rw [e.symm_apply_apply]
  cases s with
  | inl a => exact leftExponent_apply e m a
  | inr a => exact rightExponent_apply e m a

theorem leftExponent_joinExponents (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) : leftExponent e (joinExponents e d d') = d := by
  ext a; rw [leftExponent_apply, joinExponents_apply, e.symm_apply_apply]; rfl

theorem rightExponent_joinExponents (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) : rightExponent e (joinExponents e d d') = d' := by
  ext a; rw [rightExponent_apply, joinExponents_apply, e.symm_apply_apply]; rfl

theorem leftExponent_add (m m' : ι'' →₀ ℕ) : leftExponent e (m + m') = leftExponent e m + leftExponent e m' := by
  ext a; simp [leftExponent_apply]

theorem rightExponent_add (m m' : ι'' →₀ ℕ) : rightExponent e (m + m') = rightExponent e m + rightExponent e m' := by
  ext a; simp [rightExponent_apply]

theorem leftExponent_zero : leftExponent e (0 : ι'' →₀ ℕ) = 0 := by ext a; simp [leftExponent_apply]

theorem rightExponent_zero : rightExponent e (0 : ι'' →₀ ℕ) = 0 := by ext a; simp [rightExponent_apply]

theorem leftExponent_single_inl (a : ι) (n : ℕ) : leftExponent e (Finsupp.single (e (Sum.inl a)) n) = Finsupp.single a n := by
  classical
  ext x; simp [leftExponent_apply, Finsupp.single_apply]

theorem rightExponent_single_inl (a : ι) (n : ℕ) : rightExponent e (Finsupp.single (e (Sum.inl a)) n) = 0 := by
  classical
  ext x; simp [rightExponent_apply, Finsupp.single_apply]

theorem leftExponent_single_inr (a : ι') (n : ℕ) : leftExponent e (Finsupp.single (e (Sum.inr a)) n) = 0 := by
  classical
  ext x; simp [leftExponent_apply, Finsupp.single_apply]

theorem rightExponent_single_inr (a : ι') (n : ℕ) : rightExponent e (Finsupp.single (e (Sum.inr a)) n) = Finsupp.single a n := by
  classical
  ext x; simp [rightExponent_apply, Finsupp.single_apply]

theorem radiusPow_eq_mul_leftExponent_rightExponent (c : ι'' → ℝ) (m : ι'' →₀ ℕ) :
    radiusPow c m = radiusPow (fun a => c (e (Sum.inl a))) (leftExponent e m) * radiusPow (fun a => c (e (Sum.inr a))) (rightExponent e m) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [leftExponent_zero, rightExponent_zero, radiusPow_zero, radiusPow_zero, radiusPow_zero, mul_one]
  | add f g hf hg => rw [radiusPow_add, leftExponent_add, rightExponent_add, radiusPow_add, radiusPow_add, hf, hg]; ring
  | single b n =>
    obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a => rw [leftExponent_single_inl, rightExponent_single_inl, radiusPow_single, radiusPow_single, radiusPow_zero, mul_one]
    | inr a => rw [leftExponent_single_inr, rightExponent_single_inr, radiusPow_single, radiusPow_single, radiusPow_zero, one_mul]

variable (K : Type u) [Field K]

noncomputable def splitVarsRingHom : MvPolynomial ι'' K →+* MvPolynomial ι' (MvPolynomial ι K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun b => Sum.elim (fun a => MvPolynomial.C (MvPolynomial.X a)) MvPolynomial.X (e.symm b))

theorem splitVarsRingHom_monomial_one (m : ι'' →₀ ℕ) :
    splitVarsRingHom e K (MvPolynomial.monomial m 1) = MvPolynomial.monomial (rightExponent e m) (MvPolynomial.monomial (leftExponent e m) 1) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [leftExponent_zero, rightExponent_zero]; simp
  | add f g hf hg =>
    have h1 : (MvPolynomial.monomial (f + g) (1 : K)) = MvPolynomial.monomial f 1 * MvPolynomial.monomial g 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [h1, map_mul, hf, hg, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, leftExponent_add, rightExponent_add]
  | single b n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a =>
      rw [leftExponent_single_inl, rightExponent_single_inl, ← MvPolynomial.X_pow_eq_monomial]
      simp [splitVarsRingHom]
    | inr a =>
      rw [leftExponent_single_inr, rightExponent_single_inr, ← MvPolynomial.C_apply, map_one, ← MvPolynomial.X_pow_eq_monomial]
      simp [splitVarsRingHom]

theorem splitVarsRingHom_monomial (m : ι'' →₀ ℕ) (r : K) :
    splitVarsRingHom e K (MvPolynomial.monomial m r) = MvPolynomial.monomial (rightExponent e m) (MvPolynomial.monomial (leftExponent e m) r) := by
  have h1 : MvPolynomial.monomial m r = MvPolynomial.C r * MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, map_mul, splitVarsRingHom_monomial_one]
  simp only [splitVarsRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
  rw [MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]

theorem coeff_coeff_splitVarsRingHom (P : MvPolynomial ι'' K) (d : ι →₀ ℕ) (d' : ι' →₀ ℕ) :
    AddMonoidAlgebra.coeff (AddMonoidAlgebra.coeff (splitVarsRingHom e K P) d') d = AddMonoidAlgebra.coeff P (joinExponents e d d') := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have key : (m = joinExponents e d d') ↔ (leftExponent e m = d ∧ rightExponent e m = d') :=
      ⟨by rintro rfl; exact ⟨leftExponent_joinExponents e d d', rightExponent_joinExponents e d d'⟩, by rintro ⟨rfl, rfl⟩; exact (joinExponents_leftExponent_rightExponent e m).symm⟩
    rw [splitVarsRingHom_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h2 : rightExponent e m = d'
    · rw [if_pos h2, MvPolynomial.coeff_monomial]
      by_cases h1 : leftExponent e m = d
      · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
      · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
    · rw [if_neg h2, MvPolynomial.coeff_zero, Finsupp.zero_apply, if_neg (fun h => h2 (key.1 h).2)]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]

theorem splitVarsRingHom_injective : Function.Injective (splitVarsRingHom e K) := by
  rw [injective_iff_map_eq_zero]
  intro P hP; ext m
  have := coeff_coeff_splitVarsRingHom e K P (leftExponent e m) (rightExponent e m)
  rw [hP, MvPolynomial.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_zero, joinExponents_leftExponent_rightExponent] at this
  rw [MvPolynomial.coeff_zero]; exact this.symm

theorem splitVarsRingHom_rename_inl (Q : MvPolynomial ι K) : splitVarsRingHom e K (MvPolynomial.rename (e ∘ Sum.inl) Q) = MvPolynomial.C Q := by
  have : (splitVarsRingHom e K).comp (MvPolynomial.rename (e ∘ Sum.inl)).toRingHom = MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [splitVarsRingHom]
    · intro a; simp [splitVarsRingHom]
  exact congrArg (fun g => g Q) this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end SplitVariables

section EvalSplitRingHom

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem algebraicIndependent_of_eval₂Hom_injective {ι : Type} (j : K →ₐ[k] K') (w : ι → K')
    (hinj : Function.Injective (MvPolynomial.eval₂Hom (j : K →+* K') w)) : AlgebraicIndependent j.fieldRange w := by
  let g : K →+* j.fieldRange :=
    { toFun := fun f => ⟨j f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j a b)
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun a b => Subtype.ext (map_add j a b) }
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact ⟨x, rfl⟩
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨p₀, rfl⟩ := MvPolynomial.map_surjective g hg p
  have : MvPolynomial.eval₂Hom (j : K →+* K') w p₀ = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hp
    exact hp
  rw [(injective_iff_map_eq_zero _).1 hinj p₀ this, map_zero]

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') (i : K →ₐ[k] K') (i' : K' →ₐ[k] K'') (v : ι → K') (v' : ι' → K'')
  (v'' : ι'' → K'')

noncomputable def evalSplitRingHom : MvPolynomial ι'' K →+* MvPolynomial ι' K' := (MvPolynomial.map (evalAt i v)).comp (splitVarsRingHom e K)

theorem coeff_evalSplitRingHom (P : MvPolynomial ι'' K) (d' : ι' →₀ ℕ) :
    AddMonoidAlgebra.coeff (evalSplitRingHom e i v P) d' = evalAt i v (AddMonoidAlgebra.coeff (splitVarsRingHom e K P) d') :=
  MvPolynomial.coeff_map _ _ _

theorem evalSplitRingHom_rename_inl (Q : MvPolynomial ι K) : evalSplitRingHom e i v (MvPolynomial.rename (e ∘ Sum.inl) Q) = MvPolynomial.C (evalAt i v Q) := by
  simp only [evalSplitRingHom, RingHom.comp_apply, splitVarsRingHom_rename_inl, MvPolynomial.map_C]

theorem evalSplitRingHom_X_inr (a : ι') : evalSplitRingHom e i v (MvPolynomial.X (e (Sum.inr a))) = MvPolynomial.X a := by
  simp [evalSplitRingHom, splitVarsRingHom]

variable {i' v' v''}

theorem eval₂Hom_comp_eq_comp_evalSplitRingHom (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a)) (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a) :
    MvPolynomial.eval₂Hom ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v'' =
      (MvPolynomial.eval₂Hom (i' : K' →+* K'') v').comp (evalSplitRingHom e i v) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalSplitRingHom, splitVarsRingHom]
  · intro b
    obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a => simp [evalSplitRingHom, splitVarsRingHom, hv1]
    | inr a => simp [evalSplitRingHom, splitVarsRingHom, hv2]

theorem eval₂_comp_eq_eval₂_evalSplitRingHom (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a)) (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a)
    (P : MvPolynomial ι'' K) :
    MvPolynomial.eval₂ ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v'' P =
      MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v P) :=
  congrArg (fun g => g P) (eval₂Hom_comp_eq_comp_evalSplitRingHom e i v hv1 hv2)

variable {S : Subalgebra k K}

theorem coeffsIn_coeff_splitVarsRingHom {P : MvPolynomial ι'' K} (hP : CoeffsIn S P) (d' : ι' →₀ ℕ) :
    CoeffsIn S (AddMonoidAlgebra.coeff (splitVarsRingHom e K P) d') := fun d => by
  rw [coeff_coeff_splitVarsRingHom]
  exact hP _

theorem coeffsIn_rename_inl {Q : MvPolynomial ι K} (hQ : CoeffsIn S Q) : CoeffsIn S (MvPolynomial.rename (e ∘ Sum.inl) Q) := fun m => by
  classical
  rw [← joinExponents_leftExponent_rightExponent e m, ← coeff_coeff_splitVarsRingHom, splitVarsRingHom_rename_inl, MvPolynomial.coeff_C]
  split_ifs
  · exact hQ _
  · exact S.zero_mem

theorem coeffsIn_evalSplitRingHom_and_gaussNorm_eq {c : ι'' → ℝ} (hc : ∀ b, 0 ≤ c b) {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hG1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') {P : MvPolynomial ι'' K} (hP : CoeffsIn η.R P) :
    CoeffsIn η'.R (evalSplitRingHom e i v P) ∧ gaussNorm (fun a => c (e (Sum.inr a))) η' (evalSplitRingHom e i v P) = gaussNorm c η P := by
  have hQ : ∀ d', CoeffsIn η.R (AddMonoidAlgebra.coeff (splitVarsRingHom e K P) d') := fun d' => coeffsIn_coeff_splitVarsRingHom e hP d'
  have hval : ∀ d', AddMonoidAlgebra.coeff (evalSplitRingHom e i v P) d' ∈ η'.R ∧ η'.v (AddMonoidAlgebra.coeff (evalSplitRingHom e i v P) d') =
      gaussNorm (fun a => c (e (Sum.inl a))) η (AddMonoidAlgebra.coeff (splitVarsRingHom e K P) d') := fun d' => by
    rw [coeff_evalSplitRingHom]
    exact toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG1 (hQ d')
  refine ⟨fun d' => (hval d').1, le_antisymm ?_ ?_⟩
  · refine (gaussNorm_le_iff _ η' _).2 ⟨gaussNorm_nonneg c η P, fun d' => ?_⟩
    rw [(hval d').2]
    obtain ⟨d, hd⟩ := exists_gaussNorm_eq_coeff (fun a => c (e (Sum.inl a))) η (fun a => hc _) (AddMonoidAlgebra.coeff (splitVarsRingHom e K P) d')
    rw [hd, coeff_coeff_splitVarsRingHom, mul_assoc]
    have := le_gaussNorm c η P (joinExponents e d d')
    rwa [radiusPow_eq_mul_leftExponent_rightExponent e c (joinExponents e d d'), leftExponent_joinExponents, rightExponent_joinExponents] at this
  · refine (gaussNorm_le_iff c η P).2 ⟨gaussNorm_nonneg _ η' _, fun m => ?_⟩
    have h := coeff_coeff_splitVarsRingHom e K P (leftExponent e m) (rightExponent e m)
    rw [joinExponents_leftExponent_rightExponent] at h
    rw [radiusPow_eq_mul_leftExponent_rightExponent e c m, ← h, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (le_gaussNorm _ η _ (leftExponent e m)) (radiusPow_nonneg _ (fun a => hc _) _)) ?_
    rw [← (hval (rightExponent e m)).2]
    exact le_gaussNorm _ η' _ (rightExponent e m)

theorem isPureTranscendentalBy_comp (hV : IsPureTranscendentalBy i v) (hV' : IsPureTranscendentalBy i' v') (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a) : IsPureTranscendentalBy (i'.comp i) v'' := by
  refine ⟨algebraicIndependent_of_eval₂Hom_injective _ _ ?_, ?_⟩
  · rw [eval₂Hom_comp_eq_comp_evalSplitRingHom e i v hv1 hv2]
    exact (eval₂Hom_injective_of_isPureTranscendentalBy i' v' hV').comp ((MvPolynomial.map_injective _ (eval₂Hom_injective_of_isPureTranscendentalBy i v hV)).comp (splitVarsRingHom_injective e K))
  · rw [eq_top_iff]
    have h1 : ∀ y : K', i' y ∈ IntermediateField.adjoin k (Set.range (i'.comp i) ∪ Set.range v'') := by
      intro y
      have hy : y ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
        rw [hV.2]
        trivial
      have : i' y ∈ (IntermediateField.adjoin k (Set.range i ∪ Set.range v)).map i' :=
        (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin_le_iff.2 ?_ this
      rintro _ ⟨z, (⟨f, rfl⟩ | ⟨a, rfl⟩), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨f, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨e (Sum.inl a), hv1 a⟩)
    rw [← hV'.2]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (⟨y, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 y
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨e (Sum.inr a), hv2 a⟩)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end EvalSplitRingHom

section GaussExtensionComp

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem isUnitIn_mul {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') {i : K →ₐ[k] K'} {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''}
  {v'' : ι'' → K''} {c : ι'' → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'} {η'' : SeminormPoint k K''}

theorem isGaussExtension_comp (hc : ∀ b, 0 ≤ c b) (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a)
    (G1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') (G2 : IsGaussExtension i' v' (fun a => c (e (Sum.inr a))) η' η'') :
    IsGaussExtension (i'.comp i) v'' c η η'' := by
  have hi1 : ∀ f, f ∈ η.R ↔ i f ∈ η'.R := fun f => by rw [G1.1.1]; rfl
  have hi2 : ∀ y, y ∈ η'.R ↔ i' y ∈ η''.R := fun y => by rw [G2.1.1]; rfl
  have hA13 : ∀ y ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v),
      i' y ∈ Algebra.adjoin k ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') := by
    intro y hy
    have : i' y ∈ (Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v)).map i' :=
      Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
    rw [← Algebra.adjoin_image] at this
    refine Algebra.adjoin_mono ?_ this
    rintro _ ⟨z, (⟨f, hf, rfl⟩ | ⟨a, rfl⟩), rfl⟩
    · exact Or.inl ⟨f, hf, rfl⟩
    · exact Or.inr ⟨e (Sum.inl a), hv1 a⟩
  have hU : ∀ β, IsUnitIn η'.R β → IsUnitIn η''.R (i' β) := fun β hβ =>
    ⟨(hi2 β).1 hβ.1, (map_ne_zero i').2 hβ.2.1, by rw [← map_inv₀]; exact (hi2 _).1 hβ.2.2⟩
  have claim : ∀ x ∈ Algebra.adjoin k (i' '' (η'.R : Set K') ∪ Set.range v'),
      ∃ β ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), IsUnitIn η'.R β ∧
        x * i' β ∈ Algebra.adjoin k ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨α, hα, β, hβ, hu, rfl⟩ := G1.2.1.2 y hy
        refine ⟨β, hβ, hu, ?_⟩
        rw [map_div₀, div_mul_cancel₀ _ ((map_ne_zero i').2 hu.2.1)]
        exact hA13 α hα
      · refine ⟨1, Subalgebra.one_mem _, isUnitIn_one, ?_⟩
        rw [map_one, mul_one, ← hv2]
        exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
    | algebraMap r =>
      refine ⟨1, Subalgebra.one_mem _, isUnitIn_one, ?_⟩
      rw [map_one, mul_one]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      obtain ⟨βx, hβx, hux, hx⟩ := hx
      obtain ⟨βy, hβy, huy, hy⟩ := hy
      refine ⟨βx * βy, Subalgebra.mul_mem _ hβx hβy, isUnitIn_mul hux huy, ?_⟩
      have : (x + y) * i' (βx * βy) = x * i' βx * i' βy + y * i' βy * i' βx := by
        rw [map_mul]; ring
      rw [this]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx (hA13 _ hβy))
        (Subalgebra.mul_mem _ hy (hA13 _ hβx))
    | mul x y _ _ hx hy =>
      obtain ⟨βx, hβx, hux, hx⟩ := hx
      obtain ⟨βy, hβy, huy, hy⟩ := hy
      refine ⟨βx * βy, Subalgebra.mul_mem _ hβx hβy, isUnitIn_mul hux huy, ?_⟩
      have : x * y * i' (βx * βy) = (x * i' βx) * (y * i' βy) := by
        rw [map_mul]; ring
      rw [this]
      exact Subalgebra.mul_mem _ hx hy
  have hA3 : Algebra.adjoin k ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') ≤ η''.R := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
    · exact (hi2 _).1 ((hi1 f).1 hf)
    · obtain ⟨s, rfl⟩ := e.surjective b
      cases s with
      | inl a =>
        rw [hv1]
        exact (hi2 _).1 (G1.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
      | inr a =>
        rw [hv2]
        exact G2.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  refine ⟨⟨?_, ?_⟩, ⟨hA3, fun x hx => ?_⟩, fun b => ?_, fun P hP d => ?_⟩
  · ext f; rw [Subalgebra.mem_comap, hi1, hi2]; rfl
  · intro f; rw [G1.1.2, G2.1.2]; rfl
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := G2.2.1.2 x hx
    obtain ⟨βa, hβa, hua, hax⟩ := claim a ha
    obtain ⟨βb, hβb, hub, hbx⟩ := claim b hb
    have hna := (map_ne_zero i').2 hua.2.1
    have hnb := (map_ne_zero i').2 hub.2.1
    refine ⟨a * i' βa * i' βb, Subalgebra.mul_mem _ hax (hA13 _ hβb), b * i' βa * i' βb, ?_, ?_, ?_⟩
    · have : b * i' βa * i' βb = b * i' βb * i' βa := by ring
      rw [this]
      exact Subalgebra.mul_mem _ hbx (hA13 _ hβa)
    · exact isUnitIn_mul (isUnitIn_mul hu (hU _ hua)) (hU _ hub)
    · rw [mul_div_mul_right _ _ hnb, mul_div_mul_right _ _ hna]
  · obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a => rw [hv1, ← G2.1.2, G1.2.2.1]
    | inr a => rw [hv2, G2.2.2.1]
  · have hGN := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hP
    rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2 P, (toFun_eval₂_eq_gaussNorm_of_isGaussExtension G2 hGN.1).2, hGN.2]
    exact le_gaussNorm c η P d

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end GaussExtensionComp

section EvalSplitUnitFactor

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') {i : K →ₐ[k] K'} {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''}
  {v'' : ι'' → K''} {c : ι'' → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'} {η'' : SeminormPoint k K''}

theorem exists_evalSplitRingHom_eq_mul_unit (G1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') (R : MvPolynomial ι' K') (hR : CoeffsIn η'.R R) :
    ∃ Qb : MvPolynomial ι K, CoeffsIn η.R Qb ∧ IsUnitIn η'.R (evalAt i v Qb) ∧
      ∃ P : MvPolynomial ι'' K, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = R * MvPolynomial.C (evalAt i v Qb) := by
  have im_mul : ∀ {y z : MvPolynomial ι' K'}, (∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = y) →
      (∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = z) → ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = y * z := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, coeffsIn_mul hP hQ, map_mul _ _ _⟩
  have im_C : ∀ Q, CoeffsIn η.R Q → ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = MvPolynomial.C (evalAt i v Q) :=
    fun Q hQ => ⟨_, coeffsIn_rename_inl e hQ, evalSplitRingHom_rename_inl e i v Q⟩
  have im_X : ∀ a, ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = MvPolynomial.X a :=
    fun a => ⟨_, coeffsIn_X _, evalSplitRingHom_X_inr e i v a⟩
  have im_pow : ∀ (y : MvPolynomial ι' K') (n : ℕ), (∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = y) →
      ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = y ^ n := by
    intro y n hy
    induction n with
    | zero => exact ⟨1, coeffsIn_one, by rw [map_one, pow_zero]⟩
    | succ n ih =>
      rw [pow_succ]
      exact im_mul ih hy
  have im_prod : ∀ (s : Finset ι') (f : ι' → MvPolynomial ι' K'),
      (∀ a ∈ s, ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = f a) →
      ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = ∏ a ∈ s, f a := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, coeffsIn_one, by rw [map_one, Finset.prod_empty]⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact im_mul (hf a (Finset.mem_insert_self a s))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have im_mono : ∀ (d' : ι' →₀ ℕ) (Q : MvPolynomial ι K), CoeffsIn η.R Q →
      ∃ P, CoeffsIn η.R P ∧ evalSplitRingHom e i v P = MvPolynomial.monomial d' (evalAt i v Q) := by
    intro d' Q hQ
    rw [MvPolynomial.monomial_eq]
    exact im_mul (im_C Q hQ) (im_prod _ _ fun a _ => im_pow _ _ (im_X a))
  have mC : ∀ (x : ι' →₀ ℕ) (a b : K'), MvPolynomial.monomial x a * MvPolynomial.C b =
      MvPolynomial.monomial x (a * b) := fun x a b => by
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
  have key : ∀ s : Finset (ι' →₀ ℕ), ∃ Qb, CoeffsIn η.R Qb ∧ IsUnitIn η'.R (evalAt i v Qb) ∧ ∃ P, CoeffsIn η.R P ∧
      evalSplitRingHom e i v P = (∑ x ∈ s, MvPolynomial.monomial x (R.coeff x)) * MvPolynomial.C (evalAt i v Qb) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, coeffsIn_one, by rw [map_one]; exact isUnitIn_one, 0, fun _ => ?_, by simp⟩
      rw [MvPolynomial.coeff_zero]
      exact η.R.zero_mem
    | insert x s hx ih =>
      obtain ⟨Qb, hQb, hub, P, hP, hPe⟩ := ih
      obtain ⟨α, hα, β, hβ, hu, hr⟩ := G1.2.1.2 _ (hR x)
      obtain ⟨Qα, hQα, hQα'⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hα
      obtain ⟨Q0, hQ0, hQ0'⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hβ
      replace hQα' : evalAt i v Qα = α := hQα'
      replace hQ0' : evalAt i v Q0 = β := hQ0'
      subst hQα' hQ0'
      refine ⟨Qb * Q0, coeffsIn_mul hQb hQ0, by rw [map_mul]; exact isUnitIn_mul hub hu, ?_⟩
      have h0 : evalAt i v Q0 ≠ 0 := hu.2.1
      have hs : evalAt i v Qα / evalAt i v Q0 * (evalAt i v Qb * evalAt i v Q0) = evalAt i v Qα * evalAt i v Qb := by
        field_simp
      have eq : (∑ y ∈ insert x s, MvPolynomial.monomial y (R.coeff y)) *
          MvPolynomial.C (evalAt i v (Qb * Q0)) =
          MvPolynomial.monomial x (evalAt i v (Qα * Qb)) + evalSplitRingHom e i v P * MvPolynomial.C (evalAt i v Q0) := by
        rw [Finset.sum_insert hx, add_mul, map_mul (evalAt i v) Qb Q0, map_mul (evalAt i v) Qα Qb, mC, hr, hs,
          hPe, map_mul MvPolynomial.C (evalAt i v Qb) (evalAt i v Q0), mul_assoc]
      rw [eq]
      obtain ⟨P1, hP1, e1⟩ := im_mono x _ (coeffsIn_mul hQα hQb)
      obtain ⟨P2, hP2, e2⟩ := im_C Q0 hQ0
      exact ⟨P1 + P * P2, coeffsIn_add hP1 (coeffsIn_mul hP hP2), by rw [map_add, map_mul, e1, e2]⟩
  obtain ⟨Qb, hQb, hub, P, hP, hPe⟩ := key R.support
  exact ⟨Qb, hQb, hub, P, hP, by rw [hPe, ← MvPolynomial.as_sum]⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end EvalSplitUnitFactor

section GaussExtensionOfComp

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') {i : K →ₐ[k] K'} {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''}
  {v'' : ι'' → K''} {c : ι'' → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'} {η'' : SeminormPoint k K''}

theorem isGaussExtension_of_comp (hc : ∀ b, 0 ≤ c b) (hV' : IsPureTranscendentalBy i' v') (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a)
    (G1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') (G3 : IsGaussExtension (i'.comp i) v'' c η η'') :
    IsGaussExtension i' v' (fun a => c (e (Sum.inr a))) η' η'' := by
  have hA1 : ∀ y ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), i' y ∈ η''.R ∧ η''.v (i' y) = η'.v y := by
    intro y hy
    obtain ⟨Q, hQ, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hy
    have hQr := coeffsIn_rename_inl e hQ
    have e1 : i' (MvPolynomial.eval₂ (i : K →+* K') v Q) = MvPolynomial.eval₂ ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v''
        (MvPolynomial.rename (e ∘ Sum.inl) Q) := by
      rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2, evalSplitRingHom_rename_inl, MvPolynomial.eval₂_C] <;> rfl
    have hGN := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hQr
    rw [e1]
    refine ⟨(toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hQr).1, ?_⟩
    rw [(toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hQr).2, ← hGN.2, evalSplitRingHom_rename_inl, gaussNorm_C] <;> rfl
  have hR : η'.R = η''.R.comap i' := by
    ext y; rw [Subalgebra.mem_comap]; constructor
    · intro hy
      obtain ⟨α, hα, β, hβ, hu, rfl⟩ := G1.2.1.2 y hy
      have h1 := hA1 α hα
      have h2 := hA1 β hβ
      have hu2 : IsUnitIn η''.R (i' β) := isUnitIn_of_toFun_ne_zero η'' h2.1 (by rw [h2.2]; exact toFun_ne_zero_of_isUnitIn η' hu)
      rw [map_div₀, div_eq_mul_inv]; exact η''.R.mul_mem h1.1 hu2.2.2
    · intro hy
      obtain ⟨a, ha, b, hb, hu, hab⟩ := G3.2.1.2 _ hy
      obtain ⟨Pa, hPa, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin (i'.comp i) v'' ha
      obtain ⟨Pb, hPb, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin (i'.comp i) v'' hb
      have hbne : MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v Pb) ≠ 0 := by
        rw [← eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2]; exact hu.2.1
      rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2, eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2] at hab
      have h1 : MvPolynomial.eval₂Hom (i' : K' →+* K'') v' (MvPolynomial.C y * evalSplitRingHom e i v Pb) =
          MvPolynomial.eval₂Hom (i' : K' →+* K'') v' (evalSplitRingHom e i v Pa) := by
        rw [map_mul, MvPolynomial.eval₂Hom_C]
        show i' y * MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v Pb) = MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v Pa)
        rw [hab, div_mul_cancel₀ _ hbne]
      have h2 := eval₂Hom_injective_of_isPureTranscendentalBy i' v' hV' h1
      have hGNb := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hPb
      have hGNa := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hPa
      have hgb : gaussNorm (fun a => c (e (Sum.inr a))) η' (evalSplitRingHom e i v Pb) ≠ 0 := by
        rw [hGNb.2, ← (toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hPb).2]; exact toFun_ne_zero_of_isUnitIn η'' hu
      obtain ⟨d', hd'⟩ := exists_gaussNorm_eq_coeff _ η' (fun a => hc _) (evalSplitRingHom e i v Pb)
      have hqd : η'.v (AddMonoidAlgebra.coeff (evalSplitRingHom e i v Pb) d') ≠ 0 := by
        intro h0; apply hgb; rw [hd', h0, zero_mul]
      have hq := isUnitIn_of_toFun_ne_zero η' (hGNb.1 d') hqd
      have h3 : y * AddMonoidAlgebra.coeff (evalSplitRingHom e i v Pb) d' = AddMonoidAlgebra.coeff (evalSplitRingHom e i v Pa) d' := by
        rw [← h2, MvPolynomial.coeff_C_mul]
      have : y = AddMonoidAlgebra.coeff (evalSplitRingHom e i v Pa) d' * (AddMonoidAlgebra.coeff (evalSplitRingHom e i v Pb) d')⁻¹ := by
        rw [← h3, mul_inv_cancel_right₀ hq.2.1]
      rw [this]; exact η'.R.mul_mem (hGNa.1 d') hq.2.2
  have hv : ∀ y, η'.v y = η''.v (i' y) := by
    intro y
    by_cases hy : y ∈ η'.R
    · have hy2 : i' y ∈ η''.R := by rw [hR] at hy; exact hy
      obtain ⟨α, hα, β, hβ, hu, rfl⟩ := G1.2.1.2 y hy
      have h1 := hA1 α hα
      have h2 := hA1 β hβ
      have e1 : η'.v (α / β) * η'.v β = η'.v α := by rw [← η'.mul _ hy _ hu.1, div_mul_cancel₀ _ hu.2.1]
      have e2 : η''.v (i' (α / β)) * η''.v (i' β) = η''.v (i' α) := by
        rw [← η''.mul _ hy2 _ h2.1, ← map_mul, div_mul_cancel₀ _ hu.2.1]
      rw [h2.2, h1.2] at e2
      exact mul_right_cancel₀ (toFun_ne_zero_of_isUnitIn η' hu) (e1.trans e2.symm)
    · have hy2 : i' y ∉ η''.R := fun h => hy (by rw [hR]; exact h)
      rw [η'.junk y hy, η''.junk _ hy2]
  have hA2 : Algebra.adjoin k (i' '' (η'.R : Set K') ∪ Set.range v') ≤ η''.R := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨y, hy, rfl⟩ | ⟨a, rfl⟩)
    · have hy' : y ∈ η'.R := hy
      rw [hR] at hy'; exact hy'
    · rw [← hv2]; exact G3.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
  have hA32 : Algebra.adjoin k ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') ≤
      Algebra.adjoin k (i' '' (η'.R : Set K') ∪ Set.range v') := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
    · have : i f ∈ η'.R := by rw [G1.1.1] at hf; exact hf
      exact Algebra.subset_adjoin (Or.inl ⟨i f, this, rfl⟩)
    · obtain ⟨s, rfl⟩ := e.surjective b
      cases s with
      | inl a =>
        rw [hv1]
        exact Algebra.subset_adjoin (Or.inl ⟨v a, G1.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)), rfl⟩)
      | inr a => rw [hv2]; exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  refine ⟨⟨hR, hv⟩, ⟨hA2, fun x hx => ?_⟩, fun a => ?_, fun R hRc d' => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := G3.2.1.2 x hx
    exact ⟨a, hA32 ha, b, hA32 hb, hu, rfl⟩
  · show η''.v (v' a) = c (e (Sum.inr a)); rw [← hv2]; exact G3.2.2.1 _
  · obtain ⟨Qb, hQb, hub, P, hP, hPe⟩ := exists_evalSplitRingHom_eq_mul_unit e G1 R hRc
    have hGN := coeffsIn_evalSplitRingHom_and_gaussNorm_eq e i v hc G1 hP
    have hβ := hA1 (evalAt i v Qb) (eval₂_mem_adjoin_of_coeffsIn i v hQb)
    have hRm : MvPolynomial.eval₂ (i' : K' →+* K'') v' R ∈ η''.R := hA2 (eval₂_mem_adjoin_of_coeffsIn i' v' hRc)
    have key : η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R) * η'.v (evalAt i v Qb) =
        gaussNorm (fun a => c (e (Sum.inr a))) η' (R * MvPolynomial.C (evalAt i v Qb)) := by
      calc η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R) * η'.v (evalAt i v Qb)
          = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R) * η''.v (i' (evalAt i v Qb)) := by rw [hβ.2]
        _ = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' R * i' (evalAt i v Qb)) := (η''.mul _ hRm _ hβ.1).symm
        _ = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' (R * MvPolynomial.C (evalAt i v Qb))) := by
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] <;> rfl
        _ = η''.v (MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v P)) := by rw [hPe]
        _ = η''.v (MvPolynomial.eval₂ ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v'' P) := by
          rw [eval₂_comp_eq_eval₂_evalSplitRingHom e i v hv1 hv2 P]
        _ = gaussNorm c η P := (toFun_eval₂_eq_gaussNorm_of_isGaussExtension G3 hP).2
        _ = gaussNorm (fun a => c (e (Sum.inr a))) η' (evalSplitRingHom e i v P) := hGN.2.symm
        _ = gaussNorm (fun a => c (e (Sum.inr a))) η' (R * MvPolynomial.C (evalAt i v Qb)) := by rw [hPe]
    have hle := le_gaussNorm (fun a => c (e (Sum.inr a))) η' (R * MvPolynomial.C (evalAt i v Qb)) d'
    rw [← key, mul_comm R, MvPolynomial.coeff_C_mul, mul_comm (evalAt i v Qb), η'.mul _ (hRc d') _ hub.1,
      mul_right_comm] at hle
    have hpos : 0 < η'.v (evalAt i v Qb) := lt_of_le_of_ne (η'.nonneg _) (Ne.symm (toFun_ne_zero_of_isUnitIn η' hub))
    exact le_of_mul_le_mul_right hle hpos

theorem isPureTranscendentalBy_comp_and_isGaussExtension_comp_iff (hV : IsPureTranscendentalBy i v) (hV' : IsPureTranscendentalBy i' v') (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a) (hc : ∀ a, 0 < c a) : IsPureTranscendentalBy (i'.comp i) v'' ∧
    (IsGaussExtension i v (fun a => c (e (.inl a))) η η' →
      (IsGaussExtension i' v' (fun a => c (e (.inr a))) η' η'' ↔ IsGaussExtension (i'.comp i) v'' c η η'')) :=
  ⟨isPureTranscendentalBy_comp e i v hV hV' hv1 hv2, fun G1 => ⟨fun G2 => isGaussExtension_comp e (fun b => (hc b).le) hv1 hv2 G1 G2,
    fun G3 => isGaussExtension_of_comp e (fun b => (hc b).le) hV' hv1 hv2 G1 G3⟩⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end GaussExtensionOfComp

section GaussExtensionProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussExtensionProperties_of_gaussBoundRules (hGaussBoundRules : GaussBoundRules k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) : GaussExtensionProperties k where
  ex := fun i v c η hV _ hc => GaussExtensionProperties.existsUnique_isGaussExtension hGaussBoundRules i v c η hV hc
  top := fun hV hG hc => GaussExtensionProperties.support_eq_top_iff_and_isUnitIn_vars hV hG hc
  fixesRadius_extension_iff := fun τ τ' => fun hV hG _ hρ hτ hE => GaussExtensionProperties.isInvariantUnderPolydisc_iff_of_isExtensionFixing hGaussBoundRules hPowerSeriesHomExtensionLaws hV hG τ τ' hρ hτ hE
  tor := fun τ' hV hG _ h1 h2 => GaussExtensionProperties.isInvariantUnderUnitPolydisc_of_isGaussExtension hGaussBoundRules hPowerSeriesHomExtensionLaws hV hG τ' h1 h2
  ofTor := fun τ' S _ hR hS hS' h1 h2 hF => GaussExtensionProperties.isGaussExtension_of_isInvariantUnderUnitPolydisc τ' S hR hS hS' h1 h2 hF
  trans := fun e => fun hV hV' hv1 hv2 hc => GaussExtensionProperties.isPureTranscendentalBy_comp_and_isGaussExtension_comp_iff e hV hV' hv1 hv2 hc
  extM := fun hV => GaussExtensionProperties.exists_isExtensionFixing_and_localPresentation hSA hPowerSeriesHomExtensionLaws hV

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end GaussExtensionProperties
