module

public import Desingularization.LogResolution.IsometricExtensions.Coaction

@[expose] public section

section CoactionBinomial

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  {γ : Matrix (Fin n) (Fin n) κ[X]} {γA : A →ₐ[κ] A[X]}

theorem sum_coeff_mul_coeff_eq_choose_mul [Infinite κ]
    (hγadd : ∀ s t : κ, γ.map (eval (s + t)) = γ.map (eval s) * γ.map (eval t)) (i r : Fin n) (m l : ℕ) :
    ∑ k, (γ i k).coeff m * (γ k r).coeff l = ((l + m).choose l : κ) * (γ i r).coeff (l + m) := by
  have hP : (map C (γ i r)).comp (X + C X) = ∑ k, map C (γ i k) * C (γ k r) := by
    rw [← sub_eq_zero]
    apply eq_zero_of_eval_eval_eq_zero
    intro s t
    have hc : (evalRingHom t).comp (C : κ →+* κ[X]) = RingHom.id κ := by ext; simp
    have e := congrFun (congrFun (hγadd s t) i) r
    simp only [Matrix.map_apply, Matrix.mul_apply] at e
    rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_map, hc, Polynomial.map_id, eval_sub,
      eval_comp, Polynomial.map_sum, eval_finsetSum]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, coe_evalRingHom, eval_X, eval_add,
      eval_C, Polynomial.map_mul, eval_mul, Polynomial.map_map, hc, Polynomial.map_id]
    rw [e, sub_self]
  have := congrArg (fun P => (P.coeff m).coeff l) hP
  simp only [coeff_coeff_comp_X_add_C_X] at this
  rw [this, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul_C, coeff_map, coeff_C_mul]

theorem coeff_apply_coeff_eq_choose_mul [Infinite κ] (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hgb : ∀ i, γA (b i) = ∑ j, C (b j) * (γ i j).map (algebraMap κ A))
    (hγadd : ∀ s t : κ, γ.map (eval (s + t)) = γ.map (eval s) * γ.map (eval t)) (f : A) (l m : ℕ) :
    (γA ((γA f).coeff m)).coeff l = ((l + m).choose l : A) * (γA f).coeff (l + m) := by
  let Φ1 : A →ₐ[κ] A[X][X] := (Polynomial.mapAlgHom γA).comp γA
  let Φ2 : A →ₐ[κ] A[X][X] := ((Polynomial.aeval (X + C X : A[X][X])).restrictScalars κ).comp
    ((Polynomial.mapAlgHom (IsScalarTower.toAlgHom κ A A[X])).comp γA)
  have h1 : ∀ f m l, ((Φ1 f).coeff m).coeff l = (γA ((γA f).coeff m)).coeff l := by
    intros; simp [Φ1, coeff_map]
  have h2 : ∀ f m l, ((Φ2 f).coeff m).coeff l = ((l + m).choose l : A) * (γA f).coeff (l + m) := by
    intro f m l
    have : Φ2 f = ((γA f).map C).comp (X + C X) := by
      simp [Φ2, comp_eq_aeval]
    rw [this, coeff_coeff_comp_X_add_C_X]
  have key : Φ1 = Φ2 := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨i, rfl⟩
    ext m l
    rw [h1, h2, coeff_apply_eq_sum_coeff_smul hgb, map_sum, finsetSum_coeff, coeff_apply_eq_sum_coeff_smul hgb, Finset.mul_sum]
    simp only [map_smul, Polynomial.coeff_smul, coeff_apply_eq_sum_coeff_smul hgb, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_coeff_mul_coeff_eq_choose_mul hγadd, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have := congrArg (fun φ => ((φ f).coeff m).coeff l) key
  rw [h1, h2] at this
  exact this

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end CoactionBinomial

section CentralAdditiveSubgroup

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial Submodule

theorem existsCentralAdditiveGroup_of_existsOneParameterSubgroup {p : ℕ} (hU : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.ExistsOneParameterSubgroupOfInfiniteUnitriangular.{u} p) : Desingularization.LogResolution.FiberSystems.ExistsCentralAdditiveGroup.{u} p := by
  intro κ A _ _ _ _ _ _ Γ N a hgen hflag hinf
  obtain ⟨n, e, he, hli, hsp⟩ := exists_strictMono_linearIndependent_subfamily (κ := κ) N a
  set b := a ∘ e with hbdef
  have hgenb : Algebra.adjoin κ (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨s, rfl⟩
    exact Algebra.span_le_adjoin κ _ (span_mono (Set.image_subset_range _ _) (hsp s))
  have hF : PreservesFlag b Γ := by
    intro g hg i
    refine span_le.2 ?_ (hflag g hg (e i))
    rintro _ ⟨s, hs, rfl⟩
    refine span_mono ?_ (hsp s)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, he.lt_iff_lt.1 (lt_of_le_of_lt hj hs), rfl⟩
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) :=
    fun h hh => apply_mem_span_of_sub_mem_span_lt hli h (hF h hh)
  set Zc := {z | z ∈ Γ ∧ ∀ g ∈ Γ, g * z = z * g} with hZc
  have hZinf : Zc.Infinite := infinite_center_of_preservesFlag hli hgenb hF hinf
  let Mon : Submonoid (Matrix (Fin n) (Fin n) κ) :=
    { carrier := matrixOnSpan hli '' Zc
      mul_mem' := by
        rintro _ _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, rfl⟩
        refine ⟨z2 * z1, ⟨Γ.mul_mem hz2.1 hz1.1, fun g hg => ?_⟩,
          matrixOnSpan_mul hli _ _ (P _ hz2.1) (P _ hz1.1)⟩
        rw [← mul_assoc, hz2.2 g hg, mul_assoc, hz1.2 g hg, mul_assoc]
      one_mem' := ⟨1, ⟨Γ.one_mem, fun g _ => by rw [mul_one, one_mul]⟩, matrixOnSpan_one hli⟩ }
  have hUT : ∀ g ∈ Mon, Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsLowerUnitriangular g := by
    rintro _ ⟨z, hz, rfl⟩; exact isLowerUnitriangular_iff_isLowerBand_sub_one.2 (isLowerBand_matrixOnSpan_sub_one hli z (hF z hz.1))
  have hMinf : (Mon : Set (Matrix (Fin n) (Fin n) κ)).Infinite :=
    hZinf.image fun x hx y hy h => matrixOnSpan_injective hli hgenb (P x hx.1) (P y hy.1) h
  obtain ⟨γ, hγ1, hγ0, hγadd, hγZ⟩ := hU κ n Mon hUT hMinf
  have hrel : ∀ t : κ, ∀ F : MvPolynomial (Fin n) κ, MvPolynomial.aeval b F = 0 →
      MvPolynomial.aeval (fun i => ∑ j, (γ i j).eval t • b j) F = 0 := by
    intro t F hF0
    exact aeval_sum_smul_eq_zero_of_mem_zariskiClosure hli (Mon : Set _) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, P z hz.1, rfl⟩)
      (γ.map (eval t)) (fun f hf => hγZ f hf t) F hF0
  obtain ⟨γA, hgb⟩ := exists_coaction_of_aeval_eq_zero hgenb γ hrel
  have hc : ∀ g ∈ Γ, ∀ t, γ.map (eval t) * matrixOnSpan hli g = matrixOnSpan hli g * γ.map (eval t) := by
    intro g hg t
    ext i k
    have h := hγZ (∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (matrixOnSpan hli g j k) -
      ∑ j, MvPolynomial.C (matrixOnSpan hli g i j) * MvPolynomial.X (j, k)) (by
        rintro _ ⟨z, hz, rfl⟩
        have e1 := congrArg (matrixOnSpan hli) (hz.2 g hg)
        rw [matrixOnSpan_mul hli _ _ (P _ hg) (P _ hz.1), matrixOnSpan_mul hli _ _ (P _ hz.1) (P _ hg)] at e1
        have e2 := congrFun (congrFun e1 i) k
        simp only [Matrix.mul_apply] at e2
        simp [e2]) t
    simpa [Matrix.mul_apply, sub_eq_zero] using h
  refine ⟨Γ, γA, le_rfl, ?_, coeff_zero_apply_eq_self hgenb hgb hγ0, fun f l m => coeff_apply_coeff_eq_choose_mul hgenb hgb hγadd f l m,
    exists_pos_coeff_ne_zero_of_ne_one hli hgb hγ0 hγ1, fun g hg f m => coeff_apply_algEquiv_eq_of_commute hli hgenb hgb g (P g hg) (hc g hg) f m⟩
  rw [Subgroup.subgroupOf_self]
  infer_instance

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end CentralAdditiveSubgroup

section DenseOrbit

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]

def HasDenseOrbit (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ) : Prop := ∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0

theorem card_le_of_algebraicIndependent_of_adjoin_eq_top {N : ℕ} (a : Fin N → A) (hgen : Algebra.adjoin κ (Set.range a) = ⊤) {m : ℕ}
    {x : Fin m → A} (hx : AlgebraicIndependent κ x) : m ≤ N := by
  have hsurj : Function.Surjective (MvPolynomial.aeval a : MvPolynomial (Fin N) κ →ₐ[κ] A) := by
    intro y
    have hy : y ∈ (MvPolynomial.aeval a : MvPolynomial (Fin N) κ →ₐ[κ] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
    exact hy
  have h1 := hx.lift_cardinalMk_le_trdeg
  have h2 := trdeg_le_of_surjective (MvPolynomial.aeval a) hsurj
  rw [MvPolynomial.trdeg_of_isDomain] at h2
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast] at h1 h2
  have h3 := h1.trans ((Cardinal.lift_le.{0}).2 h2)
  simp only [Cardinal.lift_natCast] at h3
  exact_mod_cast h3

theorem surjective_algebraMap_of_hasDenseOrbit_of_finite [IsAlgClosed κ] (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ) (hd : HasDenseOrbit Γ o)
    (hfin : (Γ : Set (A ≃ₐ[κ] A)).Finite) : Function.Surjective (algebraMap κ A) := by
  have : Finite Γ := hfin.to_subtype
  let L : A →ₗ[κ] (Γ → κ) := LinearMap.pi fun g => o.toLinearMap.comp (g.1 : A ≃ₐ[κ] A).toLinearMap
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine hd f fun g hg => ?_
    have hfg := congrFun hf ⟨g, hg⟩
    simpa [L] using hfg
  have : FiniteDimensional κ A := FiniteDimensional.of_injective L hL
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ) (K := A)).2

theorem hasDenseOrbit_of_le_of_finiteIndex {Γ Γ' : Subgroup (A ≃ₐ[κ] A)} (o : A →ₐ[κ] κ) (hd : HasDenseOrbit Γ o)
    (hle : Γ' ≤ Γ) [hfi : (Γ'.subgroupOf Γ).FiniteIndex] : HasDenseOrbit Γ' o := by
  classical
  intro f hf
  have : Finite (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  set F := ∏ c : Γ ⧸ Γ'.subgroupOf Γ, ((c.out : Γ) : A ≃ₐ[κ] A) f with hFdef
  have hF : F = 0 := by
    refine hd F fun g hg => ?_
    rw [hFdef, map_prod, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (⟨g, hg⟩ : Γ)⁻¹)) ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) (⟨g, hg⟩ : Γ)⁻¹
    rw [hh]
    have hmem : ((⟨g, hg⟩ : Γ) * ((⟨g, hg⟩ : Γ)⁻¹ * (h : Γ)) : Γ) ∈ Γ'.subgroupOf Γ := by
      rw [mul_inv_cancel_left]; exact h.2
    rw [Subgroup.mem_subgroupOf] at hmem
    have hz := hf _ hmem
    simpa [AlgEquiv.mul_apply] using hz
  rw [hFdef, Finset.prod_eq_zero_iff] at hF
  obtain ⟨c, -, hc⟩ := hF
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).1 hc

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end DenseOrbit

section WeightFiltration

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Submodule

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A]

def IsUnipotentFiltration (Γ : Subgroup (A ≃ₐ[κ] A)) (F : ℕ → Submodule κ A) : Prop :=
  F 0 = ⊥ ∧ Monotone F ∧ (∀ w, FiniteDimensional κ (F w)) ∧ (∀ x, ∃ w, x ∈ F w) ∧
    ∀ g ∈ Γ, ∀ w, ∀ x ∈ F (w + 1), g x - x ∈ F w

variable {N : ℕ} (a : Fin N → A)

def weight (m : Fin N →₀ ℕ) : ℕ := m.sum fun s e => e * 2 ^ (s : ℕ)
noncomputable def monomial (m : Fin N →₀ ℕ) : A := m.prod fun s e => a s ^ e
noncomputable def weightSpan (w : ℕ) : Submodule κ A := span κ (monomial a '' {m | weight m < w})

theorem weight_add (m m' : Fin N →₀ ℕ) : weight (m + m') = weight m + weight m' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem monomial_add (m m' : Fin N →₀ ℕ) : monomial a (m + m') = monomial a m * monomial a m' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem weightSpan_mono : Monotone (weightSpan (κ := κ) a) := fun _ _ h =>
  span_mono (Set.image_mono fun _ hm => lt_of_lt_of_le hm h)

theorem weightSpan_zero : weightSpan (κ := κ) a 0 = ⊥ := by simp [weightSpan]

theorem mul_mem_weightSpan {i j : ℕ} {x y : A} (hx : x ∈ weightSpan (κ := κ) a i) (hy : y ∈ weightSpan (κ := κ) a (j + 1)) :
    x * y ∈ weightSpan (κ := κ) a (i + j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [weightSpan_zero, mem_bot] at hx; rw [hx, zero_mul]; exact zero_mem _
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have : weightSpan (κ := κ) a (i + 1) * weightSpan a (j + 1) ≤ weightSpan a (i + 1 + j) := by
    rw [weightSpan, weightSpan, span_mul_span]
    refine span_le.2 ?_
    rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩
    refine subset_span ⟨m + m', ?_, monomial_add a m m'⟩
    simp only [Set.mem_ofPred_eq] at hm hm' ⊢
    rw [weight_add]; omega
  exact this (mul_mem_mul hx hy)

theorem finite_setOf_weight_lt (w : ℕ) : {m : Fin N →₀ ℕ | weight m < w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin N => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro m hm s _
  simp only [Set.mem_ofPred_eq] at hm
  simp only [Set.mem_Iic, Finsupp.equivFunOnFinite_apply]
  by_cases hs : s ∈ m.support
  · have : m s * 2 ^ (s : ℕ) ≤ weight m :=
      Finset.single_le_sum (f := fun s => m s * 2 ^ (s : ℕ)) (fun _ _ => Nat.zero_le _) hs
    have h2 : 1 ≤ 2 ^ (s : ℕ) := Nat.one_le_two_pow
    nlinarith
  · rw [Finsupp.notMem_support_iff.1 hs]; exact Nat.zero_le _

theorem finiteDimensional_weightSpan (w : ℕ) : FiniteDimensional κ (weightSpan (κ := κ) a w) :=
  FiniteDimensional.span_of_finite κ ((finite_setOf_weight_lt w).image _)

theorem exists_mem_weightSpan (hgen : Algebra.adjoin κ (Set.range a) = ⊤) (x : A) : ∃ w, x ∈ weightSpan (κ := κ) a w := by
  have : x ∈ (MvPolynomial.aeval a : MvPolynomial (Fin N) κ →ₐ[κ] A).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
  obtain ⟨P, rfl⟩ := this
  refine ⟨P.support.sup weight + 1, ?_⟩
  show MvPolynomial.aeval a P ∈ _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun m hm => ?_
  rw [← Algebra.smul_def]
  refine smul_mem _ _ (subset_span ⟨m, ?_, rfl⟩)
  simp only [Set.mem_ofPred_eq]
  have := Finset.le_sup (f := weight) hm
  omega

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {N : ℕ} (a : Fin N → A)
  (Γ : Subgroup (A ≃ₐ[κ] A))

def HasWeightLowered (x : A) (W : ℕ) : Prop :=
  x ∈ weightSpan (κ := κ) a (W + 1) ∧ ∀ g ∈ Γ, g x - x ∈ weightSpan (κ := κ) a W

variable {a Γ}

theorem hasWeightLowered_one : HasWeightLowered a Γ 1 0 := by
  refine ⟨subset_span ⟨0, by simp [weight], by simp [monomial]⟩, fun g _ => ?_⟩
  rw [map_one, sub_self]; exact zero_mem _

theorem hasWeightLowered_mul {x y : A} {W1 W2 : ℕ} (hx : HasWeightLowered a Γ x W1) (hy : HasWeightLowered a Γ y W2) : HasWeightLowered a Γ (x * y) (W1 + W2) := by
  refine ⟨?_, fun g hg => ?_⟩
  · have := mul_mem_weightSpan a hx.1 hy.1
    exact weightSpan_mono a (by omega) this
  · have hgy : g y ∈ weightSpan (κ := κ) a (W2 + 1) := by
      rw [← sub_add_cancel (g y) y]
      exact add_mem (weightSpan_mono a (by omega) (hy.2 g hg)) hy.1
    have e : g (x * y) - x * y = (g x - x) * g y + (g y - y) * x := by rw [map_mul]; ring
    rw [e]
    refine add_mem (mul_mem_weightSpan a (hx.2 g hg) hgy) ?_
    have := mul_mem_weightSpan a (hy.2 g hg) hx.1
    rwa [add_comm W2] at this

theorem hasWeightLowered_pow {x : A} {W : ℕ} (hx : HasWeightLowered a Γ x W) (e : ℕ) : HasWeightLowered a Γ (x ^ e) (e * W) := by
  induction e with
  | zero => simpa using (hasWeightLowered_one (a := a) (Γ := Γ))
  | succ e ih =>
    rw [pow_succ, add_mul, one_mul]; exact hasWeightLowered_mul ih hx

theorem hasWeightLowered_prod {ι : Type*} (t : Finset ι) (f : ι → A) (W : ι → ℕ) (h : ∀ s ∈ t, HasWeightLowered a Γ (f s) (W s)) :
    HasWeightLowered a Γ (∏ s ∈ t, f s) (∑ s ∈ t, W s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (hasWeightLowered_one (a := a) (Γ := Γ))
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact hasWeightLowered_mul (h s (Finset.mem_insert_self _ _)) (ih fun s' hs' => h s' (Finset.mem_insert_of_mem hs'))

theorem monomial_single (s : Fin N) : monomial a (Finsupp.single s 1) = a s := by
  simp [monomial, Finsupp.prod_single_index]

theorem weight_single (s : Fin N) : weight (Finsupp.single s 1) = 2 ^ (s : ℕ) := by
  simp [weight, Finsupp.sum_single_index]

theorem hasWeightLowered_apply_two_pow (hflag : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s})) (s : Fin N) :
    HasWeightLowered a Γ (a s) (2 ^ (s : ℕ)) := by
  refine ⟨subset_span ⟨Finsupp.single s 1, by simp [weight_single], monomial_single (a := a) s⟩, fun g hg => ?_⟩
  refine span_le.2 ?_ (hflag g hg s)
  rintro _ ⟨s', hs', rfl⟩
  refine subset_span ⟨Finsupp.single s' 1, ?_, monomial_single (a := a) s'⟩
  simp only [Set.mem_ofPred_eq, weight_single]
  exact Nat.pow_lt_pow_right (by norm_num) hs'

theorem hasWeightLowered_monomial (hflag : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s})) (m : Fin N →₀ ℕ) :
    HasWeightLowered a Γ (monomial a m) (weight m) :=
  hasWeightLowered_prod m.support _ _ fun s _ => hasWeightLowered_pow (hasWeightLowered_apply_two_pow hflag s) (m s)

theorem isUnipotentFiltration_weightSpan (hgen : Algebra.adjoin κ (Set.range a) = ⊤)
    (hflag : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s})) : IsUnipotentFiltration Γ (weightSpan (κ := κ) a) := by
  refine ⟨weightSpan_zero a, weightSpan_mono a, finiteDimensional_weightSpan a, exists_mem_weightSpan a hgen, fun g hg w x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hm
    exact weightSpan_mono a (by omega) ((hasWeightLowered_monomial hflag m).2 g hg)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_sub_add_comm]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, ← smul_sub]; exact smul_mem _ _ hx

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end WeightFiltration

section UnipotentInvariants

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Submodule

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {Γ : Subgroup (A ≃ₐ[κ] A)}
  {F : ℕ → Submodule κ A}

theorem exists_ne_zero_invariant_of_isUnipotentFiltration (hF : IsUnipotentFiltration Γ F) (I : Submodule κ A) (hI : ∀ g ∈ Γ, ∀ x ∈ I, g x ∈ I)
    (hne : ∃ x ∈ I, x ≠ 0) : ∃ u ∈ I, u ≠ 0 ∧ ∀ g ∈ Γ, g u = u := by
  classical
  obtain ⟨h0, -, -, hexh, hlow⟩ := hF
  have hex : ∃ w, ∃ u ∈ I, u ≠ 0 ∧ u ∈ F w := by
    obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨w, hw⟩ := hexh x
    exact ⟨w, x, hx, hx0, hw⟩
  obtain ⟨u, hu, hu0, huw⟩ := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, h0, mem_bot] at huw
    exact hu0 huw
  obtain ⟨w', hw'⟩ : ∃ w', Nat.find hex = w' + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨u, hu, hu0, fun g hg => ?_⟩
  by_contra hne'
  have hmin := Nat.find_min hex (show w' < Nat.find hex by omega)
  apply hmin
  refine ⟨g u - u, sub_mem (hI g hg u hu) hu, sub_ne_zero.2 hne', hlow g hg w' u ?_⟩
  rw [← hw']
  exact huw

theorem exists_flag_generators_of_isUnipotentFiltration [Algebra.FiniteType κ A] (hF : IsUnipotentFiltration Γ F) :
    ∃ (N : ℕ) (a : Fin N → A), Algebra.adjoin κ (Set.range a) = ⊤ ∧
      ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s}) := by
  classical
  obtain ⟨h0, hmono, hfd, hexh, hlow⟩ := hF
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra κ A).FG)
  choose wf hwf using hexh
  set W := T.sup wf
  have hTW : ∀ t ∈ T, t ∈ F W := fun t ht => hmono (Finset.le_sup ht) (hwf t)
  let D : ℕ → ℕ := fun w => Module.finrank κ (F w)
  let bas : ∀ w, Module.Basis (Fin (D w)) κ (F w) := fun w => Module.finBasis κ (F w)
  have hspan : ∀ w, span κ (Set.range fun i => ((bas w i : F w) : A)) = F w := fun w => by
    have := congrArg (Submodule.map (F w).subtype) (bas w).span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this
  set Dm := (Finset.range (W + 1)).sup D + 1 with hDm
  have hDw : ∀ w ≤ W, D w < Dm := fun w hw => by
    have := Finset.le_sup (f := D) (Finset.mem_range.2 (by omega : w < W + 1))
    omega
  let gf : ℕ → ℕ → A := fun w i => if h : i < D w then (bas w ⟨i, h⟩ : A) else 0
  have hgf : ∀ w i, gf w i ∈ F w := fun w i => by
    by_cases h : i < D w
    · simp only [gf, dif_pos h]
      exact (bas w ⟨i, h⟩).2
    · simp only [gf, dif_neg h]
      exact zero_mem _
  have hDpos : 0 < Dm := by omega
  let a : Fin ((W + 1) * Dm) → A := fun s => gf ((s : ℕ) / Dm) ((s : ℕ) % Dm)
  have hidx : ∀ w ≤ W, ∀ i : Fin (D w), w * Dm + i < (W + 1) * Dm := fun w hw i => by
    have h1 := hDw w hw
    have h2 := i.2
    calc w * Dm + i < w * Dm + Dm := by omega
      _ = (w + 1) * Dm := by ring
      _ ≤ (W + 1) * Dm := Nat.mul_le_mul_right _ (by omega)
  have ha : ∀ w (hw : w ≤ W) (i : Fin (D w)), a ⟨w * Dm + i, hidx w hw i⟩ = (bas w i : A) := by
    intro w hw i
    have hi : (i : ℕ) < Dm := lt_of_lt_of_le i.2 (hDw w hw).le
    have h1 : (w * Dm + i) / Dm = w := by
      rw [add_comm, Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hi, zero_add]
    have h2 : (w * Dm + i) % Dm = i := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    show gf ((w * Dm + i) / Dm) ((w * Dm + i) % Dm) = _
    rw [h1, h2]
    simp [gf]
  have hFa : ∀ w ≤ W, F w ≤ span κ (a '' {s | (s : ℕ) < (w + 1) * Dm}) := by
    intro w hw
    rw [← hspan w, span_le]
    rintro _ ⟨i, rfl⟩
    refine subset_span ⟨⟨w * Dm + i, hidx w hw i⟩, ?_, ha w hw i⟩
    simp only [Set.mem_ofPred_eq]
    have := i.2
    have := hDw w hw
    nlinarith
  refine ⟨(W + 1) * Dm, a, ?_, ?_⟩
  · rw [eq_top_iff, ← hT]
    refine Algebra.adjoin_le fun t ht => ?_
    have := hFa W le_rfl (hTW t ht)
    exact Algebra.span_le_adjoin κ _ (span_mono (Set.image_subset_range _ _) this)
  · intro g hg s
    have hsW : (s : ℕ) / Dm ≤ W := by
      exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq s.2 (Nat.mul_comm _ _)))
    rcases Nat.eq_zero_or_pos ((s : ℕ) / Dm) with hz | hp
    · have : a s = 0 := by
        have := hgf ((s : ℕ) / Dm) ((s : ℕ) % Dm)
        rw [hz, h0, mem_bot] at this
        simp only [a, hz]
        exact this
      rw [this, map_zero, sub_zero]
      exact zero_mem _
    · obtain ⟨w', hw'⟩ : ∃ w', (s : ℕ) / Dm = w' + 1 := ⟨(s : ℕ) / Dm - 1, by omega⟩
      have hl := hlow g hg w' (a s) (by
        show gf ((s : ℕ) / Dm) ((s : ℕ) % Dm) ∈ F (w' + 1)
        rw [← hw']
        exact hgf _ _)
      refine span_mono ?_ (hFa w' (by omega) hl)
      rintro _ ⟨s', hs', rfl⟩
      refine ⟨s', ?_, rfl⟩
      simp only [Set.mem_ofPred_eq] at hs' ⊢
      have : (w' + 1) * Dm ≤ s := by
        have := Nat.div_mul_le_self (s : ℕ) Dm
        rw [hw'] at this
        exact this
      exact Fin.lt_def.2 (by omega)

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end UnipotentInvariants
