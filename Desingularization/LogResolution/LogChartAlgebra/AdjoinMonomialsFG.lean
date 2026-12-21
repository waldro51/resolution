import Desingularization.LogResolution.LogChartAlgebra.LogCharts

section MonomialModelRing

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u

section
variable {r : ℕ}

theorem exists_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ b ∈ Q, a + b ∈ Q := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, Q.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨c, hc, hyc⟩ := hy
    exact ⟨b + c, Q.add_mem hb hc, by
      have := Q.add_mem hxb hyc
      convert this using 1; abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    exact ⟨x + b, hxb, by simpa using hb⟩

theorem exists_forall_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (s : Finset (Fin r → ℤ)) : ∃ b ∈ Q, ∀ a ∈ s, a + b ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Q.zero_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, hb, hs⟩ := ih
    obtain ⟨c, hc, hac⟩ := exists_add_mem_of_closure_eq_top hQ a
    refine ⟨b + c, Q.add_mem hb hc, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := Q.add_mem hac hb
      convert this using 1; abel
    · have := Q.add_mem (hs x hx) hc
      convert this using 1; abel

theorem closure_eq_top_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h : Q ≤ Q') : AddSubgroup.closure (Q' : Set (Fin r → ℤ)) = ⊤ :=
  top_le_iff.1 (hQ ▸ AddSubgroup.closure_mono h)

theorem exists_nsmul_sub_mem_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h : Q ≤ Q') {a₀ : Fin r → ℤ} (ha : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) :
    ∀ a ∈ Q', ∃ n : ℕ, n • a₀ - a ∈ Q' := by
  intro a _
  obtain ⟨b, hb, hab⟩ := exists_add_mem_of_closure_eq_top hQ a
  obtain ⟨n, hn⟩ := ha _ hab
  refine ⟨n, ?_⟩
  have := Q'.add_mem (h hn) (h hb)
  convert this using 1; abel
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

abbrev ModelExponents (r c d : ℕ) := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

noncomputable def modelMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ModelExponents r c d) : K :=
  laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n

theorem modelMonomial_add (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (s t : ModelExponents r c d) :
    modelMonomial e y W (s + t) = modelMonomial e y W s * modelMonomial e y W t := by
  simp only [modelMonomial, Prod.fst_add, Prod.snd_add, laurentMonomial_add]
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  ring

theorem modelMonomial_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : modelMonomial e y W 0 = 1 := by
  simp [modelMonomial, laurentMonomial_zero]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem linearIndependent_modelMonomial_of_closure_eq_top (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hL : MonomialsLinearIndependent (k := k) e Q y W) :
    LinearIndependent k (modelMonomial e y W) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨b, hb, hs⟩ := exists_forall_add_mem_of_closure_eq_top hQ (s.image Prod.fst)
  have h1 : LinearIndependent k (fun i : s => modelMonomial e y W (i.1.1 + b, i.1.2)) := by
    have := hL.comp (fun i : s => ((⟨i.1.1 + b, hs _ (Finset.mem_image_of_mem _ i.2)⟩ : Q), i.1.2))
      (by
        intro i j hij
        simp only [Prod.mk.injEq, Subtype.mk.injEq, add_left_inj] at hij
        exact Subtype.ext (Prod.ext hij.1 hij.2))
    exact this
  have h2 := h1.map' (LinearMap.mulLeft k (laurentMonomial e b)⁻¹) (by
    rw [LinearMap.ker_eq_bot]
    intro x z hxz
    simpa [laurentMonomial_ne_zero] using hxz)
  have e1 : (fun i : s => modelMonomial e y W i.1) =
      ⇑(LinearMap.mulLeft k (laurentMonomial e b)⁻¹) ∘ fun i : s => modelMonomial e y W (i.1.1 + b, i.1.2) := by
    funext i
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, modelMonomial, laurentMonomial_add]
    field_simp [laurentMonomial_ne_zero]
  show LinearIndependent k (fun i : s => modelMonomial e y W i.1)
  rw [e1]; exact h2

theorem monomialsLinearIndependent_of_linearIndependent (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (h : LinearIndependent k (modelMonomial e y W)) : MonomialsLinearIndependent (k := k) e Q' y W :=
  h.comp (fun t : Q' × ((Fin c ⊕ Fin d) →₀ ℕ) => ((t.1 : Fin r → ℤ), t.2))
    (fun s t hst => by
      simp only [Prod.mk.injEq] at hst
      exact Prod.ext (Subtype.ext hst.1) hst.2)

abbrev ModelRing (k : Type u) [Field k] (r c d : ℕ) := AddMonoidAlgebra k (ModelExponents r c d)

noncomputable def modelRingEval (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : ModelRing k r c d →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (ModelExponents r c d)
    { toFun := fun t => modelMonomial e y W (Multiplicative.toAdd t)
      map_one' := modelMonomial_zero e y W
      map_mul' := fun s t => modelMonomial_add e y W _ _ }

theorem modelRingEval_apply (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (x : ModelRing k r c d) :
    modelRingEval (k := k) e y W x = Finsupp.linearCombination k (modelMonomial e y W) x.coeff := by
  rw [modelRingEval, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]; rfl

theorem modelRingEval_single (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ModelExponents r c d) (a : k) :
    modelRingEval (k := k) e y W (AddMonoidAlgebra.single t a) = a • modelMonomial e y W t := by
  rw [modelRingEval, AddMonoidAlgebra.lift_single]; rfl

theorem modelRingEval_injective (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (h : LinearIndependent k (modelMonomial e y W)) :
    Function.Injective (modelRingEval (k := k) e y W) := by
  intro x z hxz
  rw [modelRingEval_apply, modelRingEval_apply] at hxz
  exact AddMonoidAlgebra.coeff_injective (h hxz)

def supportedSubalgebra (Q' : AddSubmonoid (Fin r → ℤ)) : Subalgebra k (ModelRing k r c d) where
  carrier := {x | ∀ t ∈ x.coeff.support, t.1 ∈ Q'}
  mul_mem' := by
    intro a b ha hb t ht
    classical
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b ht)
    exact Q'.add_mem (ha s hs) (hb s' hs')
  add_mem' := by
    intro a b ha hb t ht
    classical
    rw [AddMonoidAlgebra.coeff_add] at ht
    rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
    · exact ha t h
    · exact hb t h
  algebraMap_mem' := by
    intro a t ht
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul] at ht
    have := AddMonoidAlgebra.support_coeff_one_subset (Finsupp.support_smul ht)
    rw [Finset.mem_zero] at this
    subst this; exact Q'.zero_mem
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem single_mem_supportedSubalgebra {Q' : AddSubmonoid (Fin r → ℤ)} {t : ModelExponents r c d} (ht : t.1 ∈ Q') (a : k) :
    AddMonoidAlgebra.single t a ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) := by
  intro s hs
  rw [AddMonoidAlgebra.coeff_single] at hs
  have := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at this
  subst this; exact ht

theorem map_supportedSubalgebra_modelRingEval (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    (supportedSubalgebra Q').map (modelRingEval (k := k) e y W) = monomialSubalgebra e Q' y W := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change modelRingEval (k := k) e y W x ∈ _
    rw [modelRingEval_apply, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun t ht => Subalgebra.smul_mem _ ?_ _
    have h1 : laurentMonomial e t.1 ∈ monomialSubalgebra (k := k) e Q' y W :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨t.1, hx t ht, rfl⟩))
    unfold modelMonomial Finsupp.prod
    refine Subalgebra.mul_mem _ h1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _)
    rcases i with i | i
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single (a, 0) 1, single_mem_supportedSubalgebra ha 1, ?_⟩
      simp [modelRingEval_single, modelMonomial]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_supportedSubalgebra Q'.zero_mem 1, ?_⟩
      simp [modelRingEval_single, modelMonomial, laurentMonomial_zero]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_supportedSubalgebra Q'.zero_mem 1, ?_⟩
      simp [modelRingEval_single, modelMonomial, laurentMonomial_zero]

theorem supportedSubalgebra_top : (supportedSubalgebra ⊤ : Subalgebra k (ModelRing k r c d)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => AddSubmonoid.mem_top _

theorem range_modelRingEval (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) :
    (modelRingEval (k := k) e y W).range = monomialSubalgebra e ⊤ y W := by
  rw [← map_supportedSubalgebra_modelRingEval, supportedSubalgebra_top, Algebra.map_top]
end
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end MonomialModelRing

section SaturatedMonomialSubalgebra

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem modelRingEval_mem_monomialSubalgebra_top (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (z : ModelRing k r c d) :
    modelRingEval (k := k) e y W z ∈ monomialSubalgebra (k := k) e ⊤ y W := by
  rw [← range_modelRingEval]
  exact AlgHom.mem_range_self _ z

theorem modelRingEval_mem_monomialSubalgebra (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (z : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) : modelRingEval (k := k) e y W z ∈ monomialSubalgebra (k := k) e Q' y W := by
  rw [← map_supportedSubalgebra_modelRingEval]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

noncomputable def modelRingEquiv (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (modelMonomial e y W)) :
    ModelRing k r c d ≃+* monomialSubalgebra (k := k) e ⊤ y W :=
  RingEquiv.ofBijective ((modelRingEval (k := k) e y W).toRingHom.codRestrict _ (modelRingEval_mem_monomialSubalgebra_top e y W)) (by
    refine ⟨fun a b hab => modelRingEval_injective e y W hL (congrArg Subtype.val hab), fun w => ?_⟩
    have hw' : (w : K) ∈ (modelRingEval (k := k) e y W).range := by rw [range_modelRingEval]; exact w.2
    obtain ⟨z, hz⟩ := hw'
    exact ⟨z, Subtype.ext hz⟩)

theorem modelRingEquiv_apply_coe (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (hL : LinearIndependent k (modelMonomial e y W))
    (z : ModelRing k r c d) : (modelRingEquiv e y W hL z : K) = modelRingEval (k := k) e y W z := rfl

noncomputable def supportedSubalgebraEquiv (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (modelMonomial e y W)) : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) ≃+* monomialSubalgebra (k := k) e Q' y W :=
  RingEquiv.ofBijective (((modelRingEval (k := k) e y W).toRingHom.comp
      (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)).val.toRingHom).codRestrict _ (modelRingEval_mem_monomialSubalgebra e Q' y W)) (by
    refine ⟨fun a b hab => Subtype.ext (modelRingEval_injective e y W hL (congrArg Subtype.val hab)), fun w => ?_⟩
    have hw' : (w : K) ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)).map (modelRingEval (k := k) e y W) := by
      rw [map_supportedSubalgebra_modelRingEval]; exact w.2
    obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.1 hw'
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩)

theorem supportedSubalgebraEquiv_apply_coe (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hL : LinearIndependent k (modelMonomial e y W)) (z : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) :
    (supportedSubalgebraEquiv e Q' y W hL z : K) = modelRingEval (k := k) e y W z := rfl

theorem algebraMap_supportedSubalgebra_apply (Q' : AddSubmonoid (Fin r → ℤ)) (x : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) :
    algebraMap (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) (ModelRing k r c d) x = (x : ModelRing k r c d) := rfl

theorem algebraMap_inclusion_apply (A B : Subalgebra k K) (h : A ≤ B) (p : A) :
    letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
    ((algebraMap A B p : B) : K) = (p : K) := rfl

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end SaturatedMonomialSubalgebra

section AdjoinMonomials

open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

def adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})

theorem le_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) : A ≤ adjoinMonomials A e Q' :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem laurentMonomial_mem_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) {Q' : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ}
    (ha : a ∈ Q') : laurentMonomial e a ∈ adjoinMonomials A e Q' :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

theorem monomialSubalgebra_le_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) {Q Q' : AddSubmonoid (Fin r → ℤ)}
    (y : Fin c → K) (W : Fin d → K) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A) :
    monomialSubalgebra (k := k) e Q' y W ≤ adjoinMonomials A e Q' := by
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact laurentMonomial_mem_adjoinMonomials A e ha
  · exact le_adjoinMonomials A e Q' (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  · exact le_adjoinMonomials A e Q' (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))

theorem inclusion_apply_coe (A B : Subalgebra k K) (h : A ≤ B) (p : A) :
    ((Subalgebra.inclusion h p : B) : K) = (p : K) := rfl

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isEtaleOver_of_le_adjoin_union (P P' L A A' : Subalgebra k K) (hPP' : P ≤ P') (hP'L : P' ≤ L) (hPL : P ≤ L) (hPA : P ≤ A)
    (hAA' : A ≤ A') (hP'A' : P' ≤ A') (hgen : ∀ x ∈ A', x ∈ Algebra.adjoin k ((A : Set K) ∪ P'))
    (hnf : letI := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
      letI := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
      ∀ t : L ⊗[P] A, ∃ (u : L) (x : A), (u : K) ≠ 0 ∧ t = u ⊗ₜ[P] x)
    (hE : IsEtaleOver P A hPA) : IsEtaleOver P' A' hP'A' := by
  unfold IsEtaleOver at hE ⊢
  let _iPA : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  let _iPP' : Algebra P P' := (Subalgebra.inclusion hPP').toRingHom.toAlgebra
  let _iP'A' : Algebra P' A' := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
  let _iPA' : Algebra P A' := (Subalgebra.inclusion (hPA.trans hAA')).toRingHom.toAlgebra
  let _iPL : Algebra P L := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
  let _iP'L : Algebra P' L := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
  have _t1 : IsScalarTower P P' A' := IsScalarTower.of_algebraMap_eq (fun p => Subtype.ext rfl)
  have _t2 : IsScalarTower P P' L := IsScalarTower.of_algebraMap_eq (fun p => Subtype.ext rfl)
  have _hE : Algebra.Etale P A := hE
  let f : P' →ₐ[P'] A' := Algebra.ofId P' A'
  let g : A →ₐ[P] A' := { toRingHom := (Subalgebra.inclusion hAA').toRingHom, commutes' := fun p => Subtype.ext rfl }
  let ν : P' ⊗[P] A →ₐ[P'] A' := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hν : ∀ (p : P') (a : A), (ν (p ⊗ₜ a) : K) = (p : K) * a := by
    intro p a
    rw [Algebra.TensorProduct.lift_tmul, MulMemClass.coe_mul]
    rfl
  let fL : L →ₐ[P] K := { toRingHom := L.val.toRingHom, commutes' := fun p => rfl }
  let gA : A →ₐ[P] K := { toRingHom := A.val.toRingHom, commutes' := fun p => rfl }
  let ν' : L ⊗[P] A →ₐ[P] K := Algebra.TensorProduct.productMap fL gA
  have hν' : ∀ (l : L) (a : A), ν' (l ⊗ₜ a) = (l : K) * a := fun l a => by
    rw [Algebra.TensorProduct.productMap_apply_tmul]; rfl
  let ι : P' →ₗ[P] L := (IsScalarTower.toAlgHom P P' L).toLinearMap
  have hι : Function.Injective ι := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  have key : ∀ t, (ν t : K) = ν' (LinearMap.rTensor A ι t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p a => rw [hν, LinearMap.rTensor_tmul, hν']; rfl
    | add t1 t2 h1 h2 => rw [map_add, map_add, map_add, Subalgebra.coe_add, h1, h2]
  have hinj : Function.Injective ν := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have h0 : ν' (LinearMap.rTensor A ι t) = 0 := by rw [← key, ht]; rfl
    obtain ⟨u, x, hu, hux⟩ := hnf (LinearMap.rTensor A ι t)
    rw [hux, hν'] at h0
    have hx : x = 0 := Subtype.ext ((mul_eq_zero.1 h0).resolve_left hu)
    have hinjT := Module.Flat.rTensor_preserves_injective_linearMap (M := A) ι hι
    apply hinjT
    rw [hux, hx, TensorProduct.tmul_zero, map_zero]
  have hsurj : Function.Surjective ν := by
    have hS : ∀ z ∈ Algebra.adjoin k ((A : Set K) ∪ P'), ∃ t, (ν t : K) = z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z h =>
        rcases h with h | h
        · exact ⟨1 ⊗ₜ ⟨z, h⟩, by rw [hν]; simp⟩
        · exact ⟨⟨z, h⟩ ⊗ₜ 1, by rw [hν]; simp⟩
      | algebraMap a => exact ⟨1 ⊗ₜ ⟨_, A.algebraMap_mem a⟩, by rw [hν]; simp⟩
      | add z w _ _ hz hw =>
        obtain ⟨t, ht⟩ := hz
        obtain ⟨t', ht'⟩ := hw
        exact ⟨t + t', by rw [map_add, Subalgebra.coe_add, ht, ht']⟩
      | mul z w _ _ hz hw =>
        obtain ⟨t, ht⟩ := hz
        obtain ⟨t', ht'⟩ := hw
        exact ⟨t * t', by rw [map_mul, MulMemClass.coe_mul, ht, ht']⟩
    intro x
    obtain ⟨t, ht⟩ := hS x (hgen x x.2)
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective ν ⟨hinj, hsurj⟩)
end
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end AdjoinMonomials

section IntegralOverEtale

open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K)
    (RingHom.ext fun _ => rfl) hx

theorem mem_of_isIntegral_of_isEtaleOver (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (P' L A A' : Subalgebra k K) (hP'L : P' ≤ L) (hP'A' : P' ≤ A')
    (hAA' : A ≤ A') (hchart : Desingularization.LogRegularModels.IsAffineChart A) (s : K) (hsA : s ∈ A) (hs0 : s ≠ 0) (hA'away : A' ≤ away A s)
    (hsL : s⁻¹ ∈ L)
    (hcl : letI := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
      ∀ w : L, IsIntegral P' w → (w : K) ∈ P')
    (hnf : letI := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
      letI := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
      ∀ t : A' ⊗[P'] L, ∃ (x : A') (u : L), (u : K) ≠ 0 ∧ t = x ⊗ₜ[P'] u)
    (hE : IsEtaleOver P' A' hP'A') : ∀ x : K, IsIntegral A' x → x ∈ A' := by
  unfold IsEtaleOver at hE
  let _iP'A' : Algebra P' A' := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
  let _iP'L : Algebra P' L := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
  have _t1 : IsScalarTower P' A' K := IsScalarTower.of_algebraMap_eq (fun p => rfl)
  have _hE : Algebra.Etale P' A' := hE
  let gL : L →ₐ[P'] K := { toRingHom := L.val.toRingHom, commutes' := fun p => rfl }
  let μ : A' ⊗[P'] L →ₐ[A'] K :=
    Algebra.TensorProduct.lift (Algebra.ofId A' K) gL (fun _ _ => Commute.all _ _)
  have hμ : ∀ (a : A') (l : L), μ (a ⊗ₜ l) = (a : K) * l := fun a l => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨a, u, hu, rfl⟩ := hnf t
    rw [hμ] at ht
    have ha : a = 0 := Subtype.ext ((mul_eq_zero.1 ht).resolve_right hu)
    rw [ha, TensorProduct.zero_tmul]
  intro x hx
  have hxa : x ∈ away A s := (hB.away_chart hchart hsA hs0).1.2.2 x (isIntegral_of_le hA'away hx)
  obtain ⟨n, hn⟩ := (hB.mem_away hsA hs0).1 hxa
  let a : A' := ⟨s ^ n * x, hAA' hn⟩
  let u : L := ⟨s⁻¹ ^ n, pow_mem hsL n⟩
  have hμt : μ (a ⊗ₜ u) = x := by
    rw [hμ]
    change s ^ n * x * s⁻¹ ^ n = x
    rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  have hint : IsIntegral A' (a ⊗ₜ[P'] u) := by
    rw [← isIntegral_algHom_iff μ hinj, hμt]; exact hx
  obtain ⟨v, hv⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P') (S := A') (B := L)).2
    ⟨a ⊗ₜ u, hint⟩
  have hv' := congrArg Subtype.val hv
  simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict] at hv'
  have hmem : ∀ v, μ (Algebra.TensorProduct.map (AlgHom.id A' A') (integralClosure P' L).val v) ∈ A' := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact A'.zero_mem
    | tmul b w =>
      rw [Algebra.TensorProduct.map_tmul, hμ]
      exact A'.mul_mem b.2 (hP'A' (hcl _ w.2))
    | add v1 v2 h1 h2 => rw [map_add, map_add]; exact A'.add_mem h1 h2
  rw [← hμt, ← hv']
  exact hmem v
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials

end IntegralOverEtale

section AdjoinMonomialsFG

open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
universe u

namespace SaturatedMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem adjoinMonomials_fg (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (hA : A.FG) (hQ' : Q'.FG) :
    (adjoinMonomials A e Q').FG := by
  classical
  obtain ⟨TA, hTA⟩ := hA
  obtain ⟨G, hG⟩ := hQ'
  refine ⟨TA ∪ G.image (laurentMonomial e), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_adjoinMonomials A e Q' (hTA ▸ Algebra.subset_adjoin h)
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      exact laurentMonomial_mem_adjoinMonomials A e (hG ▸ AddSubmonoid.subset_closure hg)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · have hle : A ≤ Algebra.adjoin k (↑(TA ∪ G.image (laurentMonomial e)) : Set K) := by
        rw [← hTA]; exact Algebra.adjoin_mono (by intro z hz; simp [hz])
      exact hle hx
    · rw [← hG] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem g hg => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      | zero => rw [laurentMonomial_zero]; exact Subalgebra.one_mem _
      | add a b _ _ ha hb => rw [laurentMonomial_add]; exact Subalgebra.mul_mem _ ha hb

end SaturatedMonomials
end Desingularization.LogResolution.BirationalAlgebra.LogCharts

end AdjoinMonomialsFG
