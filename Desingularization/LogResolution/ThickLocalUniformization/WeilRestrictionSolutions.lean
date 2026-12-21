module

public import Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixSeries
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionSolution

@[expose] public section

section DualNumberEntryEquations

open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n : ℕ}

theorem mul_eq_sum_repr_smul (b : Module.Basis (Fin n) A E) (c x : E) : c * x = ∑ K, b.repr x K • (c * b K) := by
  calc c * x = c * ∑ K, b.repr x K • b K := by rw [b.sum_repr]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => mul_smul_comm _ _ _

theorem repr_mem_of_mem_map (b : Module.Basis (Fin n) A E) (I : Ideal A) {e : E}
    (he : e ∈ I.map (algebraMap A E)) (J : Fin n) : b.repr e J ∈ I := by
  revert J
  refine Submodule.span_induction (p := fun e _ => ∀ J, b.repr e J ∈ I) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨a, ha, rfl⟩ J
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ ha
  · simp
  · intro x y _ _ hx hy J
    simpa using add_mem (hx J) (hy J)
  · intro c x _ hx J
    rw [smul_eq_mul, mul_eq_sum_repr_smul b c x, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun K _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ (hx K)

theorem exists_eq_sum_map_mul_C {σ : Type*} (b : Module.Basis (Fin n) A E) (P : MvPolynomial σ E) :
    ∃ R : Fin n → MvPolynomial σ A, P = ∑ J, map (algebraMap A E) (R J) * C (b J) := by
  induction P using MvPolynomial.induction_on with
  | C e =>
    refine ⟨fun J => C (b.repr e J), ?_⟩
    simp only [map_C, ← C_mul, ← map_sum]
    congr 1
    conv_lhs => rw [← b.sum_repr e]
    simp [Algebra.smul_def]
  | add p q hp hq =>
    obtain ⟨R₁, h₁⟩ := hp
    obtain ⟨R₂, h₂⟩ := hq
    refine ⟨R₁ + R₂, ?_⟩
    rw [h₁, h₂]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨R, h⟩ := hp
    refine ⟨fun J => R J * X i, ?_⟩
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [map_mul, map_X]
    ring

theorem eval₂_eq_sum_eval₂_coord {B : Type u} [CommRing B] {σ : Type*} (b : Module.Basis (Fin n) A E) (χ : E →+* B) (ŷ : σ → B)
    (Q : MvPolynomial σ E) (R : Fin n → MvPolynomial σ A) (h : Q = ∑ J, map (algebraMap A E) (R J) * C (b J)) :
    eval₂ χ ŷ Q = ∑ J, eval₂ (χ.comp (algebraMap A E)) ŷ (R J) * χ (b J) := by
  rw [h, eval₂_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval₂_mul, eval₂_map, eval₂_C]

theorem repr_sum_algebraMap_mul (b : Module.Basis (Fin n) A E) (x : Fin n → A) (J : Fin n) :
    b.repr (∑ K, algebraMap A E (x K) * b K) J = x J := by
  simp only [← Algebra.smul_def]
  rw [b.repr_sum_self]

theorem sum_algebraMap_repr_mul (b : Module.Basis (Fin n) A E) (x : E) : ∑ K, algebraMap A E (b.repr x K) * b K = x := by
  simp only [← Algebra.smul_def]
  exact b.sum_repr x

variable {κ : Type u} [Field κ] [Algebra κ A] [Algebra κ E] [IsScalarTower κ A E] {I : Ideal A}
  (b : Module.Basis (Fin n) A E) (p : ImplicitPresentation κ (I.map (algebraMap A E)))

abbrev numEntries (n : ℕ) (l : Fin p.r) : ℕ := Fintype.card (Fin (p.n l) × Fin n × Fin n)
noncomputable abbrev entryEquivFin (n : ℕ) (l : Fin p.r) : Fin (p.n l) × Fin n × Fin n ≃ Fin (numEntries p n l) := Fintype.equivFin _
abbrev RestrictedUnknowns (n : ℕ) := (Fin p.m × Fin n) ⊕ (Σ l : Fin p.r, Fin (numEntries p n l))
abbrev SeriesEntryIndex (n : ℕ) := Fin p.r × Fin n × Fin n

noncomputable def originalValues {B : Type u} [CommRing B] (χ : E →+* B) (v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → B) : Fin p.m ⊕ Fin p.r → B :=
  Sum.elim (fun a => ∑ K, v (Sum.inl (Sum.inl (a, K))) * χ (b K))
    fun l => ∑ J, ∑ L, χ (algebraMap A E (b.repr 1 J)) * v (Sum.inr (l, J, L)) * χ (b L)

noncomputable def substGenericPoint (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) : MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) E :=
  eval₂ C (originalValues b p C X) P

theorem eval₂_substGenericPoint {B : Type u} [CommRing B] (χ : E →+* B) (v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → B)
    (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) : eval₂ χ v (substGenericPoint b p P) = eval₂ χ (originalValues b p χ v) P := by
  have h := eval₂_comp_left (eval₂Hom χ v) C (originalValues b p C X) P
  rw [substGenericPoint, ← coe_eval₂Hom, h]
  congr 1
  · ext x; simp
  · funext x
    rcases x with a | l <;> simp [originalValues, eval₂_sum]

noncomputable def structureConst (K J L : Fin n) : A := b.repr (b K * b J) L

theorem sum_algebraMap_structureConst_mul (K J : Fin n) : ∑ L, algebraMap A E (structureConst b K J L) * b L = b K * b J := sum_algebraMap_repr_mul b _

theorem sum_repr_one_mul_structureConst (x : Fin n → E) :
    ∑ J, ∑ L, algebraMap A E (b.repr 1 J) * (∑ K, x K * algebraMap A E (structureConst b K J L)) * b L = ∑ K, x K * b K := by
  have h : ∀ J, ∑ L, algebraMap A E (b.repr 1 J) * (∑ K, x K * algebraMap A E (structureConst b K J L)) * b L =
      (∑ K, x K * b K) * (algebraMap A E (b.repr 1 J) * b J) := fun J => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    calc _ = algebraMap A E (b.repr 1 J) * x K * ∑ L, algebraMap A E (structureConst b K J L) * b L := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ => by ring
      _ = _ := by rw [sum_algebraMap_structureConst_mul]; ring
  rw [Finset.sum_congr rfl fun J _ => h J, ← Finset.mul_sum, sum_algebraMap_repr_mul, mul_one]

noncomputable def entryLinearForm {B : Type u} [CommRing B] (π : A →+* B) (v : Fin p.m × Fin n → B) (l : Fin p.r)
    (q : Fin (numEntries p n l)) : B :=
  ∑ K, v (p.arg l ((entryEquivFin p n l).symm q).1, K) * π (structureConst b K ((entryEquivFin p n l).symm q).2.1 ((entryEquivFin p n l).symm q).2.2)

noncomputable def entryEquation (l : Fin p.r) (q : Fin (numEntries p n l)) : MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A :=
  X (Sum.inl (Sum.inr ⟨l, q⟩)) - entryLinearForm b p C (fun x => X (Sum.inl (Sum.inl x))) l q

theorem eval₂_entryEquation {B : Type u} [CommRing B] (π : A →+* B) (v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → B) (l : Fin p.r)
    (q : Fin (numEntries p n l)) : eval₂ π v (entryEquation b p l q) =
      v (Sum.inl (Sum.inr ⟨l, q⟩)) - entryLinearForm b p π (fun x => v (Sum.inl (Sum.inl x))) l q := by
  simp [entryEquation, entryLinearForm, MvPolynomial.eval₂_sub, eval₂_sum]

section
variable {B : Type u} [CommRing B]
def dualNumberMk (a c : B) : DualNumber B := TrivSqZeroExt.inl a + TrivSqZeroExt.inr c
theorem dualNumberMk_mul_algebraMap (a c x : B) : dualNumberMk a c * algebraMap B (DualNumber B) x = dualNumberMk (a * x) (c * x) := by
  ext <;> simp [dualNumberMk, TrivSqZeroExt.algebraMap_eq_inl]
theorem algebraMap_mul_dualNumberMk (a c x : B) : algebraMap B (DualNumber B) x * dualNumberMk a c = dualNumberMk (x * a) (x * c) := by
  rw [mul_comm, dualNumberMk_mul_algebraMap, mul_comm a, mul_comm c]
theorem dualNumberMk_sub (a c a' c' : B) : dualNumberMk a c - dualNumberMk a' c' = dualNumberMk (a - a') (c - c') := by ext <;> simp [dualNumberMk]
theorem sum_dualNumberMk {ι : Type*} (s : Finset ι) (a c : ι → B) : ∑ i ∈ s, dualNumberMk (a i) (c i) = dualNumberMk (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  ext <;> simp [dualNumberMk, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
theorem dualNumberMk_inj {a c a' c' : B} (h : dualNumberMk a c = dualNumberMk a' c') : a = a' ∧ c = c' :=
  ⟨by simpa [dualNumberMk] using congrArg TrivSqZeroExt.fst h, by simpa [dualNumberMk] using congrArg TrivSqZeroExt.snd h⟩
theorem eval₂_dualNumberMk {σ : Type} [Fintype σ] (r v : σ → B) (P : MvPolynomial σ B) :
    eval₂ (algebraMap B (DualNumber B)) (fun x => dualNumberMk (r x) (v x)) P = dualNumberMk (aeval r P) (differentialAt r P v) := eval₂_inl_add_inr_eq_differentialAt r v P
end

theorem aeval_map_algebraMap {σ : Type*} (w₀ : σ → A) (R : MvPolynomial σ A) :
    aeval (algebraMap A E ∘ w₀) (map (algebraMap A E) R) = algebraMap A E (aeval w₀ R) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left (algebraMap A E) (algebraMap A A) w₀ R]
  simp [Function.comp_def]

theorem differentialAt_map {σ : Type} [Fintype σ] (r v : σ → A) (R : MvPolynomial σ A) :
    differentialAt (algebraMap A E ∘ r) (map (algebraMap A E) R) (algebraMap A E ∘ v) = algebraMap A E (differentialAt r R v) := by
  simp only [differentialAt, pderiv_map, aeval_map_algebraMap, map_sum, map_mul, Function.comp_apply]

theorem differentialAt_entryEquation (r v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → A) (l : Fin p.r) (q : Fin (numEntries p n l)) : differentialAt r (entryEquation b p l q) v =
    v (Sum.inl (Sum.inr ⟨l, q⟩)) - entryLinearForm b p (RingHom.id A) (fun x => v (Sum.inl (Sum.inl x))) l q := by
  have h := eval₂_dualNumberMk r v (entryEquation b p l q)
  rw [eval₂_entryEquation] at h
  simp only [entryLinearForm, dualNumberMk_mul_algebraMap, sum_dualNumberMk, dualNumberMk_sub] at h
  exact (dualNumberMk_inj h).2.symm

theorem sum_coord_aeval_and_differentialAt (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) (R : Fin n → MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A)
    (h : substGenericPoint b p P = ∑ J, map (algebraMap A E) (R J) * C (b J)) (r v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → A) :
    ∑ J, algebraMap A E (aeval r (R J)) * b J = aeval (originalValues b p (RingHom.id E) (algebraMap A E ∘ r)) P ∧
    ∑ J, algebraMap A E (differentialAt r (R J) v) * b J =
      differentialAt (originalValues b p (RingHom.id E) (algebraMap A E ∘ r)) P (originalValues b p (RingHom.id E) (algebraMap A E ∘ v)) := by
  let w : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → DualNumber E := fun x => dualNumberMk ((algebraMap A E ∘ r) x) ((algebraMap A E ∘ v) x)
  have h1 := eval₂_eq_sum_eval₂_coord b (algebraMap E (DualNumber E)) w _ R h
  rw [eval₂_substGenericPoint] at h1
  have h2 : originalValues b p (algebraMap E (DualNumber E)) w = fun x =>
      dualNumberMk (originalValues b p (RingHom.id E) (algebraMap A E ∘ r) x) (originalValues b p (RingHom.id E) (algebraMap A E ∘ v) x) := by
    funext x
    rcases x with a | l <;> simp only [originalValues, w, Sum.elim_inl, Sum.elim_inr, dualNumberMk_mul_algebraMap, algebraMap_mul_dualNumberMk, sum_dualNumberMk, RingHom.id_apply]
  have h3 : ∀ J, eval₂ ((algebraMap E (DualNumber E)).comp (algebraMap A E)) w (R J) =
      dualNumberMk (algebraMap A E (aeval r (R J))) (algebraMap A E (differentialAt r (R J) v)) := fun J => by
    rw [← eval₂_map, eval₂_dualNumberMk, aeval_map_algebraMap, differentialAt_map]
  rw [h2, eval₂_dualNumberMk] at h1
  simp only [h3, dualNumberMk_mul_algebraMap, sum_dualNumberMk] at h1
  exact ⟨(dualNumberMk_inj h1).1.symm, (dualNumberMk_inj h1).2.symm⟩

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

end DualNumberEntryEquations

section WeilRestrictionSolutions

open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n : ℕ}
  {κ : Type u} [Field κ] [Algebra κ A] [Algebra κ E] [IsScalarTower κ A E] {I : Ideal A}
  (b : Module.Basis (Fin n) A E) (p : ImplicitPresentation κ (I.map (algebraMap A E)))

noncomputable def restrictedInitialValue : RestrictedUnknowns p n → A :=
  Sum.elim (fun x => b.repr (p.y₀ x.1) x.2) fun x => entryLinearForm b p (RingHom.id A) (fun x => b.repr (p.y₀ x.1) x.2) x.1 x.2

abbrev restrictedArity (x : SeriesEntryIndex p n) : ℕ := numEntries p n x.1
def restrictedArgument (x : SeriesEntryIndex p n) (q : Fin (restrictedArity p x)) : RestrictedUnknowns p n := Sum.inr ⟨x.1, q⟩
noncomputable def restrictedSeries (x : SeriesEntryIndex p n) : MvPowerSeries (Fin (restrictedArity p x)) κ := matrixEntrySeries (entryEquivFin p n x.1) (p.φ x.1) x.2.1 x.2.2

theorem originalValues_restrictedInitialValue : originalValues b p (RingHom.id E) (algebraMap A E ∘ Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0)) =
    Sum.elim p.y₀ fun l => algebraMap κ E (p.φ l 0) := by
  funext x
  rcases x with a | l
  · simpa [originalValues, restrictedInitialValue] using sum_algebraMap_repr_mul b (p.y₀ a)
  · simp only [originalValues, Sum.elim_inr, RingHom.id_apply, Function.comp_apply, restrictedSeries, matrixEntrySeries_zero]
    have : ∀ J, ∑ L, algebraMap A E (b.repr 1 J) * algebraMap A E (algebraMap κ A (if J = L then p.φ l 0 else 0)) * b L =
        algebraMap κ E (p.φ l 0) * (algebraMap A E (b.repr 1 J) * b J) := fun J => by
      rw [Finset.sum_eq_single J]
      · rw [if_pos rfl, ← IsScalarTower.algebraMap_apply]; ring
      · intro L _ hL; rw [if_neg (Ne.symm hL)]; simp
      · simp
    rw [Finset.sum_congr rfl fun J _ => this J, ← Finset.mul_sum, sum_algebraMap_repr_mul, mul_one]

theorem sum_restrictedSeries_linear_coeff (v : RestrictedUnknowns p n → A) (l : Fin p.r) (J L : Fin n) :
    ∑ q, algebraMap κ A (restrictedSeries p (l, J, L) (Finsupp.single q 1)) * v (restrictedArgument p (l, J, L) q) =
      ∑ i, algebraMap κ A (p.φ l (Finsupp.single i 1)) * v (Sum.inr ⟨l, entryEquivFin p n l (i, J, L)⟩) := by
  simp only [restrictedSeries, matrixEntrySeries_single, map_sum, Finset.sum_mul, restrictedArgument]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (entryEquivFin p n l (i, J, L))]
  · simp
  · intro q _ hq; rw [if_neg (Ne.symm hq)]; simp
  · simp

theorem differentialAt_add {B : Type u} [CommRing B] {σ : Type} [Fintype σ] (r : σ → B) (P : MvPolynomial σ B) (v w : σ → B) :
    differentialAt r P (v + w) = differentialAt r P v + differentialAt r P w := by
  simp [differentialAt, mul_add, Finset.sum_add_distrib]

theorem exists_differentialAt_restricted_sub_mem (R : Fin p.m → Fin n → MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A)
    (hR : ∀ j, substGenericPoint b p (p.G j) = ∑ J, map (algebraMap A E) (R j J) * C (b J)) (t : RestrictedUnknowns p n → A) :
    ∃ v : RestrictedUnknowns p n → A, ∀ j, differentialAt (Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0))
      (Sum.elim (fun x => R x.1 x.2) (fun x => entryEquation b p x.1 x.2) j)
      (Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) * v (restrictedArgument p l i)) - t j ∈ I := by
  classical
  let rE : Fin p.m ⊕ Fin p.r → E := Sum.elim p.y₀ fun l => algebraMap κ E (p.φ l 0)
  let s : Fin p.m ⊕ Fin p.r → E := Sum.elim 0 fun l => ∑ i, algebraMap κ E (p.φ l (Finsupp.single i 1)) *
    ∑ J, ∑ L, algebraMap A E (b.repr 1 J) * algebraMap A E (t (Sum.inr ⟨l, entryEquivFin p n l (i, J, L)⟩)) * b L
  obtain ⟨V, hV⟩ := exists_mulVec_sub_mem_of_isUnit_det_mod _ _ p.hJ
    fun j => ∑ J, algebraMap A E (t (Sum.inl (j, J))) * b J - differentialAt rE (p.G j) s
  let v1 : Fin p.m × Fin n → A := fun x => b.repr (V x.1) x.2
  let v : RestrictedUnknowns p n → A := Sum.elim v1 fun x => t (Sum.inr x) + entryLinearForm b p (RingHom.id A) v1 x.1 x.2
  refine ⟨v, ?_⟩
  rintro (⟨j, J⟩ | ⟨l, q⟩)
  swap
  · rw [Sum.elim_inr, differentialAt_entryEquation]
    simp [v]
  have hup : originalValues b p (RingHom.id E) (algebraMap A E ∘
      Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) * v (restrictedArgument p l i)) =
      (Sum.elim V fun l => ∑ i, algebraMap κ E (p.φ l (Finsupp.single i 1)) * V (p.arg l i)) + s := by
    funext x
    rcases x with a | l
    · simpa [originalValues, v, v1, s] using sum_algebraMap_repr_mul b (V a)
    · simp only [originalValues, Sum.elim_inr, RingHom.id_apply, Function.comp_apply, sum_restrictedSeries_linear_coeff, Pi.add_apply, s]
      rw [← Finset.sum_add_distrib]
      have e1 : ∀ i, V (p.arg l i) = ∑ J, ∑ L, algebraMap A E (b.repr 1 J) *
          (∑ K, algebraMap A E (v1 (p.arg l i, K)) * algebraMap A E (structureConst b K J L)) * b L := fun i => by
        rw [sum_repr_one_mul_structureConst]; exact (sum_algebraMap_repr_mul b _).symm
      simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply, v, Sum.elim_inr, entryLinearForm, Equiv.symm_apply_apply,
        RingHom.id_apply, map_add]
      calc _ = ∑ i, ∑ J, ∑ L, algebraMap A E (b.repr 1 J) * (algebraMap κ E (p.φ l (Finsupp.single i 1)) *
            (algebraMap A E (t (Sum.inr ⟨l, entryEquivFin p n l (i, J, L)⟩)) +
              ∑ K, algebraMap A E (v1 (p.arg l i, K)) * algebraMap A E (structureConst b K J L))) * b L := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun (i : Fin (p.n l)) (J : Fin n) => ∑ L, _)]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [e1 i, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun L _ => by ring
  have h1 := (sum_coord_aeval_and_differentialAt b p (p.G j) (R j) (hR j) (Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0))
    (Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) * v (restrictedArgument p l i))).2
  rw [originalValues_restrictedInitialValue, hup, differentialAt_add] at h1
  have h2 := hV j
  rw [jacobian_mulVec_eq_differentialAt] at h2
  have h3 := repr_mem_of_mem_map b I (e := ∑ J, algebraMap A E (differentialAt (Sum.elim (restrictedInitialValue b p) fun l =>
      algebraMap κ A (restrictedSeries p l 0)) (R j J) (Sum.elim v fun l => ∑ i, algebraMap κ A (restrictedSeries p l (Finsupp.single i 1)) *
        v (restrictedArgument p l i)) - t (Sum.inl (j, J))) * b J) (by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    convert h2 using 1
    ring) J
  rwa [repr_sum_algebraMap_mul] at h3

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_weilRestriction_solution [Module.Finite A E] (z : MvPolynomial (Fin p.m ⊕ Fin p.r) E) :
    ∃ gs : (A →+* F) → Fin n → F, (∀ Q : MvPolynomial (Fin n) A, IsHenselFunction κ I fun π => eval₂ π (gs π) Q) ∧
      ∀ π : A →+* F, IsAdmissible I π → ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → ∀ t, p.IsSolutionAt χ t →
        eval₂ χ (Sum.elim t (p.seriesValue χ t)) z = ∑ J, gs π J * χ (b J) := by
  classical
  choose R hR using fun j => exists_eq_sum_map_mul_C b (substGenericPoint b p (p.G j))
  obtain ⟨Z, hZ⟩ := exists_eq_sum_map_mul_C b (substGenericPoint b p z)
  have hy0 : ∀ l q, entryLinearForm b p (RingHom.id A) (fun x => b.repr (p.y₀ x.1) x.2) l q ∈ I := fun l q =>
    Ideal.sum_mem _ fun K _ => I.mul_mem_right _ (repr_mem_of_mem_map b I (p.harg l _) K)
  obtain ⟨y, hy1, hy2⟩ := exists_isHenselFunction_solution (F := F) I (restrictedArity p) (restrictedArgument p) (restrictedSeries p)
    (Sum.elim (fun x => R x.1 x.2) fun x => entryEquation b p x.1 x.2) (restrictedInitialValue b p) (fun l q => hy0 _ _) (by
      rintro (⟨j, J⟩ | ⟨l, q⟩)
      · have h1 := (sum_coord_aeval_and_differentialAt b p (p.G j) (R j) (hR j) (Sum.elim (restrictedInitialValue b p) fun l => algebraMap κ A (restrictedSeries p l 0)) 0).1
        rw [originalValues_restrictedInitialValue] at h1
        have h2 := repr_mem_of_mem_map b I (h1 ▸ p.hG j) J
        rwa [repr_sum_algebraMap_mul] at h2
      · rw [Sum.elim_inr, aeval_def, eval₂_entryEquation]
        simp [restrictedInitialValue, entryLinearForm]) (exists_differentialAt_restricted_sub_mem b p R hR)
  refine ⟨fun π J => eval₂ π (valuesWithPlaceholders (restrictedArity p) (restrictedArgument p) (restrictedSeries p) π (y π)) (Z J), fun Q => ?_, fun π hπ χ hχ t ht => ?_⟩
  · convert hy1 (bind₁ Z Q) using 2 with π
    rw [← coe_eval₂Hom π (valuesWithPlaceholders _ _ _ π (y π)), eval₂Hom_bind₁]
    rfl
  obtain ⟨s1, s2⟩ := hy2 π hπ
  have hA := FiniteAlgebraCompletion.isAdmissible_map_of_finite I π hπ χ hχ
  have hχπ : ∀ a, χ (algebraMap A E a) = π a := fun a => by rw [← hχ]; rfl
  set u := valuesWithPlaceholders (restrictedArity p) (restrictedArgument p) (restrictedSeries p) π (y π) with hu
  let t' : Fin p.m → F := fun a => ∑ K, y π (Sum.inl (a, K)) * χ (b K)
  have hW : ∀ l q, y π (Sum.inr ⟨l, q⟩) = entryLinearForm b p π (fun x => y π (Sum.inl x)) l q := fun l q => by
    have := s1 (Sum.inr ⟨l, q⟩)
    rw [Sum.elim_inr, eval₂_entryEquation] at this
    exact sub_eq_zero.1 this
  have hup : originalValues b p χ u = Sum.elim t' (p.seriesValue χ t') := by
    funext x
    rcases x with a | l
    · rfl
    · have h := sum_matrixEntrySeries_eq_tsum_of_eigenvector (entryEquivFin p n l) (π.comp (algebraMap κ A)) (fun c => hπ.1 _) (p.φ l)
        (fun q => y π (Sum.inr ⟨l, q⟩)) (fun q => by
          have h1 := s2 (Sum.inr ⟨l, q⟩)
          have h2 : ‖π (restrictedInitialValue b p (Sum.inr ⟨l, q⟩))‖ < 1 := hπ.2 _ (hy0 l q)
          rw [← sub_add_cancel (y π (Sum.inr ⟨l, q⟩)) (π (restrictedInitialValue b p (Sum.inr ⟨l, q⟩)))]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2))
        (fun J => χ (b J)) (fun i => t' (p.arg l i)) (fun i J => by
          simp only [hW, entryLinearForm, Equiv.symm_apply_apply, t', Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [mul_assoc, ← map_mul, ← sum_algebraMap_structureConst_mul, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun L _ => by rw [map_mul, hχπ, mul_assoc])
        (fun J => χ (algebraMap A E (b.repr 1 J))) (by
          simp only [← map_mul, ← map_sum]; rw [sum_algebraMap_repr_mul, map_one])
      refine h.trans ?_
      simp only [Sum.elim_inr, ImplicitPresentation.seriesValue, RingHom.comp_apply, IsScalarTower.algebraMap_apply κ A E, hχπ]
  have hev : ∀ (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) (S : Fin n → MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A),
      substGenericPoint b p P = ∑ J, map (algebraMap A E) (S J) * C (b J) →
      eval₂ χ (Sum.elim t' (p.seriesValue χ t')) P = ∑ J, eval₂ π u (S J) * χ (b J) := fun P S h => by
    rw [← hup, ← eval₂_substGenericPoint, eval₂_eq_sum_eval₂_coord b χ u _ S h, hχ]
  have ht' : p.IsSolutionAt χ t' := by
    refine ⟨fun j => ?_, fun a => ?_⟩
    · rw [hev _ _ (hR j)]
      refine Finset.sum_eq_zero fun J _ => ?_
      have := s1 (Sum.inl (j, J))
      rw [Sum.elim_inl] at this
      rw [this, zero_mul]
    · have e1 : χ (p.y₀ a) = ∑ K, π (restrictedInitialValue b p (Sum.inl (a, K))) * χ (b K) := by
        conv_lhs => rw [← sum_algebraMap_repr_mul b (p.y₀ a), map_sum]
        simp only [map_mul, hχπ, restrictedInitialValue, Sum.elim_inl]
      rw [e1, ← Finset.sum_sub_distrib]
      obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℝ, θ < 1 ∧ ∀ K, ‖y π (Sum.inl (a, K)) - π (restrictedInitialValue b p (Sum.inl (a, K)))‖ ≤ θ :=
        ⟨_, (pi_norm_lt_iff one_pos).2 fun K => s2 (Sum.inl (a, K)), fun K =>
          norm_le_pi_norm (fun K => y π (Sum.inl (a, K)) - π (restrictedInitialValue b p (Sum.inl (a, K)))) K⟩
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := max θ 0) (le_max_right _ _)
        fun K _ => ?_) (max_lt hθ1 one_pos)
      rw [← sub_mul, norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hA.1 _)).trans (hθ K)).trans (le_max_left _ _)
  rw [(existsUniqueSolution_forall κ E F _ p χ hA).unique ht ht', hev _ _ hZ]

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

end WeilRestrictionSolutions
