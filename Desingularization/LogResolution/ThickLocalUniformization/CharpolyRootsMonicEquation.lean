module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionSolution
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation

@[expose] public section

section GenericMatrixSeries

open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {κ : Type u} [Field κ] {s n k : ℕ} (e : Fin s × Fin n × Fin n ≃ Fin k)

noncomputable def genericMatrix (κ : Type u) [Field κ] (e : Fin s × Fin n × Fin n ≃ Fin k) (i : Fin s) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ) := fun J L => X (e (i, J, L))

noncomputable def genericMonomialOfList (κ : Type u) [Field κ] (e : Fin s × Fin n × Fin n ≃ Fin k) (d : Fin s →₀ ℕ) (l : List (Fin s)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ) := (l.map fun i => genericMatrix κ e i ^ d i).prod

noncomputable def genericMonomial (κ : Type u) [Field κ] (e : Fin s × Fin n × Fin n ≃ Fin k) (d : Fin s →₀ ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ) := genericMonomialOfList κ e d (List.finRange s)

def IsHomogeneousMatrix (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ)) (a : ℕ) : Prop := ∀ J L, (M J L).IsHomogeneous a

theorem isHomogeneousMatrix_one : IsHomogeneousMatrix (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ)) 0 := by
  intro J L
  rw [Matrix.one_apply]
  split_ifs
  · exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _

theorem isHomogeneousMatrix_mul {M N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ)} {a b : ℕ} (hM : IsHomogeneousMatrix M a) (hN : IsHomogeneousMatrix N b) :
    IsHomogeneousMatrix (M * N) (a + b) := by
  intro J L
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun K _ => (hM J K).mul (hN K L)

theorem isHomogeneousMatrix_genericMatrix_pow (i : Fin s) (a : ℕ) : IsHomogeneousMatrix (genericMatrix κ e i ^ a) a := by
  induction a with
  | zero => rw [pow_zero]; exact isHomogeneousMatrix_one
  | succ a ih => rw [pow_succ]; exact isHomogeneousMatrix_mul ih fun J L => isHomogeneous_X _ _

theorem isHomogeneousMatrix_genericMonomialOfList (d : Fin s →₀ ℕ) (l : List (Fin s)) : IsHomogeneousMatrix (genericMonomialOfList κ e d l) ((l.map d).sum) := by
  induction l with
  | nil => exact isHomogeneousMatrix_one
  | cons i l ih =>
    simp only [genericMonomialOfList, List.map_cons, List.prod_cons, List.sum_cons]
    exact isHomogeneousMatrix_mul (isHomogeneousMatrix_genericMatrix_pow e i _) ih

theorem isHomogeneousMatrix_genericMonomial (d : Fin s →₀ ℕ) : IsHomogeneousMatrix (genericMonomial κ e d) (∑ i, d i) := by
  rw [Fin.sum_univ_def]; exact isHomogeneousMatrix_genericMonomialOfList e d _

theorem genericMonomialOfList_eq_one_of_forall_eq_zero (d : Fin s →₀ ℕ) (l : List (Fin s)) (h : ∀ i ∈ l, d i = 0) : genericMonomialOfList κ e d l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at this ⊢
    rw [this, h i List.mem_cons_self, pow_zero, one_mul]

theorem genericMonomialOfList_single (i : Fin s) (l : List (Fin s)) (hl : l.Nodup) (hi : i ∈ l) :
    genericMonomialOfList κ e (Finsupp.single i 1) l = genericMatrix κ e i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have hn := List.nodup_cons.1 hl
    by_cases hj : j = i
    · subst hj
      have := genericMonomialOfList_eq_one_of_forall_eq_zero (κ := κ) e (Finsupp.single j 1) l fun a ha =>
        Finsupp.single_eq_of_ne (fun h => hn.1 (h ▸ ha))
      simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at this ⊢
      rw [this]; simp
    · have hi' : i ∈ l := (List.mem_cons.1 hi).resolve_left (Ne.symm hj)
      have := ih hn.2 hi'
      simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at this ⊢
      rw [this, Finsupp.single_eq_of_ne hj, pow_zero, one_mul]

noncomputable def matrixEntrySeries (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) : MvPowerSeries (Fin k) κ := fun D =>
  ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) (∑ q, D q), φ d * AddMonoidAlgebra.coeff (genericMonomial κ e d J L) D

theorem mem_finsuppAntidiag_univ_iff (N : ℕ) (d : Fin s →₀ ℕ) :
    d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) N ↔ ∑ i, d i = N := by
  simp [Finset.mem_finsuppAntidiag]

theorem matrixEntrySeries_zero (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) : matrixEntrySeries e φ J L 0 = if J = L then φ 0 else 0 := by
  unfold matrixEntrySeries
  rw [Finset.sum_eq_single 0]
  · rw [genericMonomial, genericMonomialOfList_eq_one_of_forall_eq_zero e 0 _ (fun _ _ => rfl), Matrix.one_apply]
    split_ifs <;> simp
  · intro d hd h0
    rw [mem_finsuppAntidiag_univ_iff] at hd
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
    exact absurd (Finsupp.ext fun i => (Finset.sum_eq_zero_iff.1 hd) i (Finset.mem_univ i)) h0
  · intro h; exact absurd ((mem_finsuppAntidiag_univ_iff _ _).2 (by simp)) h

theorem finsuppAntidiag_univ_one : Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) 1 =
    Finset.univ.image fun i : Fin s => Finsupp.single i 1 := by
  ext d
  rw [mem_finsuppAntidiag_univ_iff, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => d i) (by omega)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have h2 := Finset.add_sum_erase Finset.univ (fun j => d j) (Finset.mem_univ i)
    have h3 : ∑ j ∈ Finset.univ.erase i, d j = 0 := by omega
    ext j
    by_cases hj : j = i
    · subst hj; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hj]
      exact ((Finset.sum_eq_zero_iff.1 h3) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)).symm
  · rintro ⟨i, -, rfl⟩
    simp [Finsupp.single_apply]

theorem matrixEntrySeries_single (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) (q : Fin k) :
    matrixEntrySeries e φ J L (Finsupp.single q 1) = ∑ i, if e (i, J, L) = q then φ (Finsupp.single i 1) else 0 := by
  unfold matrixEntrySeries
  have h1 : ∑ q', (Finsupp.single q 1 : Fin k →₀ ℕ) q' = 1 := by simp [Finsupp.single_apply]
  rw [h1, finsuppAntidiag_univ_one, Finset.sum_image (fun a _ b _ h => Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [genericMonomial, genericMonomialOfList_single e i _ (List.nodup_finRange s) (List.mem_finRange i), genericMatrix, coeff_X']
  simp only [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  split_ifs <;> simp

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

omit [IsUltrametricDist F] [CompleteSpace F] in
theorem eval_genericMonomialOfList_mulVec_eq_smul (α : κ →+* F) (w : Fin k → F) (β : Fin n → F) (z : Fin s → F)
    (h : ∀ i J, ∑ L, w (e (i, J, L)) * β L = z i * β J) (d : Fin s →₀ ℕ) (l : List (Fin s)) :
    (eval₂Hom α w).mapMatrix (genericMonomialOfList κ e d l) *ᵥ β = (l.map fun i => z i ^ d i).prod • β := by
  have h1 : ∀ i, (eval₂Hom α w).mapMatrix (genericMatrix κ e i) *ᵥ β = z i • β := fun i => by
    funext J
    simpa [Matrix.mulVec, dotProduct, genericMatrix] using h i J
  have h2 : ∀ i a, (eval₂Hom α w).mapMatrix (genericMatrix κ e i ^ a) *ᵥ β = z i ^ a • β := fun i a => by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  induction l with
  | nil => simp [genericMonomialOfList]
  | cons i l ih =>
    simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h2, smul_smul, mul_comm]

theorem hasSum_eval_genericMonomial_matrixEntrySeries (α : κ →+* F) (hα : ∀ c, ‖α c‖ ≤ 1) (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) (w : Fin k → F)
    (hw : ∀ q, ‖w q‖ < 1) :
    HasSum (fun d : Fin s →₀ ℕ => α (φ d) * eval₂ α w (genericMonomial κ e d J L))
      (∑' D : Fin k →₀ ℕ, α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) := by
  classical
  let a : (Fin s →₀ ℕ) × (Fin k →₀ ℕ) → F := fun x =>
    α (φ x.1) * (α (AddMonoidAlgebra.coeff (genericMonomial κ e x.1 J L) x.2) * ∏ q, w q ^ x.2 q)
  have hz : ∀ x : (Fin s →₀ ℕ) × (Fin k →₀ ℕ), ∑ i, x.1 i ≠ ∑ q, x.2 q → a x = 0 := fun x hx => by
    have : AddMonoidAlgebra.coeff (genericMonomial κ e x.1 J L) x.2 = 0 :=
      (isHomogeneousMatrix_genericMonomial e x.1 J L).coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; exact Ne.symm hx)
    simp [a, this]
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ q, ‖w q‖ ≤ θ :=
    ⟨‖w‖, norm_nonneg _, (pi_norm_lt_iff one_pos).2 hw, norm_le_pi_norm w⟩
  have hb : ∀ x, ‖a x‖ ≤ θ ^ (∑ q, x.2 q) := fun x => by
    simp only [a, norm_mul, norm_prod, norm_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    have : ∏ q, ‖w q‖ ^ x.2 q ≤ ∏ q, θ ^ x.2 q :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hθ q) _
    calc _ ≤ 1 * (1 * ∏ q, θ ^ x.2 q) := by gcongr <;> first | exact hα _ | exact this
      _ = _ := by ring
  have hfin : ∀ (m N : ℕ), {d : Fin m →₀ ℕ | ∑ i, d i ≤ N}.Finite := fun m N => by
    refine (Finsupp.finite_of_degree_le (σ := Fin m) N).subset fun d hd => ?_
    simpa [Finsupp.degree_eq_sum] using hd
  have hs : Summable a := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hθ1
    rw [Filter.eventually_cofinite]
    refine ((hfin s N).prod (hfin k N)).subset fun x hx => ?_
    simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hx
    have h2 : ∑ q, x.2 q ≤ N := by
      by_contra hc
      exact absurd (hx.trans ((hb x).trans (pow_le_pow_of_le_one hθ0 hθ1.le (by omega)))) (not_le.2 hN)
    have h1 : ∑ i, x.1 i = ∑ q, x.2 q := by
      by_contra hc
      rw [hz x hc, norm_zero] at hx
      exact absurd hε (not_lt.2 hx)
    exact ⟨h1.le.trans h2, h2⟩
  have hA : HasSum (fun d : Fin s →₀ ℕ => α (φ d) * eval₂ α w (genericMonomial κ e d J L)) (∑' x, a x) := by
    refine hs.hasSum.prod_fiberwise fun d => ?_
    rw [eval₂_eq', Finset.mul_sum]
    refine hasSum_sum_of_ne_finset_zero fun D hD => ?_
    simp [a, notMem_support_iff.1 hD]
  have hB : HasSum (fun D : Fin k →₀ ℕ => α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) (∑' x, a x) := by
    have h' : HasSum (a ∘ Equiv.prodComm _ _) (∑' x, a x) := (Equiv.hasSum_iff _).2 hs.hasSum
    refine h'.prod_fiberwise fun D => ?_
    have : α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q =
        ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) (∑ q, D q), a (d, D) := by
      simp only [matrixEntrySeries, map_sum, map_mul, Finset.sum_mul, a, mul_assoc]
    rw [this]
    exact hasSum_sum_of_ne_finset_zero fun d hd => hz (d, D) (by rwa [mem_finsuppAntidiag_univ_iff] at hd)
  rw [hB.tsum_eq]; exact hA

theorem sum_matrixEntrySeries_eq_tsum_of_eigenvector (α : κ →+* F) (hα : ∀ c, ‖α c‖ ≤ 1) (φ : MvPowerSeries (Fin s) κ) (w : Fin k → F)
    (hw : ∀ q, ‖w q‖ < 1) (β : Fin n → F) (z : Fin s → F) (h : ∀ i J, ∑ L, w (e (i, J, L)) * β L = z i * β J)
    (c : Fin n → F) (hc : ∑ J, c J * β J = 1) :
    ∑ J, ∑ L, c J * (∑' D : Fin k →₀ ℕ, α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) * β L =
      ∑' d : Fin s →₀ ℕ, α (φ d) * ∏ i, z i ^ d i := by
  have h1 : HasSum (fun d : Fin s →₀ ℕ => ∑ J, ∑ L, c J * (α (φ d) * eval₂ α w (genericMonomial κ e d J L)) * β L)
      (∑ J, ∑ L, c J * (∑' D : Fin k →₀ ℕ, α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) * β L) :=
    hasSum_sum fun J _ => hasSum_sum fun L _ => ((hasSum_eval_genericMonomial_matrixEntrySeries e α hα φ J L w hw).mul_left _).mul_right _
  rw [← h1.tsum_eq]
  congr 1
  funext d
  have h2 := eval_genericMonomialOfList_mulVec_eq_smul e α w β z h d (List.finRange s)
  rw [← Fin.prod_univ_def] at h2
  have h3 : ∀ J, ∑ L, eval₂ α w (genericMonomial κ e d J L) * β L = (∏ i, z i ^ d i) * β J := fun J => by
    simpa [Matrix.mulVec, dotProduct, genericMonomial] using congrFun h2 J
  calc _ = ∑ J, c J * α (φ d) * ∑ L, eval₂ α w (genericMonomial κ e d J L) * β L := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ => by ring
    _ = α (φ d) * (∏ i, z i ^ d i) * ∑ J, c J * β J := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [h3]; ring
    _ = _ := by rw [hc, mul_one]
end

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

end GenericMatrixSeries

section WeilRestrictionSolutions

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

end WeilRestrictionSolutions

section MonicEquationOverFiniteFree

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

def HasMonicEquationOverFiniteFree (κ : Type u) [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I : Ideal A) (F : Type u)
    [NormedField F] : Prop :=
  ∀ (E : Type u) [CommRing E] [Algebra A E] [Algebra κ E] [IsScalarTower κ A E] [Module.Free A E] [Module.Finite A E]
    (g : (E →+* F) → F), IsHenselFunction κ (I.map (algebraMap A E)) g →
    ∃ (N : ℕ) (c : Fin N → (A →+* F) → F), (∀ i, IsHenselFunction κ I (c i)) ∧ ∀ π, IsAdmissible I π → ∀ z : F,
      (z ^ N + ∑ i : Fin N, c i π * z ^ (i : ℕ) = 0 ↔ ∃ χ : E →+* F, χ.comp (algebraMap A E) = π ∧ g χ = z)

end Desingularization.LogResolution.ThickLocalUniformization

end MonicEquationOverFiniteFree

open MvPolynomial
open scoped TensorProduct

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem GenericMatrixDifferential.isRoot_map_charpoly_lmul_iff (T E : Type u) {F : Type u} [CommRing T] [CommRing E] [Algebra T E] [Module.Free T E]
    [Module.Finite T E] [Field F] [IsAlgClosed F] (π : T →+* F) (g : E) (z : F) :
    ((LinearMap.charpoly (Algebra.lmul T E g)).map π).IsRoot z ↔
      ∃ χ : E →+* F, χ.comp (algebraMap T E) = π ∧ χ g = z := by
  refine ⟨Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CharpolyRingHom.exists_ringHom_eq_of_isRoot_charpoly π g z, ?_⟩
  rintro ⟨χ, rfl, rfl⟩
  have hCH : Polynomial.aeval g (LinearMap.charpoly (Algebra.lmul T E g)) = 0 := by
    have h := LinearMap.aeval_self_charpoly (Algebra.lmul T E g : E →ₗ[T] E)
    rw [Polynomial.aeval_algHom_apply] at h
    simpa using congrArg (fun f : Module.End T E => f 1) h
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hCH, map_zero]

open Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential in
theorem forallCompleteAlgClosed_hasMonicEquationOverFiniteFree (κ : Type u) [Field κ] : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ForallCompleteAlgClosed κ fun _ _ _ F _ I => HasMonicEquationOverFiniteFree κ I F := by
  classical
  intro A _ _ F _ _ _ _ I E _ _ _ _ _ _ g hg
  obtain ⟨a₀, p, z, -, hz⟩ := hg
  by_cases hA : Nontrivial A
  swap
  · rw [not_nontrivial_iff_subsingleton] at hA
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun π _ _ => ?_⟩
    have : (1 : F) = 0 := by
      rw [← map_one π, Subsingleton.elim (1 : A) 0, map_zero]
    exact absurd this one_ne_zero
  let n := Module.finrank A E
  let b : Module.Basis (Fin n) A E := Module.finBasis A E
  obtain ⟨gs, hgs, hrep⟩ := exists_weilRestriction_solution (F := F) b p z
  let R' := MvPolynomial (Fin n) A
  let E' := R' ⊗[A] E
  let γ : E' := ∑ J, (X J : R') ⊗ₜ[A] b J
  let Pc : Polynomial R' := LinearMap.charpoly (Algebra.lmul R' E' γ)
  have hm : Pc.Monic := LinearMap.charpoly_monic _
  refine ⟨Pc.natDegree, fun i π => eval₂ π (gs π) (Pc.coeff i), fun i => hgs _, fun π hπ w => ?_⟩
  let π' : R' →+* F := eval₂Hom π (gs π)
  have hroot := isRoot_map_charpoly_lmul_iff R' E' π' γ w
  have hl : w ^ Pc.natDegree + ∑ i : Fin Pc.natDegree, eval₂ π (gs π) (Pc.coeff i) * w ^ (i : ℕ) =
      (Pc.map π').eval w := by
    conv_rhs => rw [hm.as_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => eval₂ π (gs π) (Pc.coeff i) * w ^ i)]
    simp [Polynomial.eval_finsetSum, Polynomial.map_sum, π']
    rfl
  have key : ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → g χ = ∑ J, gs π J * χ (b J) := fun χ hχ => by
    have hA' := FiniteAlgebraCompletion.isAdmissible_map_of_finite I π hπ χ hχ
    obtain ⟨t, ht, -⟩ := existsUniqueSolution_forall κ E F _ p χ hA'
    rw [hz χ hA' t ht, hrep π hπ χ hχ t ht]
  have hπ'X : ∀ J, π' (X J) = gs π J := fun J => eval₂_X _ _ _
  have hπ'C : ∀ c, π' (C c) = π c := fun c => eval₂_C _ _ _
  rw [hl]
  refine Iff.trans hroot ?_
  constructor
  · rintro ⟨χ', h1, h2⟩
    have h1' : ∀ r, χ' (r ⊗ₜ[A] (1 : E)) = π' r := fun r => by
      rw [← h1]
      rfl
    let χ : E →+* F := χ'.comp (Algebra.TensorProduct.includeRight : E →ₐ[A] E').toRingHom
    have hχa : ∀ e, χ e = χ' ((1 : R') ⊗ₜ[A] e) := fun _ => rfl
    have hχ : χ.comp (algebraMap A E) = π := by
      ext c
      have e1 : (C c : R') = c • (1 : R') := by rw [smul_eq_C_mul, mul_one]
      have e2 : (1 : R') ⊗ₜ[A] algebraMap A E c = (C c : R') ⊗ₜ[A] (1 : E) := by
        rw [e1, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      show χ (algebraMap A E c) = π c
      rw [hχa, e2, h1', hπ'C]
    refine ⟨χ, hχ, ?_⟩
    rw [key χ hχ, ← h2, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have e3 : (X J : R') ⊗ₜ[A] b J = ((X J : R') ⊗ₜ[A] (1 : E)) * ((1 : R') ⊗ₜ[A] b J) := by simp
    rw [e3, map_mul, h1', hπ'X, ← hχa]
  · rintro ⟨χ, hχ, rfl⟩
    let _ : Algebra A F := π.toAlgebra
    let fa : R' →ₐ[A] F := { π' with commutes' := fun c => by
                                      exact hπ'C c }
    let ga : E →ₐ[A] F := { χ with commutes' := fun c => DFunLike.congr_fun hχ c }
    have hfa : ∀ r, fa r = π' r := fun _ => rfl
    have hga : ∀ e, ga e = χ e := fun _ => rfl
    refine ⟨(Algebra.TensorProduct.productMap fa ga).toRingHom, ?_, ?_⟩
    · refine RingHom.ext fun r => ?_
      show Algebra.TensorProduct.productMap fa ga (r ⊗ₜ[A] (1 : E)) = π' r
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, hfa]
    · rw [key χ hχ]
      show Algebra.TensorProduct.productMap fa ga γ = _
      simp only [γ, map_sum, Algebra.TensorProduct.productMap_apply_tmul, hfa, hga, hπ'X]

end Desingularization.LogResolution.ThickLocalUniformization
