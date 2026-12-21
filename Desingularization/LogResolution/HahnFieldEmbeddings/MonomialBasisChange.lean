module

public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
public import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts

@[expose] public section

section LaurentMonomialProducts

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {Z : Ω} (hZ : Z ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, Z ^ f i = Z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hZ]

theorem norm_term_le_norm_sum_of_isGaussTuple {K₀ : IntermediateField k (Ω)} {jT : ℕ} {T : Fin jT → Ω}
    (hT0 : ∀ i, T i ≠ 0) (hG : IsGaussTuple (normValuation (Ω)) K₀.val T (fun i => ‖T i‖₊))
    {ι : Type*} (M : Finset ι) (c : ι → K₀) (β : ι → Fin jT → ℤ) (hβ : Set.InjOn β M) (m₀ : ι)
    (hm₀ : m₀ ∈ M) :
    ‖(c m₀ : Ω) * laurentMonomial T (β m₀)‖ ≤ ‖∑ m ∈ M, (c m : Ω) * laurentMonomial T (β m)‖ := by
  classical
  let γ : Fin jT → ℤ := fun i => ∑ m ∈ M, |β m i|
  have hγ : ∀ m ∈ M, ∀ i, 0 ≤ β m i + γ i := fun m hm i => by
    have : |β m i| ≤ γ i :=
      Finset.single_le_sum (f := fun m => |β m i|) (fun _ _ => abs_nonneg _) hm
    have := neg_abs_le (β m i)
    linarith
  let d : ι → Fin jT →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun i => (β m i + γ i).toNat
  have hd : Set.InjOn d M := fun m hm m' hm' h => by
    apply hβ hm hm'
    funext i
    have := congrArg (fun f : Fin jT →₀ ℕ => (f i : ℤ)) h
    simp only [d, Finsupp.coe_equivFunOnFinite_symm] at this
    rw [Int.toNat_of_nonneg (hγ m hm i), Int.toNat_of_nonneg (hγ m' hm' i)] at this
    linarith
  let p : MvPolynomial (Fin jT) K₀ := ∑ m ∈ M, monomial (d m) (c m)
  have hcoeff : p.coeff (d m₀) = c m₀ := by
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m hm hne; rw [if_neg]; exact fun h => hne (hd hm hm₀ h)
    · intro h; exact absurd hm₀ h
  have hmon : ∀ m ∈ M, ∏ i, T i ^ (d m) i = laurentMonomial T (β m) * laurentMonomial T γ := fun m hm => by
    rw [← laurentMonomial_add hT0]
    simp only [laurentMonomial, d, Finsupp.coe_equivFunOnFinite_symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hγ m hm i), Pi.add_apply]
  have heval : eval₂ (K₀.val : K₀ →+* Ω) T p =
      (∑ m ∈ M, (c m : Ω) * laurentMonomial T (β m)) * laurentMonomial T γ := by
    simp only [p, eval₂_sum, eval₂_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), hmon m hm, mul_assoc]
    rfl
  have h1 := (norm_eq_and_le_of_isGaussTuple hG).2 p (d m₀)
  rw [hcoeff, heval, hmon m₀ hm₀, norm_mul, norm_mul] at h1
  have hγ0 : 0 < ‖laurentMonomial T γ‖ := norm_pos_iff.2 (laurentMonomial_ne_zero hT0 γ)
  rw [norm_mul]
  rw [← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 hγ0

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end LaurentMonomialProducts

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

universe u

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem laurentMonomial_sum_eq_prod_mul_prod {r c : ℕ} (v : Fin r ⊕ Fin c → Ω) (e : Fin r ⊕ Fin c → ℤ) :
    laurentMonomial v e = (∏ j, v (Sum.inl j) ^ e (Sum.inl j)) * ∏ l, v (Sum.inr l) ^ e (Sum.inr l) := by
  simp only [laurentMonomial, Fintype.prod_sum_type]

theorem laurentMonomial_sum {ι κ : Type} [Fintype ι] {u : ι → Ω} (hu : ∀ o, u o ≠ 0) (s : Finset κ) (f : κ → ι → ℤ) :
    laurentMonomial u (∑ j ∈ s, f j) = ∏ j ∈ s, laurentMonomial u (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hu, ih]

theorem prod_shifted_zpow_mul_prod_zpow {r c : ℕ} (x'' : Fin r → Ω) (ζ : Fin c → Ω) (hζ : ∀ l, ζ l ≠ 0)
    (N : ℤ) (A : Fin r → ℤ) (B : Fin c → ℤ) :
    (∏ j, (x'' j * (∏ l, ζ l) ^ N) ^ A j) * ∏ l, ζ l ^ B l =
      (∏ j, x'' j ^ A j) * ∏ l, ζ l ^ (B l + N * ∑ j, A j) := by
  have hZ : (∏ l, ζ l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hζ l
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [mul_assoc]
  congr 1
  have e1 : ∏ j, ((∏ l, ζ l) ^ N) ^ A j = (∏ l, ζ l) ^ (N * ∑ j, A j) := by
    simp only [← zpow_mul]
    rw [prod_zpow_eq_zpow_sum _ hZ, Finset.mul_sum]
  rw [e1, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← zpow_add₀ (hζ l), add_comm]

structure MonomialBasisChange {r₀ jT : ℕ} (x : Fin r₀ → Ω) (T : Fin jT → Ω) where
  r' : ℕ
  c' : ℕ
  b : Module.Basis (Fin r' ⊕ Fin c') ℤ (Fin r₀ ⊕ Fin jT → ℤ)
  hrc : r' + c' = r₀ + jT
  valIndep_smallMonomials : Desingularization.MultiplicativelyIndependentValues (normValuation (Ω)) (fun j => laurentMonomial (Sum.elim x T) (b (Sum.inl j)))
  hlt : ∀ j, normValuation (Ω) (laurentMonomial (Sum.elim x T) (b (Sum.inl j))) < 1
  heq1 : ∀ l, normValuation (Ω) (laurentMonomial (Sum.elim x T) (b (Sum.inr l))) = 1
  hpos : ∀ i j, 0 < b.repr (Pi.single (Sum.inl i) 1) (Sum.inl j)
  hmon : ∀ a, laurentMonomial (Sum.elim x T) a = laurentMonomial (fun o => laurentMonomial (Sum.elim x T) (b o)) (b.repr a)

namespace MonomialBasisChange
variable {r₀ jT : ℕ} {x : Fin r₀ → Ω} {T : Fin jT → Ω} (D : MonomialBasisChange x T)

noncomputable def unitMonomial (l : Fin D.c') : Ω := laurentMonomial (Sum.elim x T) (D.b (Sum.inr l))
noncomputable def smallMonomial (j : Fin D.r') : Ω := laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))
noncomputable def exponentSmall (i : Fin r₀) (j : Fin D.r') : ℤ := D.b.repr (Pi.single (Sum.inl i) 1) (Sum.inl j)
noncomputable def exponentUnit (i : Fin r₀) (l : Fin D.c') : ℤ := D.b.repr (Pi.single (Sum.inl i) 1) (Sum.inr l)
noncomputable def exponentShift : ℤ := ∑ i, ∑ l, |D.exponentUnit i l|
noncomputable def shiftedSmallMonomial (j : Fin D.r') : Ω := D.smallMonomial j * (∏ l, D.unitMonomial l) ^ (-D.exponentShift)
noncomputable def shiftedExponentUnit (i : Fin r₀) (l : Fin D.c') : ℤ := D.exponentUnit i l + D.exponentShift * ∑ j, D.exponentSmall i j

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem unitMonomial_ne_zero (l) : D.unitMonomial l ≠ 0 := laurentMonomial_ne_zero hu _
theorem smallMonomial_ne_zero (j) : D.smallMonomial j ≠ 0 := laurentMonomial_ne_zero hu _
theorem prod_unitMonomial_ne_zero : (∏ l, D.unitMonomial l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => D.unitMonomial_ne_zero hu l
theorem shiftedSmallMonomial_ne_zero (j) : D.shiftedSmallMonomial j ≠ 0 := mul_ne_zero (D.smallMonomial_ne_zero hu j) (zpow_ne_zero _ (D.prod_unitMonomial_ne_zero hu))

theorem smallMonomial_eq (j) : D.smallMonomial j = D.shiftedSmallMonomial j * (∏ l, D.unitMonomial l) ^ D.exponentShift := by
  rw [shiftedSmallMonomial, mul_assoc, ← zpow_add₀ (D.prod_unitMonomial_ne_zero hu), neg_add_cancel, zpow_zero, mul_one]

theorem laurentMonomial_eq_prod_mul_prod (a : Fin r₀ ⊕ Fin jT → ℤ) :
    laurentMonomial (Sum.elim x T) a = (∏ j, D.shiftedSmallMonomial j ^ D.b.repr a (Sum.inl j)) *
      ∏ l, D.unitMonomial l ^ (D.b.repr a (Sum.inr l) + D.exponentShift * ∑ j, D.b.repr a (Sum.inl j)) := by
  rw [D.hmon a, laurentMonomial_sum_eq_prod_mul_prod]
  have e : ∀ j, laurentMonomial (Sum.elim x T) (D.b (Sum.inl j)) = D.shiftedSmallMonomial j * (∏ l, D.unitMonomial l) ^ D.exponentShift :=
    fun j => D.smallMonomial_eq hu j
  simp only [e]
  exact prod_shifted_zpow_mul_prod_zpow D.shiftedSmallMonomial D.unitMonomial (D.unitMonomial_ne_zero hu) D.exponentShift _ _

theorem coord_eq_prod_mul_prod (i : Fin r₀) :
    x i = (∏ j, D.shiftedSmallMonomial j ^ D.exponentSmall i j) * ∏ l, D.unitMonomial l ^ D.shiftedExponentUnit i l := by
  have := D.laurentMonomial_eq_prod_mul_prod hu (Pi.single (Sum.inl i) 1)
  rw [laurentMonomial_single] at this
  exact this

theorem norm_unitMonomial (l) : ‖D.unitMonomial l‖ = 1 := by
  have := congrArg (fun z : ℝ≥0 => (z : ℝ)) (D.heq1 l)
  simp only [normValuation_apply, coe_nnnorm, NNReal.coe_one] at this
  exact this

theorem norm_prod_unitMonomial : ‖∏ l, D.unitMonomial l‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun l _ => D.norm_unitMonomial hu l

theorem norm_shiftedSmallMonomial (j) : ‖D.shiftedSmallMonomial j‖ = ‖D.smallMonomial j‖ := by
  rw [shiftedSmallMonomial, norm_mul, norm_zpow, D.norm_prod_unitMonomial hu, one_zpow, mul_one]

theorem norm_shiftedSmallMonomial_lt_one (j) : ‖D.shiftedSmallMonomial j‖ < 1 := by
  rw [D.norm_shiftedSmallMonomial hu]
  have := D.hlt j
  rw [normValuation_apply, ← NNReal.coe_lt_coe] at this
  simp only [coe_nnnorm, NNReal.coe_one] at this
  exact this

theorem one_le_sum_exponentSmall (hx : ∀ i, ‖x i‖ < 1) (i : Fin r₀) : 1 ≤ ∑ j, D.exponentSmall i j := by
  by_cases hr : D.r' = 0
  · exfalso
    have h1 := D.coord_eq_prod_mul_prod hu i
    have e0 : (∏ j, D.shiftedSmallMonomial j ^ D.exponentSmall i j) = 1 := by
      have : (Finset.univ : Finset (Fin D.r')) = ∅ := by
        rw [Finset.univ_eq_empty_iff]; rw [hr]; infer_instance
      rw [this, Finset.prod_empty]
    have h2 : ‖x i‖ = 1 := by
      rw [h1, e0, one_mul, norm_prod]
      exact Finset.prod_eq_one fun l _ => by rw [norm_zpow, D.norm_unitMonomial hu, one_zpow]
    exact absurd (hx i) (by rw [h2]; exact lt_irrefl 1)
  · have j0 : Fin D.r' := ⟨0, Nat.pos_of_ne_zero hr⟩
    have h1 : D.exponentSmall i j0 ≤ ∑ j, D.exponentSmall i j :=
      Finset.single_le_sum (f := fun j => D.exponentSmall i j) (fun j _ => (D.hpos i j).le) (Finset.mem_univ _)
    have h2 : 1 ≤ D.exponentSmall i j0 := D.hpos i j0
    linarith

theorem unitMonomial_mem {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k (Ω)}
    (hL : ∀ o, Sum.elim x T o ∈ L) (l) : D.unitMonomial l ∈ L := by
  unfold unitMonomial laurentMonomial; exact prod_mem fun o _ => zpow_mem (hL o) _

theorem shiftedSmallMonomial_mem {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k (Ω)}
    (hL : ∀ o, Sum.elim x T o ∈ L) (j) : D.shiftedSmallMonomial j ∈ L := by
  refine mul_mem ?_ (zpow_mem (prod_mem fun l _ => D.unitMonomial_mem hu hL l) _)
  unfold smallMonomial laurentMonomial; exact prod_mem fun o _ => zpow_mem (hL o) _

theorem multiplicativelyIndependentValues_shiftedSmallMonomial : Desingularization.MultiplicativelyIndependentValues (normValuation (Ω)) D.shiftedSmallMonomial := by
  refine ⟨D.shiftedSmallMonomial_ne_zero hu, fun a ha => D.valIndep_smallMonomials.2 a ?_⟩
  have e : ∀ j, normValuation (Ω) (D.shiftedSmallMonomial j) = normValuation (Ω) (laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))) :=
    fun j => by
      ext; simp only [normValuation_apply, coe_nnnorm]; exact D.norm_shiftedSmallMonomial hu j
  simpa only [e] using ha

end MonomialBasisChange
end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
