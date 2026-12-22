module

public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
public import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
public import Mathlib.Algebra.DualNumber
public import Desingularization.HenselianFunctions.HenselianFunctionRingOps
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

section ClosedBallIdeal

section TruncatedGenericPoint

open MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {e m : ℕ}

def coeffVanishingIdeal (K : Type*) [CommRing K] (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) :
    Ideal (MvPolynomial (Fin e) K) where
  carrier := {p | ∀ a ∈ N, AddMonoidAlgebra.coeff p a = 0}
  add_mem' := fun {p q} hp hq a ha => by simp [MvPolynomial.coeff_add, hp a ha, hq a ha]
  zero_mem' := fun a _ => by simp
  smul_mem' := fun c {p} hp a ha => by
    classical
    simp only [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hp x.2 (hN a ha _ (by rw [← hx]; exact le_add_self)), mul_zero]

theorem mem_coeffVanishingIdeal {K : Type*} [CommRing K] {N : Finset (Fin e →₀ ℕ)} {hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N}
    {p : MvPolynomial (Fin e) K} : p ∈ coeffVanishingIdeal K N hN ↔ ∀ a ∈ N, AddMonoidAlgebra.coeff p a = 0 := Iff.rfl

theorem eval₂_sub_eval₂_mem {R S ι : Type*} [CommRing R] [CommRing S] (J : Ideal S) (φ : R →+* S) (y y' : ι → S)
    (h : ∀ i, y' i - y i ∈ J) (Q : MvPolynomial ι R) : eval₂ φ y' Q - eval₂ φ y Q ∈ J := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]
    have hsplit : eval₂ φ y' p * y' i - eval₂ φ y p * y i =
        (eval₂ φ y' p - eval₂ φ y p) * y' i + eval₂ φ y p * (y' i - y i) := by ring
    rw [hsplit]
    exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (h i))

theorem coeff_eval₂_eq_of_coeff_eq {R K ι : Type*} [CommRing R] [CommRing K] (N : Finset (Fin e →₀ ℕ))
    (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) (φ : R →+* MvPolynomial (Fin e) K) (y y' : ι → MvPolynomial (Fin e) K)
    (h : ∀ i, ∀ a ∈ N, AddMonoidAlgebra.coeff (y' i) a = AddMonoidAlgebra.coeff (y i) a) (Q : MvPolynomial ι R) (a : Fin e →₀ ℕ) (ha : a ∈ N) :
    AddMonoidAlgebra.coeff (eval₂ φ y' Q) a = AddMonoidAlgebra.coeff (eval₂ φ y Q) a := by
  have hmem := eval₂_sub_eval₂_mem (coeffVanishingIdeal K N hN) φ y y'
    (fun i => mem_coeffVanishingIdeal.2 fun b hb => by rw [MvPolynomial.coeff_sub, h i b hb, sub_self]) Q
  have h2 := mem_coeffVanishingIdeal.1 hmem a ha
  rwa [MvPolynomial.coeff_sub, sub_eq_zero] at h2

variable {A : Type u} [CommRing A]

noncomputable def truncatedPolynomial {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (x : Fin m × N → K) :
    Fin m → MvPolynomial (Fin e) K :=
  fun l => ∑ d2 : N, monomial (d2 : Fin e →₀ ℕ) (x (l, d2))

noncomputable def evalTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) :
    MvPolynomial (Fin m) (MvPolynomial (Fin e) A) →+* MvPolynomial (Fin e) (MvPolynomial (Fin m × N) A) :=
  eval₂Hom (map C) (truncatedPolynomial N fun k => X k)

theorem eval₂_coeff_evalTruncatedGenericPoint {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (ψ : A →+* K) (x : Fin m × N → K)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) :
    eval₂ ψ x (AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N Q) d1) = AddMonoidAlgebra.coeff (eval₂ (map ψ) (truncatedPolynomial N x) Q) d1 := by
  have key : (map (eval₂Hom ψ x)).comp (evalTruncatedGenericPoint (A := A) N) = eval₂Hom (map ψ) (truncatedPolynomial N x) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [evalTruncatedGenericPoint, map_map]
    · intro l
      simp [evalTruncatedGenericPoint, truncatedPolynomial, map_sum, map_monomial]
  have hc := congrArg (fun g => AddMonoidAlgebra.coeff (g Q) d1) key
  simp only [RingHom.comp_apply, coeff_map, coe_eval₂Hom] at hc
  exact hc

theorem coeff_truncatedPolynomial {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (x : Fin m × N → K) (l : Fin m)
    (a : Fin e →₀ ℕ) (ha : a ∈ N) : AddMonoidAlgebra.coeff (truncatedPolynomial N x l) a = x (l, ⟨a, ha⟩) := by
  classical
  simp only [truncatedPolynomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Subtype.ext h)
  · simp

theorem aeval_coeff_evalTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) (y : Fin m → MvPolynomial (Fin e) A)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) (hd1 : d1 ∈ N) :
    aeval (fun k : Fin m × N => AddMonoidAlgebra.coeff (y k.1) (k.2 : Fin e →₀ ℕ)) (AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N Q) d1) = AddMonoidAlgebra.coeff (aeval y Q) d1 := by
  rw [aeval_def, eval₂_coeff_evalTruncatedGenericPoint, aeval_def]
  have hm : (map (algebraMap A A) : MvPolynomial (Fin e) A →+* _) =
      algebraMap (MvPolynomial (Fin e) A) (MvPolynomial (Fin e) A) := by
    refine RingHom.ext fun p => ?_
    rw [Algebra.algebraMap_self, map_id]
    rfl
  rw [hm]
  exact coeff_eval₂_eq_of_coeff_eq N hN _ _ _ (fun l a ha => by rw [coeff_truncatedPolynomial N _ l a ha]) Q d1 hd1

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end TruncatedGenericPoint

section TruncatedJacobian

open MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {e m : ℕ}

theorem eval₂_add_of_mul_self_eq_zero {R K ι : Type*} [CommRing R] [CommRing K] [DecidableEq ι] (φ : R →+* K) (y y' : ι → K)
    (j : ι) (t : K) (ht : t * t = 0) (hy : ∀ i, y' i = y i + if i = j then t else 0) (Q : MvPolynomial ι R) :
    eval₂ φ y' Q = eval₂ φ y Q + t * eval₂ φ y (pderiv j Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]; ring
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, hp, hy i, pderiv_mul, pderiv_X, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, mul_one, if_pos rfl]
      linear_combination (eval₂ φ y (pderiv i p)) * ht
    · rw [Pi.single_eq_of_ne h, mul_zero, eval₂_zero, if_neg h]
      ring

variable {A : Type u} [CommRing A]

theorem eval₂_inlHom_inl {ι : Type*} (x : ι → A) (P : MvPolynomial ι A) :
    eval₂ (TrivSqZeroExt.inlHom A A) (fun k => TrivSqZeroExt.inl (x k)) P =
      TrivSqZeroExt.inl (aeval x P) := by
  rw [aeval_def]
  have h := eval₂_comp_left (TrivSqZeroExt.inlHom A A) (algebraMap A A) x P
  rw [Algebra.algebraMap_self, RingHom.comp_id] at h
  exact h.symm

theorem aeval_pderiv_coeff_evalTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) (hd1 : d1 ∈ N) (l : Fin m) (d2 : N) :
    aeval (fun k : Fin m × N => AddMonoidAlgebra.coeff (y₀ k.1) (k.2 : Fin e →₀ ℕ)) (pderiv (l, d2) (AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N Q) d1)) =
      if (d2 : Fin e →₀ ℕ) ≤ d1 then AddMonoidAlgebra.coeff (aeval y₀ (pderiv l Q)) (d1 - (d2 : Fin e →₀ ℕ)) else 0 := by
  classical
  set x₀ : Fin m × N → A := fun k => AddMonoidAlgebra.coeff (y₀ k.1) (k.2 : Fin e →₀ ℕ) with hx₀
  let ι := TrivSqZeroExt.inlHom A A
  let ε : DualNumber A := DualNumber.eps
  let x' : Fin m × N → DualNumber A := fun k => TrivSqZeroExt.inl (x₀ k) + if k = (l, d2) then ε else 0
  have h1 := eval₂_add_of_mul_self_eq_zero ι (fun k => TrivSqZeroExt.inl (x₀ k)) x' (l, d2) ε DualNumber.eps_mul_eps
    (fun k => rfl) (AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N Q) d1)
  rw [eval₂_inlHom_inl, eval₂_inlHom_inl, eval₂_coeff_evalTruncatedGenericPoint] at h1
  have h2 : ∀ l', truncatedPolynomial N x' l' = truncatedPolynomial N (fun k => TrivSqZeroExt.inl (x₀ k)) l' +
      if l' = l then monomial (d2 : Fin e →₀ ℕ) ε else 0 := by
    intro l'
    have hs : ∀ d3 : N, monomial (d3 : Fin e →₀ ℕ) (if ((l', d3) : Fin m × N) = (l, d2) then ε else 0) =
        if l' = l ∧ d3 = d2 then monomial (d2 : Fin e →₀ ℕ) ε else 0 := by
      intro d3
      by_cases h : l' = l ∧ d3 = d2
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg h, if_neg (by simpa [Prod.ext_iff] using h), map_zero]
    simp only [truncatedPolynomial, x', map_add, Finset.sum_add_distrib, hs]
    congr 1
    by_cases hl : l' = l
    · simp [hl]
    · simp [hl]
  have h3 : (fun l' => truncatedPolynomial N (fun k => TrivSqZeroExt.inl (x₀ k)) l') = fun l' => map ι (truncatedPolynomial N x₀ l') := by
    funext l'
    simp [truncatedPolynomial, map_sum, map_monomial, ι]
  have hsq : monomial (d2 : Fin e →₀ ℕ) ε * monomial (d2 : Fin e →₀ ℕ) ε = 0 := by
    rw [monomial_mul, DualNumber.eps_mul_eps, monomial_zero]
  have h4 := eval₂_add_of_mul_self_eq_zero (map ι) (fun l' => truncatedPolynomial N (fun k => TrivSqZeroExt.inl (x₀ k)) l') (truncatedPolynomial N x') l
    (monomial (d2 : Fin e →₀ ℕ) ε) hsq h2 Q
  have h5 : ∀ P : MvPolynomial (Fin m) (MvPolynomial (Fin e) A),
      eval₂ (map ι) (fun l' => map ι (truncatedPolynomial N x₀ l')) P = map ι (aeval (truncatedPolynomial N x₀) P) := by
    intro P
    rw [aeval_def]
    have h := eval₂_comp_left (map ι) (algebraMap (MvPolynomial (Fin e) A) (MvPolynomial (Fin e) A)) (truncatedPolynomial N x₀) P
    rw [Algebra.algebraMap_self, RingHom.comp_id] at h
    exact h.symm
  rw [h3, h5, h5] at h4
  rw [h4, MvPolynomial.coeff_add, coeff_map, coeff_monomial_mul', coeff_map] at h1
  have h6 := congrArg TrivSqZeroExt.snd h1
  have htr : ∀ a ∈ N, AddMonoidAlgebra.coeff (aeval (truncatedPolynomial N x₀) (pderiv l Q)) a = AddMonoidAlgebra.coeff (aeval y₀ (pderiv l Q)) a := by
    intro a ha
    rw [aeval_def, aeval_def]
    exact coeff_eval₂_eq_of_coeff_eq N hN _ _ _ (fun l' b hb => by rw [coeff_truncatedPolynomial N _ l' b hb]) _ a ha
  by_cases hd : (d2 : Fin e →₀ ℕ) ≤ d1
  · rw [if_pos hd] at h6 ⊢
    rw [← htr _ (hN _ hd1 _ tsub_le_self)]
    simpa [ι, ε, DualNumber.snd_mul] using h6.symm
  · rw [if_neg hd] at h6 ⊢
    simpa [ι, ε, DualNumber.snd_mul] using h6.symm

theorem det_jacobian_evalTruncatedGenericPoint_sub_one_mem (I : Ideal A) (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N)
    (G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (hjac : ∀ i l, aeval y₀ (pderiv l (G' i)) - (if i = l then 1 else 0) ∈ I.map C) :
    (Matrix.of fun (k k' : Fin m × N) => aeval (fun k : Fin m × N => AddMonoidAlgebra.coeff (y₀ k.1) (k.2 : Fin e →₀ ℕ))
      (pderiv k' (AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N (G' k.1)) (k.2 : Fin e →₀ ℕ)))).det - 1 ∈ I := by
  classical
  rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
  convert Matrix.det_one (n := Fin m × N) (R := A ⧸ I)
  ext ⟨i, d1⟩ ⟨l, d2⟩
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  rw [aeval_pderiv_coeff_evalTruncatedGenericPoint N hN y₀ (G' i) d1 d1.2 l d2]
  have hc := (mem_map_C_iff.1 (hjac i l)) ((d1 : Fin e →₀ ℕ) - d2)
  rw [MvPolynomial.coeff_sub] at hc
  by_cases hd : (d2 : Fin e →₀ ℕ) ≤ d1
  · rw [if_pos hd, Ideal.Quotient.eq.2 hc]
    by_cases hil : i = l
    · subst hil
      by_cases hdd : d1 = d2
      · subst hdd; simp [coeff_one]
      · have hne : ((d1 : Fin e →₀ ℕ) - d2) ≠ 0 := by
          intro h0
          exact hdd (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.1 h0) hd))
        simp [coeff_one, Ne.symm hne, hdd]
    · simp [hil]
  · rw [if_neg hd, map_zero]
    have hne : ¬ ((i, d1) : Fin m × N) = (l, d2) := by
      intro h
      simp only [Prod.mk.injEq] at h
      exact hd (by rw [h.2])
    rw [if_neg hne]

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end TruncatedJacobian

section ClosedBallIdeal

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_add_sub_le_pow_of_norm_succ_sub_le (a : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ∀ n, ‖a (n + 1) - a n‖ ≤ θ ^ (n + 1))
    (n k : ℕ) : ‖a (n + k) - a n‖ ≤ θ ^ (n + 1) := by
  induction k with
  | zero => simp [pow_nonneg hθ0]
  | succ k ih =>
    have e : a (n + (k + 1)) - a n = (a (n + k + 1) - a (n + k)) + (a (n + k) - a n) := by
      rw [← add_assoc]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h _).trans ?_) ih)
    exact pow_le_pow_of_le_one hθ0 hθ1 (by omega)

theorem exists_tendsto_of_norm_succ_sub_le_pow [CompleteSpace F] (a : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ n, ‖a (n + 1) - a n‖ ≤ θ ^ (n + 1)) :
    ∃ L, Tendsto a atTop (𝓝 L) ∧ ∀ n, ‖L - a n‖ ≤ θ ^ (n + 1) := by
  have hc : CauchySeq a := by
    refine cauchySeq_of_le_geometric θ θ hθ1 (fun n => ?_)
    rw [dist_eq_norm, norm_sub_rev, ← pow_succ']
    exact h n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun n => ?_⟩
  have h1 : Tendsto (fun k => a (n + k)) atTop (𝓝 L) := by
    have := hL.comp (tendsto_add_atTop_nat n)
    refine this.congr (fun k => ?_)
    simp [add_comm]
  exact le_of_tendsto ((h1.sub_const (a n)).norm)
    (Eventually.of_forall fun k => norm_add_sub_le_pow_of_norm_succ_sub_le a θ hθ0 hθ1.le h n k)

section
variable {R : Type*} [CommRing R] (χ : R →+* F) (hχ : ∀ r, ‖χ r‖ ≤ 1)

def closedBallIdeal (t : ℝ) (ht : 0 ≤ t) : Ideal R where
  carrier := {r | ‖χ r‖ ≤ t}
  add_mem' := fun {x y} hx hy => by
    show ‖χ (x + y)‖ ≤ t
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by show ‖χ 0‖ ≤ t; simpa using ht
  smul_mem' := fun c {x} hx => by
    show ‖χ (c * x)‖ ≤ t
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ c)).trans hx

theorem mem_closedBallIdeal {t : ℝ} {ht : 0 ≤ t} {r : R} : r ∈ closedBallIdeal χ hχ t ht ↔ ‖χ r‖ ≤ t := Iff.rfl

theorem closedBallIdeal_pow_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    closedBallIdeal χ hχ t ht ^ n ≤ closedBallIdeal χ hχ (t ^ n) (pow_nonneg ht n) := by
  induction n with
  | zero =>
    intro r _
    rw [mem_closedBallIdeal, pow_zero]; exact hχ r
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 (fun r hr s hs => ?_)
    rw [mem_closedBallIdeal, map_mul, norm_mul, pow_succ]
    exact mul_le_mul (ih hr) hs (norm_nonneg _) (pow_nonneg ht n)

def normLtOneIdeal : Ideal R where
  carrier := {r | ‖χ r‖ < 1}
  add_mem' := fun {x y} hx hy => by
    show ‖χ (x + y)‖ < 1
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by show ‖χ 0‖ < 1; simp
  smul_mem' := fun c {x} hx => by
    show ‖χ (c * x)‖ < 1
    rw [map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hχ c)) hx

theorem mem_normLtOneIdeal {r : R} : r ∈ normLtOneIdeal χ hχ ↔ ‖χ r‖ < 1 := Iff.rfl
end

theorem norm_eval₂_le_one {A : Type*} {σ : Type*} [CommRing A] (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (w : σ → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (q : MvPolynomial σ A) : ‖eval₂ π w q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hπ a
  | add p q hp hq =>
    rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p k hp =>
    rw [eval₂_mul, eval₂_X, norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) (hw k)

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end ClosedBallIdeal

end ClosedBallIdeal

section HenselianRestrictedPowerSeries

section JacobianNormalizedSystem

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

section
variable {B : Type*} [CommRing B] {m : ℕ}

noncomputable def jacobianNormalizedSystem (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B) :
    Fin m → MvPolynomial (Fin m) B :=
  fun i => ∑ j, C ((u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) i j) * G j

theorem aeval_jacobianNormalizedSystem (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B) (y : Fin m → B) (i : Fin m) :
    aeval y (jacobianNormalizedSystem G y₀ u i) = ∑ j, (u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) i j * aeval y (G j) := by
  simp [jacobianNormalizedSystem, map_sum]

theorem aeval_jacobianNormalizedSystem_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hG : ∀ i, aeval y₀ (G i) ∈ K) (i : Fin m) : aeval y₀ (jacobianNormalizedSystem G y₀ u i) ∈ K := by
  rw [aeval_jacobianNormalizedSystem]
  exact K.sum_mem fun j _ => K.mul_mem_left _ (hG j)

theorem aeval_pderiv_jacobianNormalizedSystem_sub_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hu : u * (Desingularization.HenselianFunctions.jacobian G y₀).det - 1 ∈ K) (i l : Fin m) :
    aeval y₀ (pderiv l (jacobianNormalizedSystem G y₀ u i)) - (if i = l then 1 else 0) ∈ K := by
  have h1 : aeval y₀ (pderiv l (jacobianNormalizedSystem G y₀ u i)) = ((u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) * Desingularization.HenselianFunctions.jacobian G y₀) i l := by
    simp [jacobianNormalizedSystem, map_sum, Matrix.mul_apply, Desingularization.HenselianFunctions.jacobian]
  rw [h1, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = l
  · simpa [h] using hu
  · simp [h]

theorem det_jacobian_jacobianNormalizedSystem_sub_one_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hu : u * (Desingularization.HenselianFunctions.jacobian G y₀).det - 1 ∈ K) : (Desingularization.HenselianFunctions.jacobian (jacobianNormalizedSystem G y₀ u) y₀).det - 1 ∈ K := by
  have := Desingularization.HenselianFunctions.HenselLemma.det_sub_det_mem K 1 (Desingularization.HenselianFunctions.jacobian (jacobianNormalizedSystem G y₀ u) y₀) (fun i l => by
    rw [Matrix.one_apply]; exact aeval_pderiv_jacobianNormalizedSystem_sub_mem K G y₀ u hu i l)
  rwa [Matrix.det_one] at this

theorem eval₂_jacobianNormalizedSystem_eq_zero {F : Type*} [CommRing F] (ρ : B →+* F) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B)
    (u : B) (y : Fin m → F) (h : ∀ j, eval₂ ρ y (G j) = 0) (i : Fin m) : eval₂ ρ y (jacobianNormalizedSystem G y₀ u i) = 0 := by
  simp [jacobianNormalizedSystem, eval₂_sum, h]
end

theorem mem_map_C_of_coeff_mem {A σ : Type*} [CommRing A] (b : MvPolynomial σ A) (J : Ideal A)
    (h : ∀ d ∈ b.support, AddMonoidAlgebra.coeff b d ∈ J) : b ∈ J.map (C : A →+* MvPolynomial σ A) :=
  mem_map_C_iff.2 fun d => by
    by_cases hd : d ∈ b.support
    · exact h d hd
    · rw [notMem_support_iff.1 hd]; exact J.zero_mem

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem tendsto_limUnder_of_sub_mem_pow [CompleteSpace F] {B : Type*} [CommRing B] (J : Ideal B) (φ : B →+ F) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hφ : ∀ n, ∀ x ∈ J ^ n, ‖φ x‖ ≤ θ ^ n) (b : ℕ → B) (hb : ∀ n, b (n + 1) - b n ∈ J ^ (n + 1)) :
    Tendsto (fun n => φ (b n)) atTop (𝓝 (limUnder atTop fun n => φ (b n))) ∧
      ∀ n, ‖limUnder atTop (fun n => φ (b n)) - φ (b n)‖ ≤ θ ^ (n + 1) := by
  obtain ⟨L, hL, hbd⟩ := exists_tendsto_of_norm_succ_sub_le_pow (fun n => φ (b n)) θ hθ0 hθ1
    (fun n => by rw [← map_sub]; exact hφ _ _ (hb n))
  rw [hL.limUnder_eq]
  exact ⟨hL, hbd⟩

theorem tendsto_eval₂ {R ι : Type*} [CommRing R] (φ : R →+* F) (Q : MvPolynomial ι R) (v : ℕ → ι → F)
    (y : ι → F) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => eval₂ φ (v n) Q) atTop (𝓝 (eval₂ φ y Q)) := by
  have := ((MvPolynomial.continuous_eval (map φ Q)).tendsto y).comp (tendsto_pi_nhds.2 hv)
  simpa [Function.comp_def, eval_map] using this

theorem tendsto_zero_of_norm_le_pow (g : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (h : ∀ n, ‖g n‖ ≤ θ ^ (n + 1)) :
    Tendsto g atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => θ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero_norm h h2

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end JacobianNormalizedSystem

section CoefficientConvergence

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem exists_span_le_closedBallIdeal (I : Ideal A) (s : Finset A) (hs : ∀ g ∈ s, g ∈ I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ∃ θ : ℝ, ∃ h0 : 0 ≤ θ, θ < 1 ∧ Ideal.span (s : Set A) ≤ closedBallIdeal π hπ.1 θ h0 := by
  refine ⟨((s.sup fun g => ‖π g‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, Ideal.span_le.2 fun g hg => ?_⟩
  · have : s.sup (fun g => ‖π g‖₊) < 1 := (Finset.sup_lt_iff (by norm_num)).2 fun g hg => by
      have := hπ.2 g (hs g hg)
      rw [← NNReal.coe_lt_coe, coe_nnnorm]
      simpa using this
    exact_mod_cast this
  · show ‖π g‖ ≤ _
    have := Finset.le_sup (f := fun g => ‖π g‖₊) (Finset.mem_coe.1 hg)
    rw [← coe_nnnorm]
    exact_mod_cast this

theorem norm_coeff_le_pow_of_mem_map_pow (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (n : ℕ) (x : MvPolynomial (Fin e) A)
    (hx : x ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) (d : Fin e →₀ ℕ) : ‖π (AddMonoidAlgebra.coeff x d)‖ ≤ θ ^ n := by
  rw [← Ideal.map_pow] at hx
  have h1 := mem_map_C_iff.1 hx d
  exact (mem_closedBallIdeal π hπ1).1 (closedBallIdeal_pow_le π hπ1 θ h0 n (Ideal.pow_right_mono hb n h1))

theorem norm_eval₂Hom_le_pow_of_mem_map_pow (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (n : ℕ) (x : MvPolynomial (Fin e) A)
    (hx : x ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) : ‖eval₂Hom π σ x‖ ≤ θ ^ n := by
  have hρ1 : ∀ b, ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂_le_one π hπ1 σ hσ b
  have hJ : I₀.map (C : A →+* MvPolynomial (Fin e) A) ≤ closedBallIdeal (eval₂Hom π σ) hρ1 θ h0 :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, mem_closedBallIdeal, eval₂Hom_C]; exact hb ha
  exact (mem_closedBallIdeal _ hρ1).1 (closedBallIdeal_pow_le _ hρ1 θ h0 n (Ideal.pow_right_mono hJ n hx))

theorem isAdmissible_eval₂Hom (I : Ideal A) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) (eval₂Hom π σ) := by
  have hρ1 : ∀ b, ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂_le_one π hπ.1 σ hσ b
  refine ⟨hρ1, fun b hb => ?_⟩
  have : I.map (C : A →+* MvPolynomial (Fin e) A) ≤ normLtOneIdeal (eval₂Hom π σ) hρ1 :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, mem_normLtOneIdeal, eval₂Hom_C]; exact hπ.2 a ha
  exact (mem_normLtOneIdeal _ hρ1).1 (this hb)

theorem tendsto_coeff_limUnder_of_sub_mem_pow [CompleteSpace F] (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (b : ℕ → MvPolynomial (Fin e) A)
    (hbi : ∀ n, b (n + 1) - b n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) (d : Fin e →₀ ℕ) :
    Tendsto (fun n => π (AddMonoidAlgebra.coeff (b n) d)) atTop (𝓝 (limUnder atTop fun n => π (AddMonoidAlgebra.coeff (b n) d))) ∧
      ∀ n, ‖limUnder atTop (fun n => π (AddMonoidAlgebra.coeff (b n) d)) - π (AddMonoidAlgebra.coeff (b n) d)‖ ≤ θ ^ (n + 1) :=
  tendsto_limUnder_of_sub_mem_pow _ (AddMonoidHom.mk' (fun x => π (AddMonoidAlgebra.coeff x d)) (fun x y => by simp)) θ h0 hθ1
    (fun n x hx => norm_coeff_le_pow_of_mem_map_pow π hπ1 I₀ θ h0 hb n x hx d) b hbi

theorem tendsto_eval₂Hom_limUnder_of_sub_mem_pow [CompleteSpace F] (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (b : ℕ → MvPolynomial (Fin e) A)
    (hbi : ∀ n, b (n + 1) - b n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) :
    Tendsto (fun n => eval₂Hom π σ (b n)) atTop (𝓝 (limUnder atTop fun n => eval₂Hom π σ (b n))) ∧
      ∀ n, ‖limUnder atTop (fun n => eval₂Hom π σ (b n)) - eval₂Hom π σ (b n)‖ ≤ θ ^ (n + 1) :=
  tendsto_limUnder_of_sub_mem_pow _ (eval₂Hom π σ).toAddMonoidHom θ h0 hθ1
    (fun n x hx => norm_eval₂Hom_le_pow_of_mem_map_pow π hπ1 I₀ θ h0 hb σ hσ n x hx) b hbi

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end CoefficientConvergence

section RestrictedPowerSeriesSums

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem tendsto_cofinite_zero_of_norm_sub_coeff_le (π : A →+* F) (c : (Fin e →₀ ℕ) → F) (P : ℕ → MvPolynomial (Fin e) A) (θ : ℝ)
    (hθ1 : θ < 1) (hb : ∀ n d, ‖c d - π (AddMonoidAlgebra.coeff (P n) d)‖ ≤ θ ^ (n + 1)) (h0 : 0 ≤ θ) :
    Tendsto c cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hθ1
  refine Filter.eventually_cofinite.2 ((P n).support.finite_toSet.subset fun d hd => ?_)
  by_contra hns
  apply hd
  have h1 := hb n d
  rw [notMem_support_iff.1 hns, map_zero, sub_zero] at h1
  rw [dist_zero_right]
  exact lt_of_le_of_lt (h1.trans (pow_le_pow_of_le_one h0 hθ1.le (Nat.le_succ n))) hn

theorem hasSum_coeff_mul_prod_pow (π : A →+* F) (σ : Fin e → F) (P : MvPolynomial (Fin e) A) :
    HasSum (fun d => π (AddMonoidAlgebra.coeff P d) * ∏ i, σ i ^ d i) (eval₂Hom π σ P) := by
  rw [coe_eval₂Hom, eval₂_eq']
  exact hasSum_sum_of_ne_finset_zero fun d hd => by rw [notMem_support_iff.1 hd, map_zero, zero_mul]

theorem norm_prod_pow_le_one (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (d : Fin e →₀ ℕ) : ‖∏ i, σ i ^ d i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hσ i))

theorem hasSum_of_tendsto_eval₂Hom [CompleteSpace F] (π : A →+* F) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (c : (Fin e →₀ ℕ) → F) (P : ℕ → MvPolynomial (Fin e) A) (θ : ℝ) (h0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hb : ∀ n d, ‖c d - π (AddMonoidAlgebra.coeff (P n) d)‖ ≤ θ ^ (n + 1)) (L : F)
    (hL : Tendsto (fun n => eval₂Hom π σ (P n)) atTop (𝓝 L)) :
    HasSum (fun d => c d * ∏ i, σ i ^ d i) L := by
  have hc := tendsto_cofinite_zero_of_norm_sub_coeff_le π c P θ hθ1 hb h0
  have hsum : Summable fun d => c d * ∏ i, σ i ^ d i := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) hc
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one σ hσ d)
  have hT : Tendsto (fun n => eval₂Hom π σ (P n)) atTop (𝓝 (∑' d, c d * ∏ i, σ i ^ d i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hθ1).comp (tendsto_add_atTop_nat 1))
    have hf := hasSum_coeff_mul_prod_pow π σ (P n)
    rw [norm_sub_rev, ← hf.tsum_eq, ← hsum.tsum_sub hf.summable]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg h0 _) (fun d => ?_)
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one σ hσ d)).trans (hb n d)
  rw [tendsto_nhds_unique hL hT]
  exact hsum.hasSum

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end RestrictedPowerSeriesSums

section ApproximateSolutions

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem tendsto_eval₂Hom_aeval_of_approximateSolutions (I I₀ : Ideal A) (f : (MvPolynomial (Fin e) A →+* F) → F) {m : ℕ}
    (G G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (z : MvPolynomial (Fin m) (MvPolynomial (Fin e) A))
    (hfz : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y,
      (∀ i, eval₂ ρ y (G i) = 0) ∧ (∀ i, ‖y i - ρ (y₀ i)‖ < 1) → f ρ = eval₂ ρ y z)
    (hex : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∃ y,
      (∀ i, eval₂ ρ y (G i) = 0) ∧ ∀ i, ‖y i - ρ (y₀ i)‖ < 1)
    (hsol : ∀ ρ : MvPolynomial (Fin e) A →+* F, ∀ y, (∀ j, eval₂ ρ y (G j) = 0) → ∀ i, eval₂ ρ y (G' i) = 0)
    (huniq : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y y', (∀ i, eval₂ ρ y (G' i) = 0) →
      (∀ i, ‖y i - ρ (y₀ i)‖ < 1) → (∀ i, eval₂ ρ y' (G' i) = 0) → (∀ i, ‖y' i - ρ (y₀ i)‖ < 1) → y = y')
    (Y : ℕ → Fin m → MvPolynomial (Fin e) A)
    (hY : ∀ n, (∀ i, aeval (Y n) (G' i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) ∧
      (∀ i, Y n i - y₀ i ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A)) ∧
      ∀ i, Y (n + 1) i - Y n i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1))
    (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (θ : ℝ) (h0 : 0 ≤ θ) (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ.1 θ h0)
    (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Tendsto (fun n => eval₂Hom π σ (aeval (Y n) z)) atTop (𝓝 (f (eval₂Hom π σ))) := by
  set ρ := eval₂Hom π σ with hρdef
  have hρ : Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ := isAdmissible_eval₂Hom I π hπ σ hσ
  have hvl := fun l => tendsto_eval₂Hom_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb σ hσ (fun n => Y n l) (fun n => (hY n).2.2 l)
  set yσ : Fin m → F := fun l => limUnder atTop fun n => ρ (Y n l) with hyσ
  have ev : ∀ (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) n,
      eval₂ ρ (fun l => ρ (Y n l)) Q = ρ (aeval (Y n) Q) := fun Q n => Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval ρ (Y n) Q
  have hT : ∀ Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A),
      Tendsto (fun n => ρ (aeval (Y n) Q)) atTop (𝓝 (eval₂ ρ yσ Q)) := by
    intro Q
    have := tendsto_eval₂ ρ Q (fun n l => ρ (Y n l)) yσ (fun l => (hvl l).1)
    simpa only [ev] using this
  have hsolσ : ∀ i, eval₂ ρ yσ (G' i) = 0 := by
    intro i
    refine tendsto_nhds_unique (hT (G' i)) (tendsto_zero_of_norm_le_pow _ θ h0 hθ1 (fun n => ?_))
    exact norm_eval₂Hom_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb σ hσ (n + 1) _ ((hY n).1 i)
  have hnear : ∀ l, ‖yσ l - ρ (y₀ l)‖ < 1 := by
    intro l
    have h1 := (hvl l).2 0
    have h2 := norm_eval₂Hom_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb σ hσ 1 _ (by rw [pow_one]; exact (hY 0).2.1 l)
    have hsplit : yσ l - ρ (y₀ l) = (yσ l - ρ (Y 0 l)) + ρ (Y 0 l - y₀ l) := by
      rw [map_sub]; ring
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt h1 (by rw [zero_add, pow_one]; exact hθ1)
    · exact lt_of_le_of_lt h2 (by rw [pow_one]; exact hθ1)
  obtain ⟨y, hy⟩ := hex ρ hρ
  have hyy : y = yσ := huniq ρ hρ y yσ (hsol ρ y hy.1) hy.2 hsolσ hnear
  rw [hfz ρ hρ y hy, hyy]
  exact hT z

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end ApproximateSolutions

section LimitHenselianFunction

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem isHenselianFunctionWithResidue_limUnder_coeff (I I₀ : Ideal A)
    (hθ : ∀ (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), ∃ θ : ℝ, ∃ h0 : 0 ≤ θ, θ < 1 ∧ I₀ ≤ closedBallIdeal π hπ.1 θ h0)
    {m : ℕ} (G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (z : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (b₀ : MvPolynomial (Fin e) A)
    (hG' : ∀ i, aeval y₀ (G' i) ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (hjac : ∀ i l, aeval y₀ (pderiv l (G' i)) - (if i = l then 1 else 0) ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (hz : aeval y₀ z - b₀ ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (Y : ℕ → Fin m → MvPolynomial (Fin e) A)
    (hY : ∀ n, (∀ i, aeval (Y n) (G' i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) ∧
      (∀ i, Y n i - y₀ i ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A)) ∧
      ∀ i, Y (n + 1) i - Y n i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1))
    (d : Fin e →₀ ℕ) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π : A →+* F => limUnder atTop fun n => π (AddMonoidAlgebra.coeff (aeval (Y n) z) d)) (b₀.coeff d) := by
  classical
  set N : Finset (Fin e →₀ ℕ) := Finset.Iic d with hNdef
  have hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N := fun a ha b hb => Finset.mem_Iic.2 (hb.trans (Finset.mem_Iic.1 ha))
  have hdN : d ∈ N := Finset.mem_Iic.2 le_rfl
  let Gw : Fin m × N → MvPolynomial (Fin m × N) A := fun k => AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N (G' k.1)) (k.2 : Fin e →₀ ℕ)
  let y₀w : Fin m × N → A := fun k => AddMonoidAlgebra.coeff (y₀ k.1) (k.2 : Fin e →₀ ℕ)
  let zw : MvPolynomial (Fin m × N) A := AddMonoidAlgebra.coeff (evalTruncatedGenericPoint N z) d
  have hGw : ∀ k, aeval y₀w (Gw k) ∈ I := fun k => by
    simp only [Gw, y₀w]
    rw [aeval_coeff_evalTruncatedGenericPoint N hN y₀ (G' k.1) k.2 k.2.2]
    exact mem_map_C_iff.1 (hG' k.1) _
  have hJw : ∃ u : A, u * (Matrix.of fun i j => aeval y₀w (pderiv j (Gw i))).det - 1 ∈ I :=
    ⟨1, by rw [one_mul]; exact det_jacobian_evalTruncatedGenericPoint_sub_one_mem I N hN G' y₀ hjac⟩
  obtain ⟨q, eq, hq0, hqsol⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.exists_of_fintype_of_jacobian_unit (F := F) (I := I) Gw y₀w hGw hJw
  refine ⟨q, rename eq zw, ?_, ?_⟩
  · rw [aeval_rename]
    have : q.y₀ ∘ eq = y₀w := funext hq0
    rw [this]
    simp only [zw, y₀w]
    rw [aeval_coeff_evalTruncatedGenericPoint N hN y₀ z d hdN, ← MvPolynomial.coeff_sub]
    exact mem_map_C_iff.1 hz d
  · intro π hπ y hy
    show (limUnder atTop fun n => π (AddMonoidAlgebra.coeff (aeval (Y n) z) d)) = _
    obtain ⟨θ, h0, hθ1, hb⟩ := hθ π hπ
    have hYl := fun k : Fin m × N =>
      tendsto_coeff_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb (fun n => Y n k.1) (fun n => (hY n).2.2 k.1) (k.2 : Fin e →₀ ℕ)
    set X : Fin m × N → F := fun k => limUnder atTop fun n => π (AddMonoidAlgebra.coeff (Y n k.1) (k.2 : Fin e →₀ ℕ)) with hX
    have ev : ∀ (W : MvPolynomial (Fin m × N) A) n,
        eval₂ π (fun k' : Fin m × N => π (AddMonoidAlgebra.coeff (Y n k'.1) (k'.2 : Fin e →₀ ℕ))) W =
          π (aeval (fun k' : Fin m × N => AddMonoidAlgebra.coeff (Y n k'.1) (k'.2 : Fin e →₀ ℕ)) W) :=
      fun W n => Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval π (fun k' : Fin m × N => AddMonoidAlgebra.coeff (Y n k'.1) (k'.2 : Fin e →₀ ℕ)) W
    have hT : ∀ W : MvPolynomial (Fin m × N) A, Tendsto
        (fun n => π (aeval (fun k' : Fin m × N => AddMonoidAlgebra.coeff (Y n k'.1) (k'.2 : Fin e →₀ ℕ)) W)) atTop
        (𝓝 (eval₂ π X W)) := by
      intro W
      have := tendsto_eval₂ π W (fun n k' => π (AddMonoidAlgebra.coeff (Y n k'.1) (k'.2 : Fin e →₀ ℕ))) X (fun k' => (hYl k').1)
      simpa only [ev] using this
    have hXsol : ∀ k, eval₂ π X (Gw k) = 0 := by
      intro k
      refine tendsto_nhds_unique (hT (Gw k)) (tendsto_zero_of_norm_le_pow _ θ h0 hθ1 (fun n => ?_))
      simp only [Gw]
      rw [aeval_coeff_evalTruncatedGenericPoint N hN (Y n) (G' k.1) k.2 k.2.2]
      exact norm_coeff_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb (n + 1) _ ((hY n).1 k.1) _
    have hXnear : ∀ k, ‖X k - π (y₀w k)‖ < 1 := by
      intro k
      have h1 := (hYl k).2 0
      have h2 := norm_coeff_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb 1 _ (by rw [pow_one]; exact (hY 0).2.1 k.1) (k.2 : Fin e →₀ ℕ)
      have hsplit : X k - π (y₀w k) = (X k - π (AddMonoidAlgebra.coeff (Y 0 k.1) (k.2 : Fin e →₀ ℕ))) +
          π (AddMonoidAlgebra.coeff (Y 0 k.1 - y₀ k.1) (k.2 : Fin e →₀ ℕ)) := by
        rw [MvPolynomial.coeff_sub, map_sub]; simp only [y₀w]; ring
      rw [hsplit]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt h1 (by rw [zero_add, pow_one]; exact hθ1)
      · exact lt_of_le_of_lt h2 (by rw [pow_one]; exact hθ1)
    have hX' : q.IsHenselSolution π (X ∘ eq.symm) := (hqsol π _).2
      ⟨fun k => by simpa [Function.comp_def] using hXsol k, fun k => by simpa using hXnear k⟩
    obtain ⟨y', -, huniq⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution q π hπ
    have hyX : y = X ∘ eq.symm := (huniq y hy).trans (huniq _ hX').symm
    rw [hyX, eval₂_rename]
    have hc : (X ∘ eq.symm) ∘ eq = X := by funext k; simp
    rw [hc]
    have := hT zw
    simp only [zw] at this
    simp only [aeval_coeff_evalTruncatedGenericPoint N hN _ z d hdN] at this
    exact this.limUnder_eq

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end LimitHenselianFunction

section HenselianRestrictedPowerSeries

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.PushedBall.TateAlgebraHensel

theorem henselianFunctionIsRestrictedPowerSeries : HenselianFunctionIsRestrictedPowerSeries.{u} := by
  intro A _ I F _ _ _ e f b₀ hf
  classical
  obtain ⟨p, z, hz, hfz⟩ := hf
  obtain ⟨u, hu⟩ := p.hJ
  set G' := jacobianNormalizedSystem p.G p.y₀ u with hG'
  have hG'I : ∀ i, aeval p.y₀ (G' i) ∈ I.map (C : A →+* MvPolynomial (Fin e) A) :=
    aeval_jacobianNormalizedSystem_mem _ p.G p.y₀ u p.hG
  have hjacI := aeval_pderiv_jacobianNormalizedSystem_sub_mem (I.map (C : A →+* MvPolynomial (Fin e) A)) p.G p.y₀ u hu
  have hdetI := det_jacobian_jacobianNormalizedSystem_sub_one_mem (I.map (C : A →+* MvPolynomial (Fin e) A)) p.G p.y₀ u hu
  let s : Finset A := (Finset.univ.biUnion fun i => (aeval p.y₀ (G' i)).support.image
      fun d => AddMonoidAlgebra.coeff (aeval p.y₀ (G' i)) d) ∪
    ((Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1).support.image fun d => AddMonoidAlgebra.coeff ((Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1) d
  let I₀ : Ideal A := Ideal.span (s : Set A)
  have hsI : ∀ g ∈ s, g ∈ I := by
    intro g hg
    simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hg
    rcases hg with ⟨i, -, d, -, rfl⟩ | ⟨d, -, rfl⟩
    · exact mem_map_C_iff.1 (hG'I i) d
    · exact mem_map_C_iff.1 hdetI d
  have hG'0 : ∀ i, aeval p.y₀ (G' i) ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A) := fun i =>
    mem_map_C_of_coeff_mem _ _ fun d hd => Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)))
  have hdet0 : (Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1 ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A) :=
    mem_map_C_of_coeff_mem _ _ fun d hd => Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hd)))
  obtain ⟨Y, hY⟩ :=
    Desingularization.HenselianFunctions.HenselLemma.exists_newton_sequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) G' 1 isUnit_one p.y₀ hdet0 hG'0
  have hθ : ∀ (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), ∃ θ : ℝ, ∃ h0 : 0 ≤ θ,
      θ < 1 ∧ I₀ ≤ closedBallIdeal π hπ.1 θ h0 :=
    fun π hπ => exists_span_le_closedBallIdeal I s hsI π hπ
  let p' : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot (MvPolynomial (Fin e) A) (I.map (C : A →+* MvPolynomial (Fin e) A)) :=
    { m := p.m, G := G', y₀ := p.y₀, hG := hG'I, hJ := ⟨1, by rw [one_mul]; exact hdetI⟩ }
  have huniq : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ →
      ∀ y y', (∀ i, eval₂ ρ y (G' i) = 0) → (∀ i, ‖y i - ρ (p.y₀ i)‖ < 1) →
      (∀ i, eval₂ ρ y' (G' i) = 0) → (∀ i, ‖y' i - ρ (p.y₀ i)‖ < 1) → y = y' := by
    intro ρ hρ y y' h1 h2 h3 h4
    obtain ⟨w, -, hw⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p' ρ hρ
    exact (hw y ⟨h1, h2⟩).trans (hw y' ⟨h3, h4⟩).symm
  have hex : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∃ y,
      (∀ i, eval₂ ρ y (p.G i) = 0) ∧ ∀ i, ‖y i - ρ (p.y₀ i)‖ < 1 := fun ρ hρ =>
    (Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p ρ hρ).exists
  refine ⟨fun π d => limUnder atTop fun n => π (AddMonoidAlgebra.coeff (aeval (Y n) z) d),
    fun d => isHenselianFunctionWithResidue_limUnder_coeff I I₀ hθ G' p.y₀ z b₀ hG'I hjacI hz Y hY d, fun π hπ => ?_⟩
  obtain ⟨θ, h0, hθ1, hb⟩ := hθ π hπ
  have hP : ∀ n, aeval (Y (n + 1)) z - aeval (Y n) z ∈
      (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1) :=
    fun n => Desingularization.HenselianFunctions.HenselLemma.aeval_sub_aeval_mem _ (Y n) (Y (n + 1)) (hY n).2.2 z
  have hcl := fun d => tendsto_coeff_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb (fun n => aeval (Y n) z) hP d
  have hbd : ∀ n d, ‖(limUnder atTop fun n => π (AddMonoidAlgebra.coeff (aeval (Y n) z) d)) -
      π (AddMonoidAlgebra.coeff (aeval (Y n) z) d)‖ ≤ θ ^ (n + 1) := fun n d => (hcl d).2 n
  refine ⟨fun d => ?_, tendsto_cofinite_zero_of_norm_sub_coeff_le π _ _ θ hθ1 hbd h0, fun σ hσ => ?_⟩
  · have h1 := hbd 0 d
    have h2 := hπ.1 (AddMonoidAlgebra.coeff (aeval (Y 0) z) d)
    have e0 := IsUltrametricDist.norm_add_le_max
      ((limUnder atTop fun n => π (AddMonoidAlgebra.coeff (aeval (Y n) z) d)) - π (AddMonoidAlgebra.coeff (aeval (Y 0) z) d))
      (π (AddMonoidAlgebra.coeff (aeval (Y 0) z) d))
    rw [sub_add_cancel] at e0
    refine e0.trans (max_le (h1.trans ?_) h2)
    rw [zero_add, pow_one]; exact hθ1.le
  · exact hasSum_of_tendsto_eval₂Hom π σ hσ _ _ θ h0 hθ1 hbd _
      (tendsto_eval₂Hom_aeval_of_approximateSolutions I I₀ f p.G G' p.y₀ z (fun ρ hρ y hy => hfz ρ hρ y hy) hex
        (fun ρ y h => eval₂_jacobianNormalizedSystem_eq_zero ρ p.G p.y₀ u y h) huniq Y hY π hπ θ h0 hθ1 hb σ hσ)

end Desingularization.LogResolution.PushedBall

end HenselianRestrictedPowerSeries

end HenselianRestrictedPowerSeries

open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace IsPresentedFunction
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

end IsPresentedFunction
open Desingularization.LogResolution.PushedBall.IsPresentedFunction Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem presentedFunctionTateExpansion_of_forall_field (hT : ∀ (κ : Type u) [Field κ], HenselianFunctions.HasRestrictedPowerSeriesExpansion κ) : PresentedFunctionTateExpansion.{u} := by
  intro A _ g I F _ _ _ e f b₀ hf
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    obtain ⟨c, h1, h2⟩ := hT g A I F e f b₀ (overField_of_ground_le_range g (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩) hf)
    exact ⟨c, fun d => (iff_overGroundField_of_isGround h).2 (h1 d), h2⟩
  · obtain ⟨c, h1, h2⟩ := henselianFunctionIsRestrictedPowerSeries A I F e f b₀
      ((iff_isHenselianFunctionWithResidue_of_not_isGround fun h' => h ((isGround_map_iff _ (C_injective _ _)).1 h')).1 hf)
    exact ⟨c, fun d => of_isHenselianFunctionWithResidue (h1 d), h2⟩

end Desingularization.LogResolution.PushedBall
