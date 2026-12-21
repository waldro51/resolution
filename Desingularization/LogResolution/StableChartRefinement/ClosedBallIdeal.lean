module

public import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
public import Mathlib.Algebra.DualNumber

@[expose] public section

section TruncatedGenericPoint

open MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {e m : ℕ}

def coeffVanishingIdeal (K : Type*) [CommRing K] (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) :
    Ideal (MvPolynomial (Fin e) K) where
  carrier := {p | ∀ a ∈ N, coeff a p = 0}
  add_mem' := fun {p q} hp hq a ha => by simp [coeff_add, hp a ha, hq a ha]
  zero_mem' := fun a _ => by simp
  smul_mem' := fun c {p} hp a ha => by
    classical
    simp only [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hp x.2 (hN a ha _ (by rw [← hx]; exact le_add_self)), mul_zero]

theorem mem_coeffVanishingIdeal {K : Type*} [CommRing K] {N : Finset (Fin e →₀ ℕ)} {hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N}
    {p : MvPolynomial (Fin e) K} : p ∈ coeffVanishingIdeal K N hN ↔ ∀ a ∈ N, coeff a p = 0 := Iff.rfl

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
    (h : ∀ i, ∀ a ∈ N, coeff a (y' i) = coeff a (y i)) (Q : MvPolynomial ι R) (a : Fin e →₀ ℕ) (ha : a ∈ N) :
    coeff a (eval₂ φ y' Q) = coeff a (eval₂ φ y Q) := by
  have hmem := eval₂_sub_eval₂_mem (coeffVanishingIdeal K N hN) φ y y'
    (fun i => mem_coeffVanishingIdeal.2 fun b hb => by rw [coeff_sub, h i b hb, sub_self]) Q
  have h2 := mem_coeffVanishingIdeal.1 hmem a ha
  rwa [coeff_sub, sub_eq_zero] at h2

variable {A : Type u} [CommRing A]

noncomputable def truncatedPolynomial {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (x : Fin m × N → K) :
    Fin m → MvPolynomial (Fin e) K :=
  fun l => ∑ d2 : N, monomial (d2 : Fin e →₀ ℕ) (x (l, d2))

noncomputable def evalTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) :
    MvPolynomial (Fin m) (MvPolynomial (Fin e) A) →+* MvPolynomial (Fin e) (MvPolynomial (Fin m × N) A) :=
  eval₂Hom (map C) (truncatedPolynomial N fun k => X k)

theorem eval₂_coeff_evalTruncatedGenericPoint {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (ψ : A →+* K) (x : Fin m × N → K)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) :
    eval₂ ψ x (coeff d1 (evalTruncatedGenericPoint N Q)) = coeff d1 (eval₂ (map ψ) (truncatedPolynomial N x) Q) := by
  have key : (map (eval₂Hom ψ x)).comp (evalTruncatedGenericPoint (A := A) N) = eval₂Hom (map ψ) (truncatedPolynomial N x) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [evalTruncatedGenericPoint, map_map]
    · intro l
      simp [evalTruncatedGenericPoint, truncatedPolynomial, map_sum, map_monomial]
  have hc := congrArg (fun g => coeff d1 (g Q)) key
  simp only [RingHom.comp_apply, coeff_map, coe_eval₂Hom] at hc
  exact hc

theorem coeff_truncatedPolynomial {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (x : Fin m × N → K) (l : Fin m)
    (a : Fin e →₀ ℕ) (ha : a ∈ N) : coeff a (truncatedPolynomial N x l) = x (l, ⟨a, ha⟩) := by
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
    aeval (fun k : Fin m × N => coeff (k.2 : Fin e →₀ ℕ) (y k.1)) (coeff d1 (evalTruncatedGenericPoint N Q)) = coeff d1 (aeval y Q) := by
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
    aeval (fun k : Fin m × N => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1)) (pderiv (l, d2) (coeff d1 (evalTruncatedGenericPoint N Q))) =
      if (d2 : Fin e →₀ ℕ) ≤ d1 then coeff (d1 - (d2 : Fin e →₀ ℕ)) (aeval y₀ (pderiv l Q)) else 0 := by
  classical
  set x₀ : Fin m × N → A := fun k => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1) with hx₀
  let ι := TrivSqZeroExt.inlHom A A
  let ε : DualNumber A := DualNumber.eps
  let x' : Fin m × N → DualNumber A := fun k => TrivSqZeroExt.inl (x₀ k) + if k = (l, d2) then ε else 0
  have h1 := eval₂_add_of_mul_self_eq_zero ι (fun k => TrivSqZeroExt.inl (x₀ k)) x' (l, d2) ε DualNumber.eps_mul_eps
    (fun k => rfl) (coeff d1 (evalTruncatedGenericPoint N Q))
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
  rw [h4, coeff_add, coeff_map, coeff_monomial_mul', coeff_map] at h1
  have h6 := congrArg TrivSqZeroExt.snd h1
  have htr : ∀ a ∈ N, coeff a (aeval (truncatedPolynomial N x₀) (pderiv l Q)) = coeff a (aeval y₀ (pderiv l Q)) := by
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
    (Matrix.of fun (k k' : Fin m × N) => aeval (fun k : Fin m × N => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1))
      (pderiv k' (coeff (k.2 : Fin e →₀ ℕ) (evalTruncatedGenericPoint N (G' k.1))))).det - 1 ∈ I := by
  classical
  rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
  convert Matrix.det_one (n := Fin m × N) (R := A ⧸ I)
  ext ⟨i, d1⟩ ⟨l, d2⟩
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  rw [aeval_pderiv_coeff_evalTruncatedGenericPoint N hN y₀ (G' i) d1 d1.2 l d2]
  have hc := (mem_map_C_iff.1 (hjac i l)) ((d1 : Fin e →₀ ℕ) - d2)
  rw [coeff_sub] at hc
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
