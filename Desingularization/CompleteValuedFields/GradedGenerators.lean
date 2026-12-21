module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

section Dehomogenize

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Dehomogenization

section
variable {κ : Type u} [Field κ] {σ τ : Type*}

lemma totalDegree_aeval_le_of_totalDegree_le_one (g : σ → MvPolynomial τ κ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (P : MvPolynomial σ κ) : (aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hs)
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  calc s i * (g i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = s i := mul_one _

noncomputable def dehomogenize (e : ℕ) : MvPolynomial (Option (Fin e)) κ →ₐ[κ] MvPolynomial (Fin e) κ :=
  aeval (fun o => Option.elim o 1 X)

lemma totalDegree_dehomogenize_le (e : ℕ) (P : MvPolynomial (Option (Fin e)) κ) :
    (dehomogenize e P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_aeval_le_of_totalDegree_le_one
  intro o
  cases o with
  | none => simp
  | some i => simp [totalDegree_X]

lemma exists_isHomogeneous_dehomogenize_eq (e : ℕ) (q : MvPolynomial (Fin e) κ) (n : ℕ) (hq : q.totalDegree ≤ n) :
    ∃ Q : MvPolynomial (Option (Fin e)) κ, Q.IsHomogeneous n ∧ dehomogenize e Q = q := by
  refine ⟨∑ s ∈ q.support, X none ^ (n - Finsupp.degree s) * rename some (monomial s (coeff s q)),
    ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro s hs
    have h1 : Finsupp.degree s ≤ n := le_trans (le_totalDegree hs) hq
    have := (isHomogeneous_X_pow (R := κ) (none : Option (Fin e)) (n - Finsupp.degree s)).mul
      ((isHomogeneous_monomial (coeff s q) (d := s) rfl).rename_isHomogeneous (f := some))
    rwa [Nat.sub_add_cancel h1] at this
  · rw [map_sum]
    conv_rhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ((fun o : Option (Fin e) => Option.elim o (1 : MvPolynomial (Fin e) κ) X) ∘ some) = X := by
      funext i; rfl
    simp only [dehomogenize, map_mul, map_pow, aeval_X, aeval_rename]
    rw [this, aeval_X_left_apply]
    show (1 : MvPolynomial (Fin e) κ) ^ _ * _ = _
    rw [one_pow, one_mul]

lemma homogeneousComponent_mul_of_isHomogeneous {ν : Type*} (c g : MvPolynomial ν κ) (k M : ℕ) (hg : g.IsHomogeneous k) :
    homogeneousComponent M (c * g) =
      if k ≤ M then homogeneousComponent (M - k) c * g else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have hterm : ∀ i, homogeneousComponent M (homogeneousComponent i c * g) =
      if M = i + k then homogeneousComponent i c * g else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i c).mul hg)
  simp_rw [hterm]
  split_ifs with hkM
  · have hiff : ∀ i, (M = i + k) ↔ (i = M - k) := fun i => by omega
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [homogeneousComponent_eq_zero, zero_mul]
      simp only [Finset.mem_range, not_lt] at hmem
      omega
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega)]

end

end Desingularization.NonarchimedeanAnalysis.Dehomogenization

end Dehomogenize

section GradedGenerators

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Dehomogenization

lemma exists_finset_subset_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (Gs : Set M) : ∃ G0 : Finset M, ↑G0 ⊆ Gs ∧ Gs ⊆ Submodule.span R (G0 : Set M) := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Submodule.span R Gs)
  have : ∀ x ∈ T, ∃ U : Finset M, ↑U ⊆ Gs ∧ x ∈ Submodule.span R (U : Set M) := fun x hx =>
    Submodule.mem_span_finite_of_mem_span (by rw [← hT]; exact Submodule.subset_span hx)
  choose! U hUs hxU using this
  refine ⟨T.biUnion U, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact hUs y hy hx
  · intro x hx
    have hx' : x ∈ Submodule.span R (T : Set M) := by rw [hT]; exact Submodule.subset_span hx
    refine Submodule.span_le.mpr ?_ hx'
    intro y hy
    refine Submodule.span_mono ?_ (hxU y hy)
    intro z hz
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨y, hy, hz⟩

variable {κ : Type u} [Field κ]

theorem exists_graded_generators_of_totalDegree_le {e : ℕ} {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] {N : ℕ}
    (Λ : ℕ → (Fin N → F) → Prop) (Δ : MvPolynomial (Fin e) κ) (hΔ : Δ ≠ 0) (C : ℕ)
    (hb : ∀ m y, Λ m y → ∀ a, ∃ q : MvPolynomial (Fin e) κ,
      algebraMap _ F q = algebraMap _ F Δ * y a ∧ q.totalDegree ≤ m + C) :
    ∃ (t : ℕ) (lam : Fin t → Fin N → MvPolynomial (Fin e) κ) (lev : Fin t → ℕ),
      (∀ i, Λ (lev i) (fun a => algebraMap _ F (lam i a) / algebraMap _ F Δ)) ∧
      (∀ i a, (lam i a).totalDegree ≤ lev i + C) ∧
      ∀ m y, Λ m y → ∃ f : Fin t → MvPolynomial (Fin e) κ,
        (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m) ∧
        ∀ a, y a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (lam i a) / algebraMap _ F Δ) := by
  classical
  set A := algebraMap (MvPolynomial (Fin e) κ) F with hA
  have hΔF : A Δ ≠ 0 := by
    rw [Ne, ← map_zero A]
    exact fun h => hΔ (IsFractionRing.injective (MvPolynomial (Fin e) κ) F h)
  let Gs : Set (Fin N → MvPolynomial (Option (Fin e)) κ) := {Q | ∃ n y, C ≤ n ∧ Λ (n - C) y ∧
    ∀ a, (Q a).IsHomogeneous n ∧ A (dehomogenize e (Q a)) = A Δ * y a}
  obtain ⟨G0, hG0s, hspan⟩ := exists_finset_subset_span (R := MvPolynomial (Option (Fin e)) κ) Gs
  have hmem : ∀ g : G0, ∃ n y, C ≤ n ∧ Λ (n - C) y ∧
      ∀ a, (g.1 a).IsHomogeneous n ∧ A (dehomogenize e (g.1 a)) = A Δ * y a := fun g => hG0s g.2
  choose nn yy hC hΛ hQ using hmem
  let ee := Fintype.equivFin G0
  refine ⟨Fintype.card G0, fun i a => dehomogenize e ((ee.symm i).1 a), fun i => nn (ee.symm i) - C,
    ?_, ?_, ?_⟩
  · intro i
    have : (fun a => A (dehomogenize e ((ee.symm i).1 a)) / A Δ) = yy (ee.symm i) := by
      funext a; rw [(hQ (ee.symm i) a).2, mul_div_cancel_left₀ _ hΔF]
    rw [this]; exact hΛ _
  · intro i a
    refine (totalDegree_dehomogenize_le e _).trans ?_
    refine ((hQ (ee.symm i) a).1.totalDegree_le).trans ?_
    show nn (ee.symm i) ≤ nn (ee.symm i) - C + C
    have := hC (ee.symm i); omega
  · intro m y hy
    choose q hq hqd using hb m y hy
    have hex : ∀ a, ∃ Q : MvPolynomial (Option (Fin e)) κ, Q.IsHomogeneous (m + C) ∧
        dehomogenize e Q = q a := fun a => exists_isHomogeneous_dehomogenize_eq e (q a) (m + C) (hqd a)
    choose Q hQh hQd using hex
    have hQG : (Q : Fin N → MvPolynomial (Option (Fin e)) κ) ∈ Gs :=
      ⟨m + C, y, by omega, by rwa [Nat.add_sub_cancel], fun a => ⟨hQh a, by rw [hQd a, hq a]⟩⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hspan hQG)
    set f : Fin (Fintype.card G0) → MvPolynomial (Fin e) κ := fun i =>
      if nn (ee.symm i) ≤ m + C then
        dehomogenize e (homogeneousComponent (m + C - nn (ee.symm i)) (c (ee.symm i).1)) else 0 with hf
    refine ⟨f, ?_, ?_⟩
    · intro i hi
      simp only [hf] at hi ⊢
      split_ifs at hi ⊢ with h
      · have h1 := (totalDegree_dehomogenize_le e _).trans
          (homogeneousComponent_isHomogeneous (m + C - nn (ee.symm i)) (c (ee.symm i).1)).totalDegree_le
        have := hC (ee.symm i); omega
      · exact absurd rfl hi
    · intro a
      have key : Q a = ∑ g : G0, (if nn g ≤ m + C then
          homogeneousComponent (m + C - nn g) (c g.1) * g.1 a else 0) := by
        rw [← homogeneousComponent_eq_self (hQh a), ← hc, Finset.sum_apply, map_sum,
          ← Finset.sum_coe_sort G0]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, homogeneousComponent_mul_of_isHomogeneous _ _ _ _ (hQ g a).1]
      have h2 : A Δ * y a = ∑ i, A (f i) * A (dehomogenize e ((ee.symm i).1 a)) := by
        rw [← hq a, ← hQd a, key, map_sum, map_sum, ← Equiv.sum_comp ee.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hf]
        split_ifs with h
        · rw [map_mul, map_mul]
        · simp
      calc y a = (A Δ * y a) / A Δ := by field_simp
        _ = _ := by
          rw [h2, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_div_assoc]

end Desingularization.NonarchimedeanAnalysis.Dehomogenization

end GradedGenerators
