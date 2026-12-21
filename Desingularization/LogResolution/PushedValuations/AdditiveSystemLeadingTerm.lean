module

public import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemNormBounds
public import Mathlib.Algebra.MvPolynomial.Expand

@[expose] public section

section GaussPointRadiusOne

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def IsGaussPointRadiusOne {e : ℕ} (S : Set Ω) (x : Fin e → Ω) : Prop :=
  ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ S) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖

theorem le_norm_of_norm_sub_lt {a b : Ω} {r : ℝ} (ha : r ≤ ‖a‖) (hab : ‖b - a‖ < r) : r ≤ ‖b‖ := by
  have h := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel, norm_sub_rev a b] at h
  rcases le_max_iff.1 h with h' | h'
  · exact absurd (ha.trans h') (not_le.2 hab)
  · exact ha.trans h'

theorem norm_eval_monomial_le {e : ℕ} {x : Fin e → Ω} (hx : ∀ i, ‖x i‖ ≤ 1) (d : Fin e →₀ ℕ) (c : Ω) :
    ‖eval x (monomial d c)‖ ≤ ‖c‖ := by
  rw [eval_monomial, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem isGaussPointRadiusOne_of_subset_closure {e : ℕ} {S T : Set Ω} (h0 : (0 : Ω) ∈ S) {x : Fin e → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hG : IsGaussPointRadiusOne S x) (hT : ∀ z ∈ T, ∀ ε : ℝ, 0 < ε → ∃ c ∈ S, ‖z - c‖ < ε) : IsGaussPointRadiusOne T x := by
  classical
  intro q hq d
  rcases eq_or_ne (q.coeff d) 0 with h | h
  · rw [h, norm_zero]; exact norm_nonneg _
  have hc : 0 < ‖q.coeff d‖ := norm_pos_iff.2 h
  choose c hcS hcl using fun d' => hT _ (hq d') _ hc
  set q₀ : MvPolynomial (Fin e) Ω := ∑ d' ∈ q.support, monomial d' (c d') with hq₀def
  have hq₀ : ∀ d', q₀.coeff d' = if d' ∈ q.support then c d' else 0 := by
    intro d'
    rw [hq₀def, coeff_sum]
    simp only [coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h1 : ‖q.coeff d‖ ≤ ‖eval x q₀‖ := by
    have := hG q₀ (fun d' => by rw [hq₀]; split_ifs; exacts [hcS d', h0]) d
    rw [hq₀, if_pos (mem_support_iff.2 h)] at this
    refine le_trans ?_ this
    have h2 : ‖c d - q.coeff d‖ < ‖q.coeff d‖ := by rw [← norm_neg, neg_sub]; exact hcl d
    exact le_norm_of_norm_sub_lt le_rfl h2
  have h2 : ‖eval x q - eval x q₀‖ < ‖q.coeff d‖ := by
    have e1 : eval x q - eval x q₀ = ∑ d' ∈ q.support, eval x (monomial d' (q.coeff d' - c d')) := by
      conv_lhs => rw [q.as_sum]
      rw [hq₀def, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [← map_sub, ← map_sub]
    rw [e1]
    exact norm_sum_lt_of_forall_lt _ _ hc fun d' _ => lt_of_le_of_lt (norm_eval_monomial_le hx _ _) (hcl d')
  exact le_norm_of_norm_sub_lt h1 h2

theorem isGaussPointRadiusOne_map_isometry {k : Type*} [Field k] [Algebra k Ω] {e : ℕ} {S : Set Ω} (h0 : (0 : Ω) ∈ S)
    {x : Fin e → Ω} (hx : ∀ i, ‖x i‖ ≤ 1) (hG : IsGaussPointRadiusOne S x) (h : Ω ≃ₐ[k] Ω) (hi : ∀ z, ‖h z‖ = ‖z‖)
    (hS : ∀ z ∈ S, ∀ ε : ℝ, 0 < ε → ∃ c ∈ S, ‖h.symm z - c‖ < ε) : IsGaussPointRadiusOne S (fun i => h (x i)) := by
  intro q hq d
  have hG' := isGaussPointRadiusOne_of_subset_closure h0 hx hG (T := h.symm '' S) (by rintro _ ⟨z, hz, rfl⟩; exact hS z hz)
  have := hG' (map (h.symm : Ω →+* Ω) q) (fun d' => by rw [coeff_map]; exact ⟨_, hq d', rfl⟩) d
  rw [coeff_map] at this
  have e1 : eval (fun i => h (x i)) q = h (eval x (map (h.symm : Ω →+* Ω) q)) := by
    rw [eval_map]
    show _ = (h : Ω →+* Ω) (eval₂ (h.symm : Ω →+* Ω) x q)
    rw [eval₂_comp_left]
    have : (h : Ω →+* Ω).comp (h.symm : Ω →+* Ω) = RingHom.id Ω := by
      ext z; simp
    rw [this]; rfl
  rw [e1, hi]
  have e2 : ‖(h.symm : Ω →+* Ω) (q.coeff d)‖ = ‖q.coeff d‖ := by
    show ‖h.symm (q.coeff d)‖ = _
    rw [← hi, AlgEquiv.apply_symm_apply]
  rw [← e2]; exact this

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end GaussPointRadiusOne

section ClosedUnitBallIdeal

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

variable (Ω) in
def closedUnitBall : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖(1 : Ω)‖ ≤ 1; rw [norm_one]
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : Ω)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' {a} ha := by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

def normLtOneIdeal (A : Subring Ω) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) : Ideal A where
  carrier := {x | ‖(x : Ω)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖((a : Ω) + b)‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by show ‖((0 : A) : Ω)‖ < 1; simp
  smul_mem' c x hx := by
    show ‖((c : Ω) * x)‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hA _ c.2)) hx

theorem mem_normLtOneIdeal_iff {A : Subring Ω} {hA : ∀ x ∈ A, ‖x‖ ≤ 1} (x : A) : x ∈ normLtOneIdeal A hA ↔ ‖(x : Ω)‖ < 1 :=
  Iff.rfl

theorem ringHom_eval_eq_eval_map {R S : Type*} [CommRing R] [CommRing S] {e : ℕ} (f : R →+* S) (x : Fin e → R)
    (P : MvPolynomial (Fin e) R) : f (eval x P) = eval (fun i => f (x i)) (map f P) := by
  rw [eval_map]
  show f (eval₂ (RingHom.id R) x P) = _
  rw [eval₂_comp_left]; rfl

theorem exists_map_subtype_eq_of_coeff_mem {e : ℕ} (A : Subring Ω) (P : MvPolynomial (Fin e) Ω) (hP : ∀ d, P.coeff d ∈ A) :
    ∃ P₀ : MvPolynomial (Fin e) A, map A.subtype P₀ = P := by
  have h : P ∈ Set.range (map A.subtype) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hP d⟩, rfl⟩
  exact h

theorem norm_eval_sub_eval_lt_one {e : ℕ} (P : MvPolynomial (Fin e) Ω) (hP : ∀ d, ‖P.coeff d‖ ≤ 1) (y y' : Fin e → Ω)
    (hy : ∀ i, ‖y i‖ ≤ 1) (hy' : ∀ i, ‖y' i‖ ≤ 1) (hyy : ∀ i, ‖y i - y' i‖ < 1) :
    ‖eval y P - eval y' P‖ < 1 := by
  have hA : ∀ x ∈ closedUnitBall Ω, ‖x‖ ≤ 1 := fun x hx => hx
  obtain ⟨P₀, rfl⟩ := exists_map_subtype_eq_of_coeff_mem (closedUnitBall Ω) P hP
  let y₀ : Fin e → closedUnitBall Ω := fun i => ⟨y i, hy i⟩
  let y₀' : Fin e → closedUnitBall Ω := fun i => ⟨y' i, hy' i⟩
  have e1 := ringHom_eval_eq_eval_map (closedUnitBall Ω).subtype y₀ P₀
  have e2 := ringHom_eval_eq_eval_map (closedUnitBall Ω).subtype y₀' P₀
  have ey : (fun i => (closedUnitBall Ω).subtype (y₀ i)) = y := rfl
  have ey' : (fun i => (closedUnitBall Ω).subtype (y₀' i)) = y' := rfl
  rw [ey] at e1; rw [ey'] at e2
  rw [← e1, ← e2]
  have hq : Ideal.Quotient.mk (normLtOneIdeal (closedUnitBall Ω) hA) (eval y₀ P₀) =
      Ideal.Quotient.mk (normLtOneIdeal (closedUnitBall Ω) hA) (eval y₀' P₀) := by
    rw [ringHom_eval_eq_eval_map, ringHom_eval_eq_eval_map]
    have ef : (fun i => Ideal.Quotient.mk (normLtOneIdeal (closedUnitBall Ω) hA) (y₀ i)) =
        fun i => Ideal.Quotient.mk (normLtOneIdeal (closedUnitBall Ω) hA) (y₀' i) := funext fun i =>
      Ideal.Quotient.eq.2 ((mem_normLtOneIdeal_iff _).2 (by simpa [y₀, y₀'] using hyy i))
    rw [ef]
  have h := (mem_normLtOneIdeal_iff _).1 (Ideal.Quotient.eq.1 hq)
  simpa using h

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end ClosedUnitBallIdeal

section RowLinearForm

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def rowLinearForm {R : Type*} [CommRing R] {e : ℕ} (N : Matrix (Fin e) (Fin e) R) (l : Fin e) :
    MvPolynomial (Fin e) R := ∑ j, C (N l j) * X j

theorem bind₁_rowLinearForm {R : Type*} [CommRing R] {e : ℕ} (A B : Matrix (Fin e) (Fin e) R) (l : Fin e) :
    bind₁ (rowLinearForm B) (rowLinearForm A l) = rowLinearForm (A * B) l := by
  simp only [rowLinearForm, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Finset.mul_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (mul_assoc _ _ _).symm

theorem rowLinearForm_one {R : Type*} [CommRing R] {e : ℕ} (l : Fin e) : rowLinearForm (1 : Matrix (Fin e) (Fin e) R) l = X l := by
  classical
  simp only [rowLinearForm, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem map_rowLinearForm {R S : Type*} [CommRing R] [CommRing S] {e : ℕ} (f : R →+* S) (N : Matrix (Fin e) (Fin e) R)
    (l : Fin e) : map f (rowLinearForm N l) = rowLinearForm (f.mapMatrix N) l := by
  simp [rowLinearForm, map_sum]

theorem bind₁_rowLinearForm_coeff_mem_and_primitive {e : ℕ} (A : Subring Ω) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) (N Ni : Matrix (Fin e) (Fin e) Ω)
    (hN : ∀ i j, N i j ∈ A) (hNi : ∀ i j, Ni i j ∈ A) (hNN : N * Ni = 1) (P : MvPolynomial (Fin e) Ω)
    (hP : ∀ d, P.coeff d ∈ A) (d₀ : Fin e →₀ ℕ) (hd₀ : 1 ≤ ‖P.coeff d₀‖) :
    (∀ d, (bind₁ (rowLinearForm N) P).coeff d ∈ A) ∧ ∃ d₁, 1 ≤ ‖(bind₁ (rowLinearForm N) P).coeff d₁‖ := by
  obtain ⟨P₀, rfl⟩ := exists_map_subtype_eq_of_coeff_mem A P hP
  let N₀ : Matrix (Fin e) (Fin e) A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  let Ni₀ : Matrix (Fin e) (Fin e) A := Matrix.of fun i j => ⟨Ni i j, hNi i j⟩
  have hN₀ : A.subtype.mapMatrix N₀ = N := by ext i j; rfl
  have hNi₀ : A.subtype.mapMatrix Ni₀ = Ni := by ext i j; rfl
  have h1 : N₀ * Ni₀ = 1 := by
    apply Matrix.map_injective (f := A.subtype) Subtype.val_injective
    change A.subtype.mapMatrix (N₀ * Ni₀) = A.subtype.mapMatrix 1
    rw [map_mul, map_one, hN₀, hNi₀, hNN]
  have hR : bind₁ (rowLinearForm N) (map A.subtype P₀) = map A.subtype (bind₁ (rowLinearForm N₀) P₀) := by
    have hf : (fun i => map A.subtype (rowLinearForm N₀ i)) = rowLinearForm N := funext fun l => by rw [map_rowLinearForm, hN₀]
    rw [map_bind₁, hf]
  have hinv : bind₁ (rowLinearForm Ni₀) (bind₁ (rowLinearForm N₀) P₀) = P₀ := by
    rw [bind₁_bind₁]
    simp_rw [bind₁_rowLinearForm, h1, rowLinearForm_one]
    rw [bind₁_X_left]; rfl
  rw [hR]
  refine ⟨fun d => by rw [coeff_map]; exact (coeff d (bind₁ (rowLinearForm N₀) P₀)).2, ?_⟩
  by_contra hne
  push Not at hne
  have hz : map (Ideal.Quotient.mk (normLtOneIdeal A hA)) (bind₁ (rowLinearForm N₀) P₀) = 0 := by
    ext d
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem, mem_normLtOneIdeal_iff]
    have := hne d
    rwa [coeff_map] at this
  have hz2 : map (Ideal.Quotient.mk (normLtOneIdeal A hA)) P₀ = 0 := by
    rw [← hinv, map_bind₁, hz, map_zero]
  have : P₀.coeff d₀ ∈ normLtOneIdeal A hA := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hz2, coeff_zero]
  rw [coeff_map] at hd₀
  exact absurd hd₀ (not_le.2 this)

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end RowLinearForm

section FrobeniusRelation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem eq_of_nsmul_eq_nsmul {e q : ℕ} (hq : q ≠ 0) {d d' : Fin e →₀ ℕ} (h : q • d = q • d') : d = d' := by
  ext i
  have hi := congrArg (fun f : Fin e →₀ ℕ => f i) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hi

theorem coeff_expand {e q : ℕ} (R : MvPolynomial (Fin e) Ω) (d : Fin e →₀ ℕ) :
    (expand q R).coeff d = ∑ d' ∈ R.support, if q • d' = d then R.coeff d' else 0 := by
  classical
  conv_lhs => rw [R.as_sum]
  rw [map_sum, coeff_sum]
  simp only [expand_monomial, coeff_monomial]

theorem isGaussPointRadiusOne_of_frobenius_relation {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] (D : ℕ) {e : ℕ} (S : Subfield Ω)
    (N Ni : Matrix (Fin e) (Fin e) Ω) (hN : ∀ i j, N i j ∈ S ∧ ‖N i j‖ ≤ 1)
    (hNi : ∀ i j, Ni i j ∈ S ∧ ‖Ni i j‖ ≤ 1) (hNN : N * Ni = 1)
    (σ θ ε : Fin e → Ω) (hσ : ∀ i, ‖σ i‖ ≤ 1) (hε : ∀ l, ‖ε l‖ < 1)
    (hrel : ∀ l, θ l ^ p ^ D = ∑ j, N l j * σ j ^ p ^ D + ε l) (hG : IsGaussPointRadiusOne (S : Set Ω) σ) :
    IsGaussPointRadiusOne (S : Set Ω) θ := by
  classical
  haveI : ExpChar Ω p := ExpChar.prime hp.out
  have hq0 : 0 < p ^ D := pow_pos hp.out.pos D
  let A : Subring Ω := S.toSubring ⊓ closedUnitBall Ω
  have hA : ∀ x ∈ A, ‖x‖ ≤ 1 := fun x hx => hx.2
  intro Q hQ d₀
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  obtain ⟨dm, hdm, hmax⟩ := Q.support.exists_max_image (fun d => ‖Q.coeff d‖)
    (Finset.nonempty_iff_ne_empty.2 fun h => hQ0 (support_eq_empty.1 h))
  have hmax' : ∀ d, ‖Q.coeff d‖ ≤ ‖Q.coeff dm‖ := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, norm_zero]; exact norm_nonneg _
  set c := Q.coeff dm with hcdef
  have hc0 : c ≠ 0 := mem_support_iff.1 hdm
  set Q' := C c⁻¹ * Q with hQ'def
  have hQ'c : ∀ d, Q'.coeff d = c⁻¹ * Q.coeff d := fun d => coeff_C_mul _ _ _
  have hQ'A : ∀ d, Q'.coeff d ∈ A := fun d => by
    refine ⟨?_, ?_⟩
    · show Q'.coeff d ∈ S
      rw [hQ'c]; exact S.mul_mem (S.inv_mem (hQ dm)) (hQ d)
    · show ‖Q'.coeff d‖ ≤ 1
      rw [hQ'c, norm_mul, norm_inv]
      exact inv_mul_le_one_of_le₀ (hmax' d) (norm_nonneg _)
  have hQ'1 : Q'.coeff dm = 1 := by rw [hQ'c]; exact inv_mul_cancel₀ hc0
  let Φ : Ω →+* Ω := iterateFrobenius Ω p D
  have hΦ : ∀ z, Φ z = z ^ p ^ D := fun z => rfl
  set P := map Φ Q' with hPdef
  have hPA : ∀ d, P.coeff d ∈ A := fun d => by rw [coeff_map, hΦ]; exact pow_mem (hQ'A d) _
  have hP1 : P.coeff dm = 1 := by rw [coeff_map, hΦ, hQ'1, one_pow]
  have e1 : eval θ Q' ^ p ^ D = eval (fun l => θ l ^ p ^ D) P := ringHom_eval_eq_eval_map Φ θ Q'
  obtain ⟨hRA, d₁, hd₁⟩ := bind₁_rowLinearForm_coeff_mem_and_primitive A hA N Ni (fun i j => ⟨(hN i j).1, (hN i j).2⟩)
    (fun i j => ⟨(hNi i j).1, (hNi i j).2⟩) hNN P hPA dm (by rw [hP1, norm_one])
  set R := bind₁ (rowLinearForm N) P with hRdef
  have e2 : eval (fun j => σ j ^ p ^ D) R = eval (fun l => ∑ j, N l j * σ j ^ p ^ D) P := by
    show eval₂Hom (RingHom.id Ω) _ (bind₁ (rowLinearForm N) P) = eval₂Hom (RingHom.id Ω) _ P
    rw [eval₂Hom_bind₁]
    have hf : (fun i => eval₂Hom (RingHom.id Ω) (fun j => σ j ^ p ^ D) (rowLinearForm N i)) =
        fun l => ∑ j, N l j * σ j ^ p ^ D := funext fun l => by simp [rowLinearForm, map_sum]
    rw [hf]
  have e3 : eval σ (expand (p ^ D) R) = eval (fun j => σ j ^ p ^ D) R := by
    show eval₂Hom (RingHom.id Ω) σ (bind₁ (fun i => X i ^ p ^ D) R) = _
    rw [eval₂Hom_bind₁]
    have hf : (fun i => eval₂Hom (RingHom.id Ω) σ (X i ^ p ^ D)) = fun j => σ j ^ p ^ D :=
      funext fun i => by simp
    rw [hf]; rfl
  have hReS : ∀ d, (expand (p ^ D) R).coeff d ∈ (S : Set Ω) := fun d => by
    rw [coeff_expand]
    exact S.sum_mem fun d' _ => by
      split_ifs
      · exact (hRA d').1
      · exact S.zero_mem
  have hRe1 : (expand (p ^ D) R).coeff ((p ^ D) • d₁) = R.coeff d₁ := by
    rw [coeff_expand, Finset.sum_eq_single d₁]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (eq_of_nsmul_eq_nsmul hq0.ne' h)
    · intro h; rw [notMem_support_iff.1 h]; simp
  have hG1 := hG _ hReS ((p ^ D) • d₁)
  rw [hRe1, e3, e2] at hG1
  have hb : 1 ≤ ‖eval (fun l => ∑ j, N l j * σ j ^ p ^ D) P‖ := hd₁.trans hG1
  have hy : ∀ l, ‖∑ j, N l j * σ j ^ p ^ D‖ ≤ 1 := fun l => norm_sum_le_of_forall_le _ _ zero_le_one fun j _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hN l j).2 (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hσ j))
  have hy' : ∀ l, ‖θ l ^ p ^ D‖ ≤ 1 := fun l => by
    rw [hrel l]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy l) (hε l).le)
  have hL := norm_eval_sub_eval_lt_one P (fun d => (hPA d).2) (fun l => θ l ^ p ^ D) (fun l => ∑ j, N l j * σ j ^ p ^ D) hy' hy
    (fun l => by rw [hrel l, add_sub_cancel_left]; exact hε l)
  have h4 : 1 ≤ ‖eval (fun l => θ l ^ p ^ D) P‖ := le_norm_of_norm_sub_lt hb hL
  rw [← e1, norm_pow] at h4
  have h5 : 1 ≤ ‖eval θ Q'‖ := by
    by_contra h
    push Not at h
    have := pow_lt_one₀ (norm_nonneg _) h hq0.ne'
    linarith
  have e5 : eval θ Q = c * eval θ Q' := by
    rw [hQ'def, map_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [e5, norm_mul]
  calc ‖Q.coeff d₀‖ ≤ ‖c‖ := hmax' d₀
    _ ≤ ‖c‖ * ‖eval θ Q'‖ := le_mul_of_one_le_right (norm_nonneg _) h5

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end FrobeniusRelation

section AdditiveSystemLeadingTerm

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem pow_mul_additiveSystemEval (p D : ℕ) (hp : 0 < p) {e : ℕ} (T : Fin e → Fin e → ℕ → Ω) (x : Fin e → Ω) (u : Ω)
    (l : Fin e) : u ^ p ^ D * additiveSystemEval p D T x l =
      additiveSystemEval p D (fun l j i => T l j i * u ^ (p ^ D - p ^ i)) (fun j => x j * u) l := by
  unfold additiveSystemEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : p ^ i ≤ p ^ D :=
    Nat.pow_le_pow_right hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hsplit : u ^ p ^ D = u ^ (p ^ D - p ^ i) * u ^ p ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit, mul_pow]
  ring

theorem additiveSystemEval_eq_leading_add_lower (p D : ℕ) {e : ℕ} (T : Fin e → Fin e → ℕ → Ω) (x : Fin e → Ω) (l : Fin e) :
    additiveSystemEval p D T x l = ∑ j, T l j D * x j ^ p ^ D + ∑ j, ∑ i ∈ Finset.range D, T l j i * x j ^ p ^ i := by
  unfold additiveSystemEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ, add_comm]

theorem norm_sum_lowerDegree_lt_one (p D : ℕ) (hp : 1 < p) {e : ℕ} (T : Fin e → Fin e → ℕ → Ω) (hT : ∀ l j i, ‖T l j i‖ ≤ 1)
    (u : Ω) (hu : ‖u‖ < 1) (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ 1) (l : Fin e) :
    ‖∑ j, ∑ i ∈ Finset.range D, T l j i * u ^ (p ^ D - p ^ i) * x j ^ p ^ i‖ < 1 :=
  norm_sum_lt_of_forall_lt _ _ zero_lt_one fun j _ => norm_sum_lt_of_forall_lt _ _ zero_lt_one fun i hi => by
    have hlt : p ^ i < p ^ D := Nat.pow_lt_pow_right hp (Finset.mem_range.1 hi)
    have hne : p ^ D - p ^ i ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖u‖ ^ (p ^ D - p ^ i) < 1 := pow_lt_one₀ (norm_nonneg _) hu hne
    have h2 : ‖x j‖ ^ p ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) (hx j)
    calc ‖T l j i‖ * ‖u‖ ^ (p ^ D - p ^ i) * ‖x j‖ ^ p ^ i ≤ 1 * ‖u‖ ^ (p ^ D - p ^ i) * 1 := by
          gcongr
          · exact hT l j i
      _ < 1 := by rw [one_mul, mul_one]; exact h1

theorem det_mem_subfield {e : ℕ} (S : Subfield Ω) (M : Matrix (Fin e) (Fin e) Ω) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (S.prod_mem fun i _ => h _ _) _

theorem inv_entries_mem_and_norm_le_one {e : ℕ} (S : Subfield Ω) (M : Matrix (Fin e) (Fin e) Ω) (h : ∀ i j, M i j ∈ S ∧ ‖M i j‖ ≤ 1)
    (hd : ‖M.det‖ = 1) : ∀ i j, M⁻¹ i j ∈ S ∧ ‖M⁻¹ i j‖ ≤ 1 := by
  classical
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Matrix.adjugate_apply]
  have hU : ∀ r c, (M.updateRow j (Pi.single i 1)) r c ∈ S ∧
      ‖(M.updateRow j (Pi.single i 1)) r c‖ ≤ 1 := by
    intro r c
    rw [Matrix.updateRow_apply]
    split_ifs
    · by_cases hc : c = i
      · subst hc; simp
      · rw [Pi.single_eq_of_ne hc]; simp
    · exact h r c
  refine ⟨S.mul_mem (S.inv_mem (det_mem_subfield S M fun a b => (h a b).1))
    (det_mem_subfield S _ fun a b => (hU a b).1), ?_⟩
  rw [norm_mul, norm_inv, hd, inv_one, one_mul]
  exact norm_det_le_one _ fun a b => (hU a b).2

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end AdditiveSystemLeadingTerm
