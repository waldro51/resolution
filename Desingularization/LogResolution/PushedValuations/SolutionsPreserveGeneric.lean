module

public import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemNormBounds
public import Mathlib.Algebra.MvPolynomial.Expand
public import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemInverseSolutions
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleGenericity
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfConjugate
public import Desingularization.LogResolution.StableChartRefinement.IsometricExtension
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleExtensionBounds

@[expose] public section

section AdditiveSystemLeadingTerm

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
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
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
  refine ⟨fun d => by rw [coeff_map]; exact (AddMonoidAlgebra.coeff (bind₁ (rowLinearForm N₀) P₀) d).2, ?_⟩
  by_contra hne
  push Not at hne
  have hz : map (Ideal.Quotient.mk (normLtOneIdeal A hA)) (bind₁ (rowLinearForm N₀) P₀) = 0 := by
    ext d
    rw [coeff_map, MvPolynomial.coeff_zero, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_normLtOneIdeal_iff]
    have := hne d
    rwa [coeff_map] at this
  have hz2 : map (Ideal.Quotient.mk (normLtOneIdeal A hA)) P₀ = 0 := by
    rw [← hinv, map_bind₁, hz, map_zero]
  have : P₀.coeff d₀ ∈ normLtOneIdeal A hA := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hz2, MvPolynomial.coeff_zero, Finsupp.zero_apply]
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

end AdditiveSystemLeadingTerm

section GenericParamGaussPoint

section AdjoinedFieldMembership

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem symm_toAlgEquiv_mem_henselizationOver (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a)) :
    Φ.g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
  have hmem : f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [Φ.hens_eq]
    exact hf
  obtain ⟨y, hy, rfl⟩ := hmem
  simpa using hy

theorem toAlgEquiv_mem_henselizationOver (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a)) :
    Φ.g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
  rw [← Φ.hens_eq]
  exact ⟨f, hf, rfl⟩

theorem gaussTuple_mem_adjoinedField (Z : GaussExtension Y) (i : Fin N) : a i ∈ FamilyEquivariance.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ FamilyEquivariance.adjoinedField Z)
    ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩))

theorem gaussVariable_mem_adjoinedField (Z : GaussExtension Y) : Y.u ∈ FamilyEquivariance.adjoinedField Z := by
  simpa [ChartDynamics.allGaussVars] using FamilyEquivariance.variables_mem_adjoinedField Z 0

theorem gaussVars_mem_adjoinedField (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ FamilyEquivariance.adjoinedField Z := by
  simpa [ChartDynamics.allGaussVars] using FamilyEquivariance.variables_mem_adjoinedField Z i.succ

theorem map_mem_closure_adjoinedField (Z : GaussExtension Y) (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a))
    (ha : ∀ i, h (a i) = a i) (hu : h Y.u = Y.u) (hb : ∀ i, h (Z.b i) = Z.b i) :
    ∀ z ∈ FamilyEquivariance.adjoinedField Z, ∀ ε : ℝ, 0 < ε → ∃ c ∈ FamilyEquivariance.adjoinedField Z, ‖h z - c‖ < ε := by
  let T : IntermediateField k Ω := (FamilyEquivariance.adjoinedField Z).toSubfield.topologicalClosure.toIntermediateField fun c =>
    (FamilyEquivariance.adjoinedField Z).toSubfield.le_topologicalClosure ((FamilyEquivariance.adjoinedField Z).algebraMap_mem c)
  have hself : ∀ z ∈ FamilyEquivariance.adjoinedField Z, z ∈ T := fun z hz => (FamilyEquivariance.adjoinedField Z).toSubfield.le_topologicalClosure hz
  have hle : FamilyEquivariance.adjoinedField Z ≤ T.comap (h : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro f hf
      exact closure_mono (show (adjoinTuple K a : Set Ω) ⊆ FamilyEquivariance.adjoinedField Z from (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ FamilyEquivariance.adjoinedField Z))
        (LocalHenselization.henselizationOver_subset_closure _ _ (hK f hf))
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (a i) ∈ T
      rw [ha i]
      exact hself _ (gaussTuple_mem_adjoinedField Z i)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (![Y.u] i) ∈ T
      rw [Fin.fin_one_eq_zero i]
      simp only [Matrix.cons_val_zero]
      rw [hu]
      exact hself _ (gaussVariable_mem_adjoinedField Z)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (Z.b i) ∈ T
      rw [hb i]
      exact hself _ (gaussVars_mem_adjoinedField Z i)
  intro z hz ε hε
  have hz' : h z ∈ closure (FamilyEquivariance.adjoinedField Z : Set Ω) := hle hz
  obtain ⟨c, hc, hlt⟩ := Metric.mem_closure_iff.1 hz' ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hlt⟩

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end AdjoinedFieldMembership

section GenericParamGaussPoint

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem identityPoint_snd_zero (Z : GaussExtension Y) : (ChartDynamics.identityPoint Z).2 0 = Y.u := by simp [ChartDynamics.identityPoint, ChartDynamics.allGaussVars]

theorem isGaussPointRadiusOne_of_isGenericParam (Z : GaussExtension Y) (x : Fin X.e → Ω) (hx : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) x) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => x i * Y.u) ∧ ∀ i, ‖x i * Y.u‖ ≤ 1 := by
  have e := identityPoint_snd_zero Z
  refine ⟨fun q hq d => ?_, fun i => by rw [← e]; exact hx.2.1 i⟩
  have h := ChartDynamics.GaussStableDynamics.ValueField.norm_coeff_le_norm_eval_of_mem_closure (ChartDynamics.GaussStableDynamics.ValueField.valueRing Z (ChartDynamics.identityPoint Z)) _ (ChartDynamics.GaussStableDynamics.ValueField.norm_coeff_le_norm_eval_mul Z _ x hx) q
    (fun d => ChartDynamics.GaussStableDynamics.ValueField.mem_valueField_of_isConjugateOfIdentity Z (ChartDynamics.identityPoint Z) (AlgEquiv.refl) (fun f => rfl) (fun i => rfl)
      ⟨q.coeff d, hq d⟩) d
  rw [e] at h
  exact h

theorem isGenericParam_of_isGaussPointRadiusOne (Z : GaussExtension Y) (x : Fin X.e → Ω) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => x i * Y.u))
    (hb : ∀ i, ‖x i * Y.u‖ ≤ 1) : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) x := by
  have e := identityPoint_snd_zero Z
  refine ⟨by rw [e], fun i => by rw [e]; exact hb i, fun q d => ?_⟩
  show ‖eval₂ ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z) (q.coeff d)‖ ≤
    ‖eval₂ (eval₂Hom ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z))
      (fun i => x i * (ChartDynamics.identityPoint Z).2 0) q‖
  rw [e]
  have h := hG (map (eval₂Hom ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z)) q)
    (fun d => by rw [coeff_map]; exact FamilyEquivariance.eval₂_variables_mem_adjoinedField Z _) d
  rw [coeff_map, eval_map] at h
  exact h

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end GenericParamGaussPoint

end GenericParamGaussPoint

section ScaledCoeffTables

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
variable {κg : Subfield Ω}

theorem norm_additiveSystemEval_le_one (p D : ℕ) {e : ℕ} (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ 1) (l : Fin e) : ‖additiveSystemEval p D A x l‖ ≤ 1 :=
  norm_sum_le_of_forall_le _ _ zero_le_one fun j _ => norm_sum_le_of_forall_le _ _ zero_le_one fun i _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hA l j i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hx j))

theorem norm_le_one_of_additiveSystemEval_add_eq_zero (p D : ℕ) (hp : 2 ≤ p) {e : ℕ} (A B : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hB : ∀ l j i, ‖B l j i‖ ≤ 1) (hdet : ‖(Matrix.of fun l j => B l j D).det‖ = 1) (x y : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ 1) (h0 : ∀ l, additiveSystemEval p D A x l + additiveSystemEval p D B y l = 0) : ∀ j, ‖y j‖ ≤ 1 := by
  intro j
  by_contra h
  push Not at h
  have hq : p ^ D ≠ 0 := pow_ne_zero _ (by omega)
  have := norm_lt_of_additiveSystemEval_lt p D hp B hB hdet h y (fun l => by
    have e1 : additiveSystemEval p D B y l = -additiveSystemEval p D A x l := eq_neg_of_add_eq_zero_right (h0 l)
    rw [e1, norm_neg]
    exact lt_of_le_of_lt (norm_additiveSystemEval_le_one p D A hA x hx l) (one_lt_pow₀ h hq)) j
  exact lt_irrefl _ this

end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

noncomputable def leadingCoeffMatrix (X : ChartTower p K a FF ℓA) (t : Fin n) : Matrix (Fin X.e) (Fin X.e) Ω :=
  Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D

theorem norm_coeff_additiveSystem_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    ‖(X.ψ t l j).coeff i‖ ≤ 1 := Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK _ (X.ψ_mem t l j i).1

theorem coeff_additiveSystem_mem_adjoinedField (Z : GaussExtension Y) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ FamilyEquivariance.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ FamilyEquivariance.adjoinedField Z) (mem_adjoinTuple_of_mem_centerSubalgebraAdjoin X.C₂ _ (X.ψ_mem t l j i).1)

noncomputable def scaledSourceCoeffTable (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => sourceCoeffTable X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

noncomputable def scaledTargetCoeffTable (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => targetCoeffTable X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

theorem norm_gaussVariable_lt_one : ‖Y.u‖ < 1 := by
  rw [norm_gaussVariable]; exact_mod_cast Y.ru_lt

theorem norm_scaledSourceCoeffTable_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖scaledSourceCoeffTable X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold scaledSourceCoeffTable sourceCoeffTable
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) norm_gaussVariable_lt_one.le)

theorem norm_scaledTargetCoeffTable_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖scaledTargetCoeffTable X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold scaledTargetCoeffTable targetCoeffTable
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) norm_gaussVariable_lt_one.le)

theorem scaledSourceCoeffTable_leading (t : Fin n) : (Matrix.of fun l j => scaledSourceCoeffTable X Y t l j X.D) = leadingCoeffMatrix X t := by
  ext l j; simp [scaledSourceCoeffTable, sourceCoeffTable, leadingCoeffMatrix]

theorem scaledTargetCoeffTable_leading (t : Fin n) : (Matrix.of fun l j => scaledTargetCoeffTable X Y t l j X.D) = 1 := by
  ext l j; simp [scaledTargetCoeffTable, targetCoeffTable, (X.ψ_lead t).1 l j, Matrix.one_apply]

theorem norm_det_leadingCoeffMatrix (t : Fin n) : ‖(leadingCoeffMatrix X t).det‖ = 1 := (X.ψ_lead t).2

theorem additiveSystemEval_scaled_eq_zero (hp : 0 < p) (t : Fin n) (s τ : Fin X.e → Ω) (hsys : ∀ l, additiveSystemValue p (X.ψ t l) id s τ = 0) :
    ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) (fun j => s j * Y.u) l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) (fun j => τ j * Y.u) l = 0 := by
  intro l
  have h := congrArg (fun z => Y.u ^ p ^ X.D * z) (hsys l)
  rw [additiveSystemValue_eq_add_additiveSystemEval (X := X) t id rfl s τ l, mul_add, pow_mul_additiveSystemEval p X.D hp, pow_mul_additiveSystemEval p X.D hp, mul_zero] at h
  exact h

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end ScaledCoeffTables

section LeadingCoeffMatrixDet

open IntermediateField MvPolynomial
open scoped NNReal Matrix
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem exists_frobenius_relation_of_additiveSystemEval (hp : 1 < p) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (σ θ : Fin X.e → Ω)
    (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0) (hσ : ∀ j, ‖σ j‖ ≤ 1)
    (hθ : ∀ j, ‖θ j‖ ≤ 1) : ∃ ε : Fin X.e → Ω, (∀ l, ‖ε l‖ < 1) ∧
      ∀ l, θ l ^ p ^ X.D = ∑ j, (-leadingCoeffMatrix X t) l j * σ j ^ p ^ X.D + ε l := by
  classical
  refine ⟨fun l => -((∑ j, ∑ i ∈ Finset.range X.D, scaledSourceCoeffTable X Y t l j i * σ j ^ p ^ i) +
    ∑ j, ∑ i ∈ Finset.range X.D, scaledTargetCoeffTable X Y t l j i * θ j ^ p ^ i), fun l => ?_, fun l => ?_⟩
  · rw [norm_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (norm_sum_lowerDegree_lt_one p X.D hp (sourceCoeffTable X t id) (fun l j i => norm_coeff_additiveSystem_le_one hGK t l _ i) Y.u norm_gaussVariable_lt_one σ hσ l)
        (norm_sum_lowerDegree_lt_one p X.D hp (targetCoeffTable X t id) (fun l j i => norm_coeff_additiveSystem_le_one hGK t l _ i) Y.u norm_gaussVariable_lt_one θ hθ l))
  · have h := h0 l
    rw [additiveSystemEval_eq_leading_add_lower, additiveSystemEval_eq_leading_add_lower] at h
    have hA : ∀ j, scaledSourceCoeffTable X Y t l j X.D = leadingCoeffMatrix X t l j := fun j => by simp [scaledSourceCoeffTable, sourceCoeffTable, leadingCoeffMatrix]
    have hB : ∀ j, scaledTargetCoeffTable X Y t l j X.D = if l = j then 1 else 0 := fun j => by
      simp [scaledTargetCoeffTable, targetCoeffTable, (X.ψ_lead t).1 l j]
    simp only [hA, hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination h

theorem isUnit_det_leadingCoeffMatrix (t : Fin n) : IsUnit (leadingCoeffMatrix X t).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := norm_det_leadingCoeffMatrix (X := X) t
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem leadingCoeffMatrix_entries_mem_and_norm_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n) :
    ∀ i j, leadingCoeffMatrix X t i j ∈ (FamilyEquivariance.adjoinedField Z).toSubfield ∧ ‖leadingCoeffMatrix X t i j‖ ≤ 1 := fun i j =>
  ⟨coeff_additiveSystem_mem_adjoinedField Z t i _ _, norm_coeff_additiveSystem_le_one hGK t i _ _⟩

theorem isGaussPointRadiusOne_target_of_source [hp : Fact p.Prime] [CharP Ω p] (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) σ) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) θ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_entries_mem_and_norm_le_one hGK Z t
  have hMi := inv_entries_mem_and_norm_le_one _ _ hM (norm_det_leadingCoeffMatrix t)
  exact isGaussPointRadiusOne_of_frobenius_relation (p := p) X.D (FamilyEquivariance.adjoinedField Z).toSubfield (-leadingCoeffMatrix X t) (-(leadingCoeffMatrix X t)⁻¹)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_det_leadingCoeffMatrix t)]) σ θ ε hσ hε hrel hG

theorem isGaussPointRadiusOne_source_of_target [hp : Fact p.Prime] [CharP Ω p] (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) θ) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) σ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_entries_mem_and_norm_le_one hGK Z t
  have hMi := inv_entries_mem_and_norm_le_one _ _ hM (norm_det_leadingCoeffMatrix t)
  set M := leadingCoeffMatrix X t
  have hw : (fun l => θ l ^ p ^ X.D) = (-M) *ᵥ (fun j => σ j ^ p ^ X.D) + ε := funext fun l => by
    rw [hrel l]; simp [Matrix.mulVec, dotProduct]
  have hv : (fun j => σ j ^ p ^ X.D) = (-M⁻¹) *ᵥ (fun l => θ l ^ p ^ X.D) + M⁻¹ *ᵥ ε := by
    rw [hw, Matrix.mulVec_add, Matrix.mulVec_mulVec, neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t),
      Matrix.one_mulVec, Matrix.neg_mulVec]
    abel
  refine isGaussPointRadiusOne_of_frobenius_relation (p := p) X.D (FamilyEquivariance.adjoinedField Z).toSubfield (-M⁻¹) (-M)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t)]) θ σ (M⁻¹ *ᵥ ε) hθ (fun l => ?_)
    (fun l => ?_) hG
  · show ‖∑ j, M⁻¹ l j * ε j‖ < 1
    exact norm_sum_lt_of_forall_lt _ _ zero_lt_one fun j _ => by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hMi l j).2) (hε j)
  · have := congrFun hv l
    simp only [Pi.add_apply] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end LeadingCoeffMatrixDet

section SolutionsPreserveGeneric

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
open Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

theorem solutionsPreserveGeneric : SolutionsPreserveGeneric (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t _ht g hG s τ hsys
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)),
      (FF t).apply_param_eq]
  have hiS : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hi, AlgEquiv.apply_symm_apply]
  have hself : ∀ f ∈ K, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf =>
    mem_henselizationOver ((le_sup_left : K ≤ adjoinTuple K a) hf)
  have hKg : ∀ f ∈ K, g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [hg f ((le_sup_left : K ≤ adjoinTuple K a) hf)]
    exact toAlgEquiv_mem_henselizationOver (FF t) (hself f hf)
  have hKgs : ∀ f ∈ K, g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [symm_eq_automorphismFamily_symm (FF t) g hi hg f hf]
    exact symm_toAlgEquiv_mem_henselizationOver (FF t) (hself f hf)
  have gsa : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).2 (ga i).symm
  have gsu : g.symm Y.u = Y.u := (AlgEquiv.symm_apply_eq _).2 hu.symm
  have gsb : ∀ i, g.symm (Z.b i) = Z.b i := fun i => (AlgEquiv.symm_apply_eq _).2 (hb i).symm
  have clg := map_mem_closure_adjoinedField Z g hKg ga hu hb
  have clgs := map_mem_closure_adjoinedField Z g.symm hKgs gsa gsu gsb
  have h0 : (0 : Ω) ∈ (FamilyEquivariance.adjoinedField Z : Set Ω) := (FamilyEquivariance.adjoinedField Z).zero_mem
  have hsys' := additiveSystemEval_scaled_eq_zero (X := X) (Y := Y) hp.pos t s τ hsys
  have eσ : ∀ i, g.symm (s i) * Y.u = g.symm (s i * Y.u) := fun i => by rw [map_mul, gsu]
  constructor
  · intro hgs
    have h1 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      have := isGenericParam_map_aut Z g.symm hiS _ s hgs
      rwa [mapByAut_symm_mapByAut] at this
    obtain ⟨hG1, hb1⟩ := isGaussPointRadiusOne_of_isGenericParam Z _ h1
    have hσ : ∀ i, ‖s i * Y.u‖ ≤ 1 := fun i => by
      have := hb1 i
      rwa [eσ, hiS] at this
    have hG1' : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => g.symm (s i * Y.u)) := by
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e] at hG1
      exact hG1
    have hG2 : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => s i * Y.u) := by
      have := isGaussPointRadiusOne_map_isometry h0 (fun i => by rw [hiS]; exact hσ i) hG1' g hi clgs
      simpa using this
    have hθ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledSourceCoeffTable X Y t) (scaledTargetCoeffTable X Y t) (norm_scaledSourceCoeffTable_le_one hGK t) (norm_scaledTargetCoeffTable_le_one hGK t)
      (by rw [scaledTargetCoeffTable_leading, Matrix.det_one, norm_one]) _ _ hσ hsys'
    exact isGenericParam_of_isGaussPointRadiusOne Z τ (isGaussPointRadiusOne_target_of_source hGK Z t _ _ hsys' hσ hθ hG2) hθ
  · intro hτ
    obtain ⟨hG1, hθ⟩ := isGaussPointRadiusOne_of_isGenericParam Z τ hτ
    have hσ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledTargetCoeffTable X Y t) (scaledSourceCoeffTable X Y t) (norm_scaledTargetCoeffTable_le_one hGK t) (norm_scaledSourceCoeffTable_le_one hGK t)
      (by rw [scaledSourceCoeffTable_leading]; exact norm_det_leadingCoeffMatrix t) _ _ hθ (fun l => by rw [add_comm]; exact hsys' l)
    have hG2 := isGaussPointRadiusOne_source_of_target hGK Z t _ _ hsys' hσ hθ hG1
    have hG3 := isGaussPointRadiusOne_map_isometry h0 hσ hG2 g.symm hiS (fun z hz ε hε => by simpa using clg z hz ε hε)
    have h4 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      refine isGenericParam_of_isGaussPointRadiusOne Z _ ?_ (fun i => by rw [eσ, hiS]; exact hσ i)
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e]
      exact hG3
    have := isGenericParam_map_aut Z g hi _ _ h4
    have e : (fun i => g (g.symm (s i))) = s := funext fun i => by simp
    rwa [e] at this

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems

end SolutionsPreserveGeneric
