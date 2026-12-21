import Desingularization.LogResolution.AdditivePolynomials.NilpotentFiltration

section GradedExponentialBasis

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] (L : ℕ → Submodule κ A) (K : ℕ)

noncomputable def complLevel (k : ℕ) : Submodule κ A := (Submodule.exists_isCompl (L (k + 2))).choose

lemma isCompl_complLevel (k : ℕ) : IsCompl (L (k + 2)) (complLevel L k) := (Submodule.exists_isCompl (L (k + 2))).choose_spec

noncomputable def gradedPiece (k : ℕ) : Submodule κ A := L (k + 1) ⊓ complLevel L k

noncomputable def gradedPieceBasis (k : ℕ) : Module.Basis (Fin (Module.finrank κ (gradedPiece L k))) κ (gradedPiece L k) :=
  Module.finBasis κ _

abbrev GradedBasisIndex := Σ k : Fin K, Fin (Module.finrank κ (gradedPiece L k))

noncomputable def gradedBasisElem (i : GradedBasisIndex L K) : A := (gradedPieceBasis L i.1 i.2 : A)

noncomputable def prodExpBasis (t : GradedBasisIndex L K → κ) : A := ∏ i, truncatedExp p (κ := κ) (t i • gradedBasisElem L K i)

variable {p L K}

lemma gradedBasisElem_mem (i : GradedBasisIndex L K) : gradedBasisElem L K i ∈ L (i.1 + 1) := (gradedPieceBasis L i.1 i.2).2.1

lemma eq_zero_of_mem_gradedPiece_of_mem_succ_succ (k : ℕ) (w : A) (hw : w ∈ gradedPiece L k) (h2 : w ∈ L (k + 2)) : w = 0 := by
  have := (isCompl_complLevel L k).disjoint
  rw [Submodule.disjoint_def] at this
  exact this w h2 hw.2

lemma prodExpBasis_add (hL : IsNilpotentFiltration p L K) (t t' : GradedBasisIndex L K → κ) : prodExpBasis p L K (t + t') = prodExpBasis p L K t * prodExpBasis p L K t' := by
  unfold prodExpBasis
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [truncatedExp_smul_mul_smul p _ (hL.pz _ (hL.le_of_le (by omega) (gradedBasisElem_mem i)))]
  rfl

lemma prodExpBasis_zero : prodExpBasis p L K (0 : GradedBasisIndex L K → κ) = 1 := by
  unfold prodExpBasis; simp [truncatedExp_zero]

lemma prodExpBasis_neg_mul (hL : IsNilpotentFiltration p L K) (t : GradedBasisIndex L K → κ) : prodExpBasis p L K (-t) * prodExpBasis p L K t = 1 := by
  rw [← prodExpBasis_add hL, neg_add_cancel, prodExpBasis_zero]

lemma prodExpBasis_sub_one_sub_gradedPiece_mem (hL : IsNilpotentFiltration p L K) (k : Fin K) (t : GradedBasisIndex L K → κ)
    (ht : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < k → t i = 0) :
    prodExpBasis p L K t - 1 - ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) ∈ L (k + 2) := by
  classical
  have hsum : ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) =
      ∑ i : GradedBasisIndex L K, (if i.1 = k then t i • gradedBasisElem L K i else 0) := by
    rw [Fintype.sum_sigma, Submodule.coe_sum]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [gradedBasisElem]
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum]
  unfold prodExpBasis
  refine hL.prod_sub_one_sub_sum_mem (k : ℕ) Finset.univ _ _ ?_ ?_
  · intro i _
    split_ifs with h
    · subst h; exact Submodule.smul_mem _ _ (gradedBasisElem_mem i)
    · exact Submodule.zero_mem _
  · intro i _
    split_ifs with h
    · have hm : t i • gradedBasisElem L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (gradedBasisElem_mem i)
      have := hL.truncatedExp_sub_one_sub_mem (κ := κ) hm
      rw [h] at this
      exact hL.le_of_le (by omega) this
    · rcases lt_or_gt_of_ne h with h' | h'
      · rw [ht i h', zero_smul, truncatedExp_zero]; simp
      · have hm : t i • gradedBasisElem L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (gradedBasisElem_mem i)
        have := hL.truncatedExp_sub_one_mem (κ := κ) hm
        rw [sub_zero]
        exact hL.le_of_le (by have : (k : ℕ) < i.1 := h'; omega) this


section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma eq_zero_of_prodExpBasis_eq_one (hL : IsNilpotentFiltration p L K) (t : GradedBasisIndex L K → κ) (h : prodExpBasis p L K t = 1) : t = 0 := by
  classical
  have key : ∀ n, n ≤ K → ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < n → t i = 0 := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      obtain ⟨k, hkn⟩ : ∃ k : Fin K, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      subst hkn
      have hc := prodExpBasis_sub_one_sub_gradedPiece_mem hL k t ih'
      rw [h, sub_self, zero_sub] at hc
      have h0 := eq_zero_of_mem_gradedPiece_of_mem_succ_succ (L := L) (k : ℕ) ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) (Submodule.coe_mem _)
        (by have := Submodule.neg_mem _ hc; rwa [neg_neg] at this)
      have h1 : (∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) = 0 := Submodule.coe_eq_zero.mp h0
      have h2 := Fintype.linearIndependent_iff.mp (gradedPieceBasis L k).linearIndependent _ h1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih' i hi
      · obtain ⟨k', j⟩ := i
        have : k' = k := Fin.ext hi
        subst this
        exact h2 j
  funext i
  exact key K le_rfl i i.1.2

lemma prodExpBasis_injective (hL : IsNilpotentFiltration p L K) : Function.Injective (prodExpBasis p L K) := by
  intro t t' h
  have : prodExpBasis p L K (t - t') = 1 := by
    rw [sub_eq_add_neg, prodExpBasis_add hL, h, ← prodExpBasis_add hL, add_neg_cancel, prodExpBasis_zero]
  exact sub_eq_zero.mp (eq_zero_of_prodExpBasis_eq_one hL _ this)

lemma exists_gradedPiece_sub_mem (k : ℕ) (x : A) (hx : x ∈ L (k + 1)) (hL : IsNilpotentFiltration p L K) :
    ∃ w : gradedPiece L k, x - w ∈ L (k + 2) := by
  have htop : x ∈ L (k + 2) ⊔ complLevel L k := by rw [(isCompl_complLevel L k).sup_eq_top]; trivial
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
  have hcL : c ∈ L (k + 1) := by
    have := Submodule.sub_mem _ hx (hL.le_of_le (by omega) hy); simpa using this
  exact ⟨⟨c, hcL, hc⟩, by simpa using hy⟩

lemma exists_prodExpBasis_eq_one_add (hL : IsNilpotentFiltration p L K) : ∀ x ∈ L 1, ∃ t, prodExpBasis p L K t = 1 + x := by
  classical
  let dec : ∀ k : ℕ, A → gradedPiece L k := fun k x => if h : ∃ w : gradedPiece L k, x - w ∈ L (k + 2) then h.choose else 0
  have hdec : ∀ k x, x ∈ L (k + 1) → x - dec k x ∈ L (k + 2) := by
    intro k x hx
    have h := exists_gradedPiece_sub_mem k x hx hL
    simp only [dec, dif_pos h]; exact h.choose_spec
  have key : ∀ d k, K ≤ k + d → ∀ x ∈ L (k + 1), ∃ t, prodExpBasis p L K t = 1 + x := by
    intro d
    induction d with
    | zero =>
      intro k hk x hx
      have : x ∈ L K := hL.le_of_le (by omega) hx
      rw [hL.bot] at this
      refine ⟨0, ?_⟩
      rw [prodExpBasis_zero, (Submodule.mem_bot κ).mp this, add_zero]
    | succ d ih =>
      intro k hk x hx
      by_cases hkK : K ≤ k
      · exact ih k (by omega) x hx
      · let kk : Fin K := ⟨k, by omega⟩
        let t₀ : GradedBasisIndex L K → κ := fun i => if i.1 = kk then (gradedPieceBasis L i.1).repr (dec i.1 x) i.2 else 0
        have ht₀ : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < kk → t₀ i = 0 := fun i hi => by
          simp only [t₀]; rw [if_neg (fun h => by rw [h] at hi; exact lt_irrefl _ hi)]
        have hneg : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < kk → (-t₀) i = 0 := fun i hi => by
          simp [ht₀ i hi]
        have hw : ((∑ j, t₀ ⟨kk, j⟩ • gradedPieceBasis L kk j : gradedPiece L kk) : A) = dec k x := by
          simp only [t₀, if_pos rfl]; rw [(gradedPieceBasis L kk).sum_repr]
        have hw' : ((∑ j, (-t₀) ⟨kk, j⟩ • gradedPieceBasis L kk j : gradedPiece L kk) : A) = - dec k x := by
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Submodule.coe_neg]; rw [hw]
        have c1 := prodExpBasis_sub_one_sub_gradedPiece_mem hL kk (-t₀) hneg
        rw [hw'] at c1
        have hwL : (dec k x : A) ∈ L (k + 1) := (dec k x).2.1
        set r := prodExpBasis p L K (-t₀) - 1 - -(dec k x : A)
        have hx' : (1 + x) * prodExpBasis p L K (-t₀) - 1 ∈ L (k + 1 + 1) := by
          have e : (1 + x) * prodExpBasis p L K (-t₀) - 1 = (x - dec k x) + r + -(x * dec k x) + x * r := by
            simp only [r]; ring
          rw [e]
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hdec k x hx) c1) ?_) ?_
          · exact Submodule.neg_mem _ (hL.le_of_le (by omega) (hL.mul _ _ _ _ hx hwL))
          · exact hL.le_of_le (by omega) (hL.mul _ _ _ _ hx c1)
        obtain ⟨t', ht'⟩ := ih (k + 1) (by omega) _ hx'
        refine ⟨t' + t₀, ?_⟩
        rw [prodExpBasis_add hL, ht', add_sub_cancel, mul_assoc, prodExpBasis_neg_mul hL, mul_one]
  intro x hx
  exact key K 0 (by omega) x hx

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end GradedExponentialBasis

section ExponentialBasisPolynomial

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma exists_mvPolynomial_prodExpBasis_eq_eval : ∃ P : MvPolynomial (GradedBasisIndex L K) A, ∀ t, prodExpBasis p L K t = eval (fun i => algebraMap κ A (t i)) P := by
  refine ⟨∏ i, ∑ n ∈ Finset.range p, C ((((n.factorial : κ))⁻¹) • gradedBasisElem L K i ^ n) * X i ^ n, fun t => ?_⟩
  simp only [prodExpBasis, truncatedExp, map_prod, map_sum, map_mul, eval_C, map_pow, eval_X]
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow]; ring

lemma eval_sum_monomial_map_coeff {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (φ : B →ₗ[κ] κ)
    (P : MvPolynomial ι B) (t : ι → κ) :
    eval t (∑ u ∈ P.support, monomial u (φ (P.coeff u))) =
      φ (eval (fun i => algebraMap κ B (t i)) P) := by
  rw [map_sum, eval_eq (f := P), map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_monomial, Finsupp.prod]
  simp_rw [← map_pow (algebraMap κ B)]
  rw [← map_prod (algebraMap κ B) (fun i => t i ^ u i), mul_comm (coeff u P),
    ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end ExponentialBasisPolynomial

section CommutingUnitriangularMatrices

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

lemma diag_mul_of_hasLevel_zero {x y : Matrix (Fin M) (Fin M) κ} (hx : HasLevel 0 x) (hy : HasLevel 0 y) (a : Fin M) :
    (x * y) a a = x a a * y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hy j a (by simp; exact h), mul_zero]
    · rw [hx a j (by simp; exact h), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma hasLevel_zero_and_pow_eq_of_mem_adjoin [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ)) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hSut : ∀ x ∈ S, IsLowerUnitriangular x) (hSp : ∀ x ∈ S, x ^ p = 1) {y : Matrix (Fin M) (Fin M) κ}
    (hy : y ∈ Algebra.adjoin κ S) : HasLevel 0 y ∧ ∃ c : κ, (∀ a, y a a = c) ∧ y ^ p = c ^ p • 1 := by
  have hcomm : ∀ y ∈ Algebra.adjoin κ S, ∀ z ∈ Algebra.adjoin κ S, Commute y z := by
    intro y hy z hz
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz fun b hb => ?_
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b' hb' => hSc b hb b' hb').symm
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨hasLevel_zero_of_isLowerUnitriangular (hSut x hx), 1, (hSut x hx).1, by rw [hSp x hx]; simp⟩
  | algebraMap r =>
    refine ⟨?_, r, fun a => by simp [Algebra.algebraMap_eq_smul_one], ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact one_hasLevel_zero.smul r
    · rw [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
  | add x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨hx0.add hz0, c + d, fun a => by simp [hc a, hd a], ?_⟩
    rw [add_pow_char_of_commute p (hcomm x hx z hz), hcp, hdp, add_pow_char, add_smul]
  | mul x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨by simpa using hx0.mul hz0, c * d, fun a => by rw [diag_mul_of_hasLevel_zero hx0 hz0, hc a, hd a], ?_⟩
    rw [(hcomm x hx z hz).mul_pow, hcp, hdp, smul_mul_smul, one_mul, mul_pow]

def subalgebraLevel (A : Subalgebra κ (Matrix (Fin M) (Fin M) κ)) (k : ℕ) : Submodule κ A where
  carrier := {x | HasLevel k (x : Matrix (Fin M) (Fin M) κ)}
  add_mem' := fun hx hy => by simpa using hx.add hy
  zero_mem' := by simpa using zero_hasLevel (κ := κ) (M := M) k
  smul_mem' := fun c x hx => by simpa using hx.smul c

theorem exists_injective_polynomial_hom_of_commute_unitriangular [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ)) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hSut : ∀ x ∈ S, IsLowerUnitriangular x) (hSp : ∀ x ∈ S, x ^ p = 1) :
    ∃ (N : ℕ) (E : (Fin N → κ) → Matrix (Fin M) (Fin M) κ) (P : Fin M → Fin M → MvPolynomial (Fin N) κ),
      (∀ t t', E (t + t') = E t * E t') ∧ E 0 = 1 ∧ Function.Injective E ∧ (∀ g ∈ S, ∃ t, E t = g) ∧
      ∀ t a l, E t a l = eval t (P a l) := by
  classical
  let _ : CommRing (Algebra.adjoin κ S) := Algebra.adjoinCommRingOfComm κ hSc
  set L := subalgebraLevel (Algebra.adjoin κ S)
  have hL : IsNilpotentFiltration p L M := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext x; simp only [Submodule.mem_top, iff_true]
      exact (hasLevel_zero_and_pow_eq_of_mem_adjoin (p := p) S hSc hSut hSp x.2).1
    · intro k x hx; exact HasLevel.mono (Nat.le_succ k) hx
    · intro i j x y hx hy; exact HasLevel.mul hx hy
    · ext x; simp only [Submodule.mem_bot]
      constructor
      · intro hx; exact Subtype.ext (HasLevel.eq_zero_of_le le_rfl hx)
      · rintro rfl; exact zero_hasLevel M
    · intro x hx
      obtain ⟨-, c, hc, hcp⟩ := hasLevel_zero_and_pow_eq_of_mem_adjoin (p := p) S hSc hSut hSp x.2
      have a0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      have : c = 0 := by rw [← hc a0]; exact hx a0 a0 (by omega)
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, hcp, this, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]; rfl
  obtain ⟨P₀, hP₀⟩ := exists_mvPolynomial_prodExpBasis_eq_eval (p := p) (L := L) (K := M)
  let σ := Fintype.equivFin (GradedBasisIndex L M)
  let ent : Fin M → Fin M → (Algebra.adjoin κ S) →ₗ[κ] κ := fun a l =>
    { toFun := fun y => (y : Matrix (Fin M) (Fin M) κ) a l
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine ⟨Fintype.card (GradedBasisIndex L M), fun t => ((prodExpBasis p L M (t ∘ ⇑σ) : Algebra.adjoin κ S) : Matrix (Fin M) (Fin M) κ),
    fun a l => rename σ (∑ u ∈ P₀.support, monomial u (ent a l (P₀.coeff u))), ?_, ?_, ?_, ?_, ?_⟩
  · intro t t'
    beta_reduce
    rw [show (t + t') ∘ ⇑σ = t ∘ ⇑σ + t' ∘ ⇑σ from rfl, prodExpBasis_add hL]; rfl
  · beta_reduce
    rw [show (0 : Fin (Fintype.card (GradedBasisIndex L M)) → κ) ∘ ⇑σ = 0 from rfl, prodExpBasis_zero]; rfl
  · intro t t' h
    beta_reduce at h
    have h1 := prodExpBasis_injective hL (Subtype.ext h)
    funext i
    have := congrFun h1 (σ.symm i)
    simpa using this
  · intro g hg
    have hgA : g ∈ Algebra.adjoin κ S := Algebra.subset_adjoin hg
    have hx : (⟨g, hgA⟩ : Algebra.adjoin κ S) - 1 ∈ L 1 := by
      show HasLevel 1 (g - 1); exact sub_one_hasLevel_one_of_isLowerUnitriangular (hSut g hg)
    obtain ⟨t, ht⟩ := exists_prodExpBasis_eq_one_add hL _ hx
    refine ⟨t ∘ ⇑σ.symm, ?_⟩
    have : (t ∘ ⇑σ.symm) ∘ ⇑σ = t := by funext i; simp
    beta_reduce
    rw [this, ht, add_sub_cancel]
  · intro t a l
    beta_reduce
    rw [eval_rename, eval_sum_monomial_map_coeff, ← hP₀]; rfl

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end CommutingUnitriangularMatrices
