module

public import Desingularization.SeparableResidueExtensions.ResidueSubfield

@[expose] public section

section SimpleRootsNearRange

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {A : Type*} [Field A] (ι : A →+* Q)

lemma norm_eq_one_of_norm_sub_lt_one {a b : Q} (ha : ‖a‖ = 1) (h : ‖b - a‖ < 1) : ‖b‖ = 1 := by
  have h1 : ‖b‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a
    rw [sub_add_cancel] at this; exact this.trans (max_le h.le ha.le)
  refine le_antisymm h1 ?_
  by_contra hc; push Not at hc
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel, ha] at this
  have h' : ‖a - b‖ < 1 := by rw [← norm_neg, neg_sub]; exact h
  exact absurd this (not_le.2 (max_lt h' hc))

lemma norm_lt_one_of_norm_sub_lt_one {a b : Q} (ha : ‖a‖ < 1) (h : ‖b - a‖ < 1) : ‖b‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (b - a) a
  rw [sub_add_cancel] at this; exact this.trans_lt (max_lt h ha)

lemma norm_eval_sub_eval_lt_one_integralSubring (g' : (integralSubring ι)[X]) {y z : Q} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (h : ‖y - z‖ < 1) :
    ‖((g'.map (integralSubring ι).subtype).map ι).eval y - ((g'.map (integralSubring ι).subtype).map ι).eval z‖ < 1 := by
  rw [← residue_eq_residue_iff (norm_eval_le_one_and_residue_eval ι g' hy).1 (norm_eval_le_one_and_residue_eval ι g' hz).1, (norm_eval_le_one_and_residue_eval ι g' hy).2, (norm_eval_le_one_and_residue_eval ι g' hz).2,
    (residue_eq_residue_iff hy hz).2 h]

lemma norm_eval_sub_eval_lt_one (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) {y z : Q} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖y - z‖ < 1) : ‖(g.map ι).eval y - (g.map ι).eval z‖ < 1 := by
  have := norm_eval_sub_eval_lt_one_integralSubring ι (liftIntegralPolynomial ι g hg) hy hz h
  rwa [map_subtype_liftIntegralPolynomial] at this

lemma norm_eval_le_one (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) {y : Q} (hy : ‖y‖ ≤ 1) :
    ‖(g.map ι).eval y‖ ≤ 1 := by
  have := (norm_eval_le_one_and_residue_eval ι (liftIntegralPolynomial ι g hg) hy).1
  rwa [map_subtype_liftIntegralPolynomial] at this

lemma norm_coeff_derivative_le_one (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) (i : ℕ) :
    ‖ι ((derivative g).coeff i)‖ ≤ 1 := by
  rw [coeff_derivative, map_mul, norm_mul]
  refine mul_le_one₀ (hg _) (norm_nonneg _) ?_
  rw [map_add, map_natCast, map_one]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_natCast_le_one _ _) (by simp))

lemma charP_residueField (p : ℕ) [Fact p.Prime] [CharP Q p] : CharP (ResidueField Q) p := by
  have : CharP (ringOfIntegers Q) p := RingHom.charP (ringOfIntegers Q).subtype Subtype.val_injective p
  exact CharP.of_ringHom_of_ne_zero (IsLocalRing.residue (ringOfIntegers Q)) p (Fact.out : p.Prime).ne_zero

theorem simpleRootsNearRange_of_pow_char_pow_near (p e : ℕ) [Fact p.Prime] [CharP Q p] [CharP A p] (B C : Set Q) (hB : SimpleRootsNearRange ι B)
    (hC : ∀ x ∈ C, ‖x‖ ≤ 1 → ∃ c ∈ B, ‖c‖ ≤ 1 ∧ ‖x ^ p ^ e - c‖ < 1) : SimpleRootsNearRange ι C := by
  intro x hx g hg hxn h1 h2
  have hsep := isSeparable_residue_of_approx_simple_root ι g hg hxn h1 h2
  obtain ⟨c, hcB, hcn, hxc⟩ := hC x hx hxn
  have : ExpChar A p := ExpChar.prime (Fact.out : p.Prime)
  have : ExpChar Q p := ExpChar.prime (Fact.out : p.Prime)
  set gq := g.map (iterateFrobenius A p e)
  have hgq : ∀ i, ‖ι (gq.coeff i)‖ ≤ 1 := by
    intro i; simp only [gq, coeff_map, iterateFrobenius_def, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hg i)
  have hmap : gq.map ι = (g.map ι).map (iterateFrobenius Q p e) := by
    simp only [gq, Polynomial.map_map]; congr 1; ext a; simp [iterateFrobenius_def]
  have hxq : ‖x ^ p ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hxn
  have ev1 : (gq.map ι).eval (x ^ p ^ e) = ((g.map ι).eval x) ^ p ^ e := by
    rw [hmap, Polynomial.eval_map, ← iterateFrobenius_def (R := Q) p e x,
      Polynomial.eval₂_at_apply, iterateFrobenius_def]
  have ev2 : (derivative (gq.map ι)).eval (x ^ p ^ e) = ((derivative (g.map ι)).eval x) ^ p ^ e := by
    rw [hmap, derivative_map, Polynomial.eval_map, ← iterateFrobenius_def (R := Q) p e x,
      Polynomial.eval₂_at_apply, iterateFrobenius_def]
  have hdq : ∀ i, ‖ι ((derivative gq).coeff i)‖ ≤ 1 := norm_coeff_derivative_le_one ι gq hgq
  have hc1 : ‖(gq.map ι).eval c‖ < 1 := by
    refine norm_lt_one_of_norm_sub_lt_one (a := (gq.map ι).eval (x ^ p ^ e)) ?_ ?_
    · rw [ev1, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    · exact norm_eval_sub_eval_lt_one ι gq hgq hcn hxq (by rw [← norm_neg, neg_sub]; exact hxc)
  have hc2 : ‖(derivative (gq.map ι)).eval c‖ = 1 := by
    refine norm_eq_one_of_norm_sub_lt_one (a := (derivative (gq.map ι)).eval (x ^ p ^ e)) ?_ ?_
    · rw [ev2, norm_pow, h2, one_pow]
    · rw [derivative_map]
      exact norm_eval_sub_eval_lt_one ι (derivative gq) hdq hcn hxq (by rw [← norm_neg, neg_sub]; exact hxc)
  obtain ⟨a, ha⟩ := hB c hcB gq hgq hcn hc1 hc2
  have han : ‖ι a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (ι a - c) c
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by rw [← norm_neg, neg_sub]; exact ha.le) hcn)
  have : CharP (ResidueField Q) p := charP_residueField p
  have : ExpChar (ResidueField Q) p := ExpChar.prime (Fact.out : p.Prime)
  have : ExpChar (residueSubfield ι) p := RingHom.expChar (residueSubfield ι).subtype Subtype.val_injective p
  have hmem := mem_range_algebraMap_of_isSeparable_of_pow_mem (F := residueSubfield ι) p (residue x) hsep e (by
    refine ⟨⟨residue (ι a), (mem_residueSubfield_iff ι).2 ⟨a, han, rfl⟩⟩, ?_⟩
    show residue (ι a) = residue x ^ p ^ e
    rw [← residue_pow hxn, (residue_eq_residue_iff hxq han).2]
    have := IsUltrametricDist.norm_add_le_max (x ^ p ^ e - c) (c - ι a)
    rw [sub_add_sub_cancel] at this; exact this.trans_lt (max_lt hxc ha))
  obtain ⟨⟨θ, hθ⟩, hθx⟩ := hmem
  obtain ⟨a', ha', rfl⟩ := (mem_residueSubfield_iff ι).1 hθ
  exact ⟨a', (residue_eq_residue_iff hxn ha').1 hθx.symm⟩

theorem simpleRootsNearRange_map {Q' : Type u} [NormedField Q'] [IsUltrametricDist Q'] (i : Q →+* Q')
    (hi : ∀ x, ‖i x‖ = ‖x‖) (B : Set Q) (h : SimpleRootsNearRange ι B) : SimpleRootsNearRange (i.comp ι) (i '' B) := by
  rintro _ ⟨y, hy, rfl⟩ g hg hz h1 h2
  have e1 : (g.map (i.comp ι)).eval (i y) = i ((g.map ι).eval y) := by
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have e2 : (derivative (g.map (i.comp ι))).eval (i y) = i ((derivative (g.map ι)).eval y) := by
    rw [← Polynomial.map_map, derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  simp only [RingHom.comp_apply, hi] at hg
  rw [hi] at hz
  rw [e1, hi] at h1; rw [e2, hi] at h2
  obtain ⟨c, hc⟩ := h y hy g hg hz h1 h2
  exact ⟨c, by rw [RingHom.comp_apply, ← map_sub, hi]; exact hc⟩

theorem exists_near_fieldRange_of_simpleRootsNearRange (N : Set Q) (h : SimpleRootsNearRange ι N) : ∀ x ∈ N, ∀ g : Q[X],
    (∀ i, g.coeff i ∈ ι.fieldRange ∧ ‖g.coeff i‖ ≤ 1) → ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 →
    ‖(derivative g).eval x‖ = 1 → ∃ c ∈ ι.fieldRange, ‖x - c‖ < 1 := by
  intro x hx g hg hxn h1 h2
  have hl : g ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hg n).1; exact ⟨a, ha⟩
  obtain ⟨g₀, rfl⟩ := Polynomial.mem_lifts _ |>.1 hl
  obtain ⟨c, hc⟩ := h x hx g₀ (fun i => by rw [← coeff_map]; exact (hg i).2) hxn h1 h2
  exact ⟨ι c, RingHom.mem_fieldRange.2 ⟨c, rfl⟩, hc⟩

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end SimpleRootsNearRange

section WeightedDegreeInjective

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section

lemma eq_of_sum_pow_mul_eq_of_lt (D : ℕ) (hD : 0 < D) : ∀ (m : ℕ) (x y : Fin m → ℕ), (∀ k, x k < D) → (∀ k, y k < D) →
    ∑ k : Fin m, D ^ (k : ℕ) * x k = ∑ k : Fin m, D ^ (k : ℕ) * y k → x = y := by
  intro m
  induction m with
  | zero => intro x y _ _ _; funext k; exact k.elim0
  | succ m ih =>
    intro x y hx hy h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at h
    have hx' : ∑ k : Fin m, D ^ (k : ℕ) * D * x k.succ = D * ∑ k : Fin m, D ^ (k : ℕ) * x k.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have hy' : ∑ k : Fin m, D ^ (k : ℕ) * D * y k.succ = D * ∑ k : Fin m, D ^ (k : ℕ) * y k.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hx', hy'] at h
    have h0 : x 0 = y 0 := by
      have e1 := congrArg (· % D) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at e1
      exact e1
    have h1 : ∑ k : Fin m, D ^ (k : ℕ) * x k.succ = ∑ k : Fin m, D ^ (k : ℕ) * y k.succ := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
    have := ih (fun k => x k.succ) (fun k => y k.succ) (fun k => hx _) (fun k => hy _) h1
    funext k
    refine Fin.cases h0 (fun k => ?_) k
    exact congrFun this k

variable {σ : Type} [Fintype σ]

def weightedDegree (w : σ → ℕ) (I : σ →₀ ℕ) : ℕ := ∑ s, w s * I s

lemma exists_injOn_weightedDegree (T : Finset (σ →₀ ℕ)) : ∃ w : σ → ℕ, Set.InjOn (weightedDegree w) T := by
  classical
  set D := 1 + ∑ I ∈ T, ∑ s, I s
  have hD : 0 < D := by omega
  have hlt : ∀ I ∈ T, ∀ s, I s < D := by
    intro I hI s
    have h1 : I s ≤ ∑ s', I s' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have h2 : ∑ s', I s' ≤ ∑ J ∈ T, ∑ s', J s' :=
      Finset.single_le_sum (f := fun J => ∑ s', J s') (fun _ _ => Nat.zero_le _) hI
    omega
  set e := Fintype.equivFin σ
  refine ⟨fun s => D ^ (e s : ℕ), fun I hI J hJ h => ?_⟩
  have key : ∀ K : σ →₀ ℕ, weightedDegree (fun s => D ^ (e s : ℕ)) K =
      ∑ k : Fin (Fintype.card σ), D ^ (k : ℕ) * K (e.symm k) := by
    intro K
    simp only [weightedDegree]
    rw [← Equiv.sum_comp e (fun k : Fin (Fintype.card σ) => D ^ (k : ℕ) * K (e.symm k))]
    simp only [Equiv.symm_apply_apply]
  rw [key, key] at h
  have := eq_of_sum_pow_mul_eq_of_lt D hD _ (fun k => I (e.symm k)) (fun k => J (e.symm k))
    (fun k => hlt I hI _) (fun k => hlt J hJ _) h
  ext s
  have := congrFun this (e s)
  simpa using this

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self a s)) (norm_sum_le_one s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma monomialEval_mul_pow {σ : Type} [Fintype σ] (a u : Q) (w : σ → ℕ) (I : σ →₀ ℕ) :
    monomialEval (fun s => a * u ^ w s) I = a ^ I.degree * u ^ weightedDegree w I := by
  rw [monomialEval, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul, weightedDegree,
    Finsupp.degree_eq_sum]

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end WeightedDegreeInjective

section ResidueOfSeriesEvaluation

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma residue_mem_residueSubfield (B : Subfield Q) {x : Q} (hx : x ∈ B) : residue x ∈ residueSubfield B.subtype := by
  by_cases h : ‖x‖ ≤ 1
  · exact (mem_residueSubfield_iff _).2 ⟨⟨x, hx⟩, h, rfl⟩
  · have : residue x = 0 := by simp [residue, h]
    rw [this]; exact (residueSubfield B.subtype).zero_mem

variable [CompleteSpace Q] {σ : Type} [Fintype σ] [LinearOrder σ]

theorem exists_residue_evalTsum_div_mem_adjoin (B : Subfield Q) (S : MvPowerSeries σ Q) (hS : HasBoundedCoeffs S) (hSB : ∀ I, coeff I S ∈ B)
    (hS0 : S ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : Q) (haB : a ∈ B) (ha : ‖a‖ = r) :
    ∃ T : Finset (σ →₀ ℕ), ∀ (u : Q) (w : σ → ℕ), ‖u‖ = 1 →
      Transcendental (residueSubfield B.subtype) (residue u) → Set.InjOn (weightedDegree w) T →
      (∀ I, ‖coeff I S‖ * r ^ I.degree ≤ ‖evalTsum (fun s => a * u ^ w s) S‖) ∧
      ∃ c ∈ B, c ≠ 0 ∧ ‖evalTsum (fun s => a * u ^ w s) S‖ = ‖c‖ ∧
        residue (evalTsum (fun s => a * u ^ w s) S / c) ∈ IntermediateField.adjoin (residueSubfield B.subtype) {residue u} := by
  classical
  obtain ⟨I₁, hpos, hmax, -⟩ := exists_max_weightedCoeffNorm hS hS0 hr0 hr1
  set M := weightedCoeffNorm r S I₁ with hM
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hpos (supNorm_pos hS hS0)) hr1
  have hN' : Desingularization.NonarchimedeanAnalysis.supNorm S * r ^ N < M := by rwa [lt_div_iff₀' (supNorm_pos hS hS0)] at hN
  have hout : ∀ I : σ →₀ ℕ, N < I.degree → weightedCoeffNorm r S I ≤ Desingularization.NonarchimedeanAnalysis.supNorm S * r ^ N := fun I hI =>
    mul_le_mul (norm_coeff_le_supNorm hS I) (pow_le_pow_of_le_one hr0.le hr1.le hI.le) (pow_nonneg hr0.le _)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  set SS := (finite_setOf_degree_le (σ := σ) N).toFinset with hSS
  set A := SS.filter fun I => weightedCoeffNorm r S I = M with hA
  set Bs := SS \ A with hBs
  have memS : ∀ I, I ∈ SS ↔ I.degree ≤ N := fun I => by simp [hSS]
  have hI₁A : I₁ ∈ A := by
    rw [hA, Finset.mem_filter, memS]
    exact ⟨by by_contra h; push Not at h; linarith [hout I₁ h, hM], rfl⟩
  obtain ⟨M2, hM2lt, hM2⟩ : ∃ M2 : ℝ, M2 < M ∧ ∀ I ∈ Bs, weightedCoeffNorm r S I ≤ M2 := by
    rcases Bs.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨0, hpos, fun I hI => by simp [hBe] at hI⟩
    · obtain ⟨I2, hI2, hI2max⟩ := Bs.exists_max_image (weightedCoeffNorm r S) hBne
      refine ⟨weightedCoeffNorm r S I2, ?_, hI2max⟩
      simp only [hBs, hA, Finset.mem_sdiff, Finset.mem_filter, not_and] at hI2
      exact lt_of_le_of_ne (hmax I2) (hI2.2 hI2.1)
  set M' := max (Desingularization.NonarchimedeanAnalysis.supNorm S * r ^ N) M2 with hM'
  have hM'M : M' < M := max_lt hN' hM2lt
  have hbound : ∀ I, I ∉ A → weightedCoeffNorm r S I ≤ M' := fun I hI => by
    by_cases hIS : I ∈ SS
    · have : I ∈ Bs := Finset.mem_sdiff.2 ⟨hIS, hI⟩
      exact (hM2 I this).trans (le_max_right _ _)
    · rw [memS] at hIS; push Not at hIS; exact (hout I hIS).trans (le_max_left _ _)
  refine ⟨A, fun u w hu htr hw => ?_⟩
  set t : σ → Q := fun s => a * u ^ w s with ht
  have hnt : ∀ s, ‖t s‖ ≤ r := fun s => by simp [ht, norm_mul, norm_pow, hu, ha]
  have hInD : ∀ s, ‖t s‖ < 1 := fun s => (hnt s).trans_lt hr1
  set lam := coeff I₁ S * a ^ I₁.degree with hlam
  have hlamn : ‖lam‖ = M := by rw [hlam, norm_mul, norm_pow, ha]; rfl
  have hlam0 : lam ≠ 0 := fun h => by rw [h, norm_zero] at hlamn; linarith
  have hlamB : lam ∈ B := B.mul_mem (hSB I₁) (B.pow_mem haB _)
  set q : (σ →₀ ℕ) → Q := fun I => coeff I S * a ^ I.degree / lam with hq
  have hqB : ∀ I, q I ∈ B := fun I => B.div_mem (B.mul_mem (hSB I) (B.pow_mem haB _)) hlamB
  have hqn : ∀ I ∈ A, ‖q I‖ = 1 := fun I hI => by
    simp only [hA, Finset.mem_filter] at hI
    rw [hq, norm_div, norm_mul, norm_pow, ha, hlamn]
    have : ‖coeff I S‖ * r ^ I.degree = M := hI.2
    rw [this]; exact div_self hpos.ne'
  set tt : (σ →₀ ℕ) → Q := fun I => coeff I S * monomialEval t I with htt
  have hts : Summable tt := summable_coeff_mul_monomialEval hInD hS
  set tA : (σ →₀ ℕ) → Q := fun I => if I ∈ A then tt I else 0 with htA
  have htAs : Summable tA := summable_of_ne_finset_zero (s := A) fun I hI => by simp [htA, hI]
  have hsplit : evalTsum t S = ∑ I ∈ A, tt I + ∑' I, (tt I - tA I) := by
    have e1 : ∑' I, tA I = ∑ I ∈ A, tt I := by
      rw [tsum_eq_sum (s := A) (fun I hI => by simp [htA, hI])]
      exact Finset.sum_congr rfl fun I hI => by simp [htA, hI]
    rw [← e1, ← Summable.tsum_add htAs (hts.sub htAs)]
    show ∑' I, tt I = _
    congr 1; funext I; ring
  have hSumFactor : ∑ I ∈ A, tt I = lam * ∑ I ∈ A, q I * u ^ weightedDegree w I := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [htt, ht, monomialEval_mul_pow, hq]
    field_simp
  have hterm : ∀ I ∈ A, ‖q I * u ^ weightedDegree w I‖ ≤ 1 := fun I hI => by
    rw [norm_mul, norm_pow, hu, one_pow, mul_one, hqn I hI]
  have hle : ‖∑ I ∈ A, q I * u ^ weightedDegree w I‖ ≤ 1 := norm_sum_le_one _ _ hterm
  set Pol : (residueSubfield B.subtype)[X] := ∑ I ∈ A,
    Polynomial.C (⟨residue (q I), residue_mem_residueSubfield B (hqB I)⟩ : residueSubfield B.subtype) * Polynomial.X ^ weightedDegree w I with hPol
  have hPolE : Polynomial.aeval (residue u) Pol = residue (∑ I ∈ A, q I * u ^ weightedDegree w I) := by
    rw [residue_sum _ _ hterm]
    simp only [hPol, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [residue_mul (hqn I hI).le (by rw [norm_pow, hu, one_pow]), residue_pow hu.le]; rfl
  have hPol0 : Pol ≠ 0 := by
    intro h0
    have hc := congrArg (fun P => P.coeff (weightedDegree w I₁)) h0
    simp only [hPol, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single I₁] at hc
    · simp only [if_true, mul_one] at hc
      have hc' := congrArg Subtype.val hc
      exact (residue_ne_zero_iff (hqn I₁ hI₁A).le).2 (hqn I₁ hI₁A) hc'
    · intro I hI hne
      have : weightedDegree w I₁ ≠ weightedDegree w I := fun h => hne (hw hI hI₁A h.symm)
      simp [this]
    · intro h; exact absurd hI₁A h
  have hne : Polynomial.aeval (residue u) Pol ≠ 0 := fun h => htr ⟨Pol, hPol0, h⟩
  have hWeightedSumNormOne : ‖∑ I ∈ A, q I * u ^ weightedDegree w I‖ = 1 := (residue_ne_zero_iff hle).1 (by rw [← hPolE]; exact hne)
  have hAn : ‖∑ I ∈ A, tt I‖ = M := by rw [hSumFactor, norm_mul, hWeightedSumNormOne, mul_one, hlamn]
  have hrest : ‖∑' I, (tt I - tA I)‖ ≤ M' := by
    refine norm_tsum_le_of_forall_norm_le ((le_max_left _ _).trans' (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      (pow_nonneg hr0.le _))) fun I => ?_
    by_cases hI : I ∈ A
    · simp [htA, hI]; exact (le_max_left _ _).trans' (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (pow_nonneg hr0.le _))
    · simp only [htA, hI, if_false, sub_zero, htt, norm_mul]
      refine le_trans ?_ (hbound I hI)
      exact mul_le_mul_of_nonneg_left (norm_monomialEval_le_pow_degree hr0.le hnt I) (norm_nonneg _)
  have hev : ‖evalTsum t S‖ = M := by
    rw [hsplit]
    have hlt : ‖∑' I, (tt I - tA I)‖ < ‖∑ I ∈ A, tt I‖ := by rw [hAn]; exact hrest.trans_lt hM'M
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', hAn]
    exact max_eq_left (hlt.le.trans hAn.le)
  refine ⟨fun I => hev ▸ hmax I, lam, hlamB, hlam0, by rw [hev, hlamn], ?_⟩
  have e1 : evalTsum t S / lam = ∑ I ∈ A, q I * u ^ weightedDegree w I + (∑' I, (tt I - tA I)) / lam := by
    rw [hsplit, add_div, hSumFactor, mul_div_cancel_left₀ _ hlam0]
  have hsmall : ‖(∑' I, (tt I - tA I)) / lam‖ < 1 := by
    rw [norm_div, hlamn, div_lt_one hpos]; exact hrest.trans_lt hM'M
  have hn1 : ‖evalTsum t S / lam‖ ≤ 1 := by rw [norm_div, hev, hlamn, div_self hpos.ne']
  have hrs : residue (evalTsum t S / lam) = residue (∑ I ∈ A, q I * u ^ weightedDegree w I) := by
    apply (residue_eq_residue_iff hn1 hle).2; rw [e1, add_sub_cancel_left]; exact hsmall
  rw [hrs, ← hPolE]
  exact (IntermediateField.mem_adjoin_simple_iff _ _).2 ⟨Pol, 1, by simp⟩

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end ResidueOfSeriesEvaluation

section BoundedSeriesSubring

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type} [Fintype σ] [LinearOrder σ]

def boundedSeriesSubring (B : Subfield Q) : Subring (MvPowerSeries σ Q) where
  carrier := {S | HasBoundedCoeffs S ∧ ∀ I, coeff I S ∈ B}
  mul_mem' {S T} hS hT := by
    classical
    refine ⟨hasBoundedCoeffs_mul hS.1 hT.1, fun I => ?_⟩
    rw [MvPowerSeries.coeff_mul]; exact B.sum_mem fun x _ => B.mul_mem (hS.2 _) (hT.2 _)
  one_mem' := ⟨hasBoundedCoeffs_one, fun I => by
    classical
    rw [MvPowerSeries.coeff_one]; split_ifs; exacts [B.one_mem, B.zero_mem]⟩
  add_mem' {S T} hS hT := ⟨hasBoundedCoeffs_add hS.1 hT.1, fun I => by rw [map_add]; exact B.add_mem (hS.2 I) (hT.2 I)⟩
  zero_mem' := ⟨hasBoundedCoeffs_zero, fun I => by simp⟩
  neg_mem' {S} hS := ⟨hasBoundedCoeffs_neg hS.1, fun I => by rw [map_neg]; exact B.neg_mem (hS.2 I)⟩

lemma C_mem_boundedSeriesSubring (B : Subfield Q) {c : Q} (hc : c ∈ B) : (C c : MvPowerSeries σ Q) ∈ boundedSeriesSubring B := by
  classical
  refine ⟨hasBoundedCoeffs_C c, fun I => ?_⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs
  exacts [hc, B.zero_mem]

def seriesMapRingHom (B : Subfield Q) (ζ : MvPowerSeries σ Q → Q)
    (hadd : ∀ S ∈ boundedSeriesSubring B, ∀ T ∈ boundedSeriesSubring B, ζ (S + T) = ζ S + ζ T)
    (hmul : ∀ S ∈ boundedSeriesSubring B, ∀ T ∈ boundedSeriesSubring B, ζ (S * T) = ζ S * ζ T)
    (hC : ∀ c ∈ B, ζ (C c) = c) : boundedSeriesSubring (σ := σ) B →+* Q where
  toFun S := ζ S
  map_one' := by
    have := hC 1 B.one_mem; rw [map_one] at this; exact this
  map_mul' S T := hmul S S.2 T T.2
  map_zero' := by
    have := hC 0 B.zero_mem; rw [map_zero] at this; exact this
  map_add' S T := hadd S S.2 T T.2

variable [CompleteSpace Q]

noncomputable def evalRingHom (B : Subfield Q) (t : σ → Q) (ht : ∀ s, ‖t s‖ < 1) : boundedSeriesSubring (σ := σ) B →+* Q where
  toFun S := evalTsum t S
  map_one' := evalTsum_one t
  map_mul' S T := evalTsum_mul ht S.2.1 T.2.1
  map_zero' := evalTsum_zero t
  map_add' S T := evalTsum_add ht S.2.1 T.2.1

lemma norm_evalTsum_le {t : σ → Q} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : ∀ s, ‖t s‖ ≤ r)
    {S : MvPowerSeries σ Q} (h0 : constantCoeff S = 0) (h1 : ∀ I, ‖coeff I S‖ ≤ 1) :
    ‖evalTsum t S‖ ≤ r := by
  refine norm_tsum_le_of_forall_norm_le hr0 fun I => ?_
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul, norm_zero]; exact hr0
  · rw [norm_mul]
    have hd : 1 ≤ I.degree := by
      rcases Nat.eq_zero_or_pos I.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
      · exact h
    calc ‖coeff I S‖ * ‖monomialEval t I‖ ≤ 1 * r ^ I.degree :=
          mul_le_mul (h1 I) (norm_monomialEval_le_pow_degree hr0 ht I) (norm_nonneg _) zero_le_one
      _ ≤ r := by rw [one_mul]; exact (pow_le_pow_of_le_one hr0 hr1 hd).trans (by rw [pow_one])

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_le_one_of_norm_sum_lt_one (c : ℕ → Q) (e : ℕ) (hc : ∀ i, ‖c i‖ ≤ 1) (he : ‖c e‖ = 1) (y : Q)
    (h : ‖∑ i ∈ Finset.range (e + 1), c i * y ^ i‖ < 1) : ‖y‖ ≤ 1 := by
  by_contra hy
  push Not at hy
  have hlt : ‖∑ i ∈ Finset.range e, c i * y ^ i‖ < ‖c e * y ^ e‖ := by
    rw [norm_mul, he, one_mul, norm_pow]
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; simp
    have hne : (Finset.range e).Nonempty := ⟨0, Finset.mem_range.2 h0⟩
    obtain ⟨i, hi, hmax⟩ := (Finset.range e).exists_max_image (fun i => ‖c i * y ^ i‖) hne
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j hj => hmax j hj) ?_
    rw [norm_mul, norm_pow]
    calc ‖c i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ < ‖y‖ ^ e := by rw [one_mul]; exact pow_lt_pow_right₀ hy (Finset.mem_range.1 hi)
  rw [Finset.sum_range_succ, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, norm_mul, he, one_mul, norm_pow] at h
  exact absurd h (not_lt.2 (one_le_pow₀ hy.le))

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end BoundedSeriesSubring

section ResidueSubfieldSurjective

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {A : Type*} [Field A]

lemma eq_algebraMap_of_minpoly_eval_eq_zero {F L : Type*} [Field F] [Field L] [Algebra F L] (θ : L) (hint : IsIntegral F θ)
    (ρ : F) (h : (minpoly F θ).eval ρ = 0) : θ = algebraMap F L ρ := by
  have hdvd : X - C ρ ∣ minpoly F θ := dvd_iff_isRoot.2 h
  have hass := (irreducible_X_sub_C ρ).associated_of_dvd (minpoly.irreducible hint) hdvd
  have heq := eq_of_monic_of_associated (monic_X_sub_C ρ) (minpoly.monic hint) hass
  have key := minpoly.aeval F θ
  rw [← heq, map_sub, aeval_X, aeval_C, sub_eq_zero] at key
  exact key

lemma integralResidueToSubfield_surjective (la : A →+* Q) : Function.Surjective (integralResidueToSubfield la) := by
  rintro ⟨y, a, rfl⟩
  exact ⟨a, rfl⟩

theorem exists_lift_minpoly (la : A →+* Q) (θ : ResidueField Q) (hsep : IsSeparable (residueSubfield la) θ) :
    ∃ f₀ u₀ v₀ : A[X], f₀.Monic ∧ (∀ i, ‖la (f₀.coeff i)‖ ≤ 1) ∧ (∀ i, ‖la (u₀.coeff i)‖ ≤ 1) ∧
      (∀ i, ‖la (v₀.coeff i)‖ ≤ 1) ∧
      (∀ i, ‖la ((u₀ * f₀ + v₀ * derivative f₀ - 1).coeff i)‖ < 1) ∧
      ∀ z : Q, ‖z‖ ≤ 1 → (‖(f₀.map la).eval z‖ < 1 ↔ (minpoly (residueSubfield la) θ).eval₂ (residueSubfield la).subtype (residue z) = 0) := by
  have hint : IsIntegral (residueSubfield la) θ := hsep.isIntegral
  set φ := minpoly (residueSubfield la) θ
  have hl : φ ∈ Polynomial.lifts (integralResidueToSubfield la) :=
    (Polynomial.lifts_iff_coeff_lifts φ).2 fun n => integralResidueToSubfield_surjective la _
  obtain ⟨f', hf'map, -, hf'mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  obtain ⟨U, V, hUV⟩ : IsCoprime φ (derivative φ) := hsep
  obtain ⟨u', rfl⟩ := Polynomial.map_surjective (integralResidueToSubfield la) (integralResidueToSubfield_surjective la) U
  obtain ⟨v', rfl⟩ := Polynomial.map_surjective (integralResidueToSubfield la) (integralResidueToSubfield_surjective la) V
  refine ⟨f'.map (integralSubring la).subtype, u'.map (integralSubring la).subtype, v'.map (integralSubring la).subtype,
    hf'mon.map _, fun i => by rw [coeff_map]; exact (f'.coeff i).2,
    fun i => by rw [coeff_map]; exact (u'.coeff i).2, fun i => by rw [coeff_map]; exact (v'.coeff i).2,
    fun i => ?_, fun z hz => ?_⟩
  · have e : u'.map (integralSubring la).subtype * f'.map (integralSubring la).subtype + v'.map (integralSubring la).subtype *
        derivative (f'.map (integralSubring la).subtype) - 1 = (u' * f' + v' * derivative f' - 1).map (integralSubring la).subtype := by
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, derivative_map]
    have hz : (u' * f' + v' * derivative f' - 1).map (integralResidueToSubfield la) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hf'map, Polynomial.map_one, hUV, sub_self]
    have hc := congrArg (fun P => P.coeff i) hz
    simp only [coeff_map, coeff_zero] at hc
    rw [e, coeff_map]
    have h0 : integralResidue la ((u' * f' + v' * derivative f' - 1).coeff i) = 0 := by
      rw [← coe_integralResidueToSubfield, hc]; rfl
    rw [integralResidue_apply] at h0
    exact (residue_eq_zero_iff ((u' * f' + v' * derivative f' - 1).coeff i).2).1 h0
  · have e1 := (norm_eval_le_one_and_residue_eval la f' hz).2
    have e2 : (f'.map (integralResidue la)).eval (residue z) = φ.eval₂ (residueSubfield la).subtype (residue z) := by
      rw [← hf'map, eval₂_map, eval_map]; rfl
    rw [← e2, ← e1]
    exact (residue_eq_zero_iff (norm_eval_le_one_and_residue_eval la f' hz).1).symm

lemma norm_eval_lt_one (ι : A →+* Q) (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ < 1) {z : Q} (hz : ‖z‖ ≤ 1) :
    ‖(g.map ι).eval z‖ < 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [coeff_map, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) (hg i)

lemma norm_eval_derivative_eq_one (ι : A →+* Q) (f₀ u₀ v₀ : A[X]) (hf : ∀ i, ‖ι (f₀.coeff i)‖ ≤ 1)
    (hu : ∀ i, ‖ι (u₀.coeff i)‖ ≤ 1) (hv : ∀ i, ‖ι (v₀.coeff i)‖ ≤ 1)
    (hΔ : ∀ i, ‖ι ((u₀ * f₀ + v₀ * derivative f₀ - 1).coeff i)‖ < 1) {z : Q} (hz : ‖z‖ ≤ 1)
    (h : ‖(f₀.map ι).eval z‖ < 1) : ‖(derivative (f₀.map ι)).eval z‖ = 1 := by
  have hE := norm_eval_lt_one ι _ hΔ hz
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    eval_sub, eval_add, eval_mul, eval_one] at hE
  set U := (u₀.map ι).eval z
  set F := (f₀.map ι).eval z
  set V := (v₀.map ι).eval z
  set D := ((derivative f₀).map ι).eval z
  have hU : ‖U‖ ≤ 1 := norm_eval_le_one ι u₀ hu hz
  have hV : ‖V‖ ≤ 1 := norm_eval_le_one ι v₀ hv hz
  have hD : ‖D‖ ≤ 1 := norm_eval_le_one ι _ (norm_coeff_derivative_le_one ι f₀ hf) hz
  have hUF : ‖U * F‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hU) h
  have hVD : ‖V * D - 1‖ < 1 := by
    have e : V * D - 1 = (U * F + V * D - 1) - U * F := by ring
    rw [e, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hE (by rwa [norm_neg]))
  have hVD1 : ‖V * D‖ = 1 := norm_eq_one_of_norm_sub_lt_one (by simp) hVD
  rw [derivative_map]
  refine le_antisymm hD ?_
  by_contra hlt
  push Not at hlt
  rw [norm_mul] at hVD1
  have hlt2 : ‖V‖ * ‖D‖ < 1 := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hV) hlt
  linarith

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end ResidueSubfieldSurjective

section SimpleRootsNearRangeSeries

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {σ : Type} [Fintype σ] [LinearOrder σ] {A : Type*} [Field A]

lemma norm_sub_le_max (a b : Q) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem simpleRootsNearRange_of_series (B : Subfield Q) (N : Set Q) (ζ : MvPowerSeries σ Q → Q)
    (hadd : ∀ S ∈ boundedSeriesSubring B, ∀ T ∈ boundedSeriesSubring B, ζ (S + T) = ζ S + ζ T)
    (hmul : ∀ S ∈ boundedSeriesSubring B, ∀ T ∈ boundedSeriesSubring B, ζ (S * T) = ζ S * ζ T)
    (hC : ∀ c ∈ B, ζ (C c) = c) (hiso : ∀ S ∈ boundedSeriesSubring B, ‖ζ S‖ = Desingularization.NonarchimedeanAnalysis.supNorm S)
    (hden : ∀ x ∈ N, ∃ F ∈ boundedSeriesSubring (σ := σ) B, ∃ H ∈ boundedSeriesSubring (σ := σ) B, ‖x - ζ F / ζ H‖ < 1)
    (ι la : A →+* Q) (hnorm : ∀ a, ‖la a‖ = ‖ι a‖) (hιB : ∀ a, ι a ∈ B)
    (Λ : A → MvPowerSeries σ Q) (hΛ : ∀ a, Λ a ∈ boundedSeriesSubring B) (hΛζ : ∀ a, ζ (Λ a) = la a)
    (hΛ0 : ∀ a, constantCoeff (Λ a) = ι a) (hΛle : ∀ a I, ‖coeff I (Λ a)‖ ≤ ‖ι a‖)
    (hnorms : ∀ r : ℝ, 0 < r → r < 1 → ∃ a ∈ B, ‖a‖ = r)
    (hbig : ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (residueSubfield B.subtype) (residue u))
    (hB : SimpleRootsNearRange ι B) : SimpleRootsNearRange la N := by
  classical
  intro x hxN g hg hx h1 h2
  have hsep := isSeparable_residue_of_approx_simple_root la g hg hx h1 h2
  obtain ⟨f₀, u₀, v₀, hmon, hf, hu, hv, hΔ, hroot⟩ := exists_lift_minpoly la (residue x) hsep
  have hfι : ∀ i, ‖ι (f₀.coeff i)‖ ≤ 1 := fun i => by rw [← hnorm]; exact hf i
  have hint : IsIntegral (residueSubfield la) (residue x) := hsep.isIntegral
  have hK2 : ‖(f₀.map la).eval x‖ < 1 := (hroot x hx).2 (minpoly.aeval (residueSubfield la) (residue x))
  obtain ⟨F, hF, H, hH, hxFH⟩ := hden x hxN
  by_cases hH0 : ζ H = 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]; rw [hH0, div_zero, sub_zero] at hxFH; exact hxFH
  set x' := ζ F / ζ H with hx'def
  have hx' : ‖x'‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x' - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by rw [← norm_neg, neg_sub]; exact hxFH.le) hx)
  have hfx' : ‖(f₀.map la).eval x'‖ < 1 :=
    norm_lt_one_of_norm_sub_lt_one hK2 (norm_eval_sub_eval_lt_one la f₀ hf hx' hx (by rw [← norm_neg, neg_sub]; exact hxFH))
  set e := f₀.natDegree with he
  have hcoe : f₀.coeff e = 1 := hmon.coeff_natDegree
  set Sf := ∑ i ∈ Finset.range (e + 1), Λ (f₀.coeff i) * F ^ i * H ^ (e - i) with hSfdef
  have hSf : Sf ∈ boundedSeriesSubring B := Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (Subring.mul_mem _ (hΛ _) (Subring.pow_mem _ hF _)) (Subring.pow_mem _ hH _)
  set ζR := seriesMapRingHom (σ := σ) B ζ hadd hmul hC
  have hζapp : ∀ (S : MvPowerSeries σ Q) (hS : S ∈ boundedSeriesSubring B), ζR ⟨S, hS⟩ = ζ S := fun _ _ => rfl
  have hSfsub : (⟨Sf, hSf⟩ : boundedSeriesSubring (σ := σ) B) = ∑ i ∈ Finset.range (e + 1),
      ⟨Λ (f₀.coeff i), hΛ _⟩ * ⟨F, hF⟩ ^ i * ⟨H, hH⟩ ^ (e - i) := by
    apply Subtype.ext; simp [Sf]
  have hζSf : ζ Sf = ∑ i ∈ Finset.range (e + 1), la (f₀.coeff i) * ζ F ^ i * ζ H ^ (e - i) := by
    rw [← hζapp Sf hSf, hSfsub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hζapp, hζapp, hζapp, hΛζ]
  have halg : ∀ (c : ℕ → Q) (Fv Hv : Q), Hv ≠ 0 →
      ∑ i ∈ Finset.range (e + 1), c i * Fv ^ i * Hv ^ (e - i) =
        Hv ^ e * ∑ i ∈ Finset.range (e + 1), c i * (Fv / Hv) ^ i := by
    intro c Fv Hv hHv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [div_pow, ← pow_sub_mul_pow Hv hi']
    field_simp
  have hevalx' : (f₀.map la).eval x' = ∑ i ∈ Finset.range (e + 1), la (f₀.coeff i) * x' ^ i := by
    rw [eval_eq_sum_range, natDegree_map]; simp only [Polynomial.coeff_map]; rfl
  have hSfN : Desingularization.NonarchimedeanAnalysis.supNorm Sf < Desingularization.NonarchimedeanAnalysis.supNorm H ^ e := by
    rw [← hiso Sf hSf, ← hiso H hH, hζSf, halg _ _ _ hH0, ← hevalx', norm_mul, norm_pow]
    have hpos : 0 < ‖ζ H‖ ^ e := pow_pos (norm_pos_iff.2 hH0) _
    calc ‖ζ H‖ ^ e * ‖(f₀.map la).eval x'‖ < ‖ζ H‖ ^ e * 1 := mul_lt_mul_of_pos_left hfx' hpos
      _ = ‖ζ H‖ ^ e := mul_one _
  have hHbdd := hH.1
  have hH0' : H ≠ 0 := by
    intro h; apply hH0; rw [h]; have := hC 0 B.zero_mem; rwa [map_zero] at this
  obtain ⟨r1, hr10, hr11, hr1⟩ := exists_pos_lt_one_lt_mul_pow e hSfN
  have hsH : Desingularization.NonarchimedeanAnalysis.supNorm H * r1 < Desingularization.NonarchimedeanAnalysis.supNorm H := mul_lt_of_lt_one_right (supNorm_pos hHbdd hH0') hr11
  obtain ⟨I₀, hI₀⟩ := exists_lt_norm_coeff_of_lt_supNorm hHbdd hsH
  have hI₀e : Desingularization.NonarchimedeanAnalysis.supNorm Sf < ‖coeff I₀ H‖ ^ e := by
    calc Desingularization.NonarchimedeanAnalysis.supNorm Sf < Desingularization.NonarchimedeanAnalysis.supNorm H ^ e * r1 ^ e := hr1
      _ = (Desingularization.NonarchimedeanAnalysis.supNorm H * r1) ^ e := (mul_pow _ _ _).symm
      _ ≤ ‖coeff I₀ H‖ ^ e := pow_le_pow_left₀ (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hr10.le) hI₀.le e
  obtain ⟨r, hr0, hr1', hr⟩ := exists_pos_lt_one_lt_mul_pow (I₀.degree * e) hI₀e
  obtain ⟨a, haB, ha⟩ := hnorms r hr0 hr1'
  obtain ⟨u, hun, htr⟩ := hbig
  obtain ⟨TH, hTH⟩ := exists_residue_evalTsum_div_mem_adjoin B H hHbdd hH.2 hH0' hr0 hr1' a haB ha
  have hExistsSupportFinset : ∃ T : Finset (σ →₀ ℕ), ∀ (w : σ → ℕ), Set.InjOn (weightedDegree w) T →
      evalTsum (fun s => a * u ^ w s) F = 0 ∨ ∃ c ∈ B, c ≠ 0 ∧ ‖evalTsum (fun s => a * u ^ w s) F‖ = ‖c‖ ∧
        residue (evalTsum (fun s => a * u ^ w s) F / c) ∈ IntermediateField.adjoin (residueSubfield B.subtype) {residue u} := by
    by_cases hF0 : F = 0
    · exact ⟨∅, fun w _ => Or.inl (by rw [hF0]; exact evalTsum_zero _)⟩
    · obtain ⟨TF, hExistsSupportFinset⟩ := exists_residue_evalTsum_div_mem_adjoin B F hF.1 hF.2 hF0 hr0 hr1' a haB ha
      exact ⟨TF, fun w hw => Or.inr (hExistsSupportFinset u w hun htr hw).2⟩
  obtain ⟨TF, hExistsSupportFinset⟩ := hExistsSupportFinset
  obtain ⟨w, hw⟩ := exists_injOn_weightedDegree (TF ∪ TH)
  have hwF : Set.InjOn (weightedDegree w) TF := hw.mono (by intro I hI; simp [hI])
  have hwH : Set.InjOn (weightedDegree w) TH := hw.mono (by intro I hI; simp [hI])
  set t : σ → Q := fun s => a * u ^ w s with ht
  have htr' : ∀ s, ‖t s‖ ≤ r := fun s => by simp [ht, norm_mul, norm_pow, hun, ha]
  have ht1 : ∀ s, ‖t s‖ < 1 := fun s => (htr' s).trans_lt hr1'
  obtain ⟨hHlow, cH, hcHB, hcH0, hevH, hrsH⟩ := hTH u w hun htr hwH
  set evR := evalRingHom (σ := σ) B t ht1
  have hevapp : ∀ (S : MvPowerSeries σ Q) (hS : S ∈ boundedSeriesSubring B), evR ⟨S, hS⟩ = evalTsum t S := fun _ _ => rfl
  have hevSf : evalTsum t Sf = ∑ i ∈ Finset.range (e + 1),
      evalTsum t (Λ (f₀.coeff i)) * evalTsum t F ^ i * evalTsum t H ^ (e - i) := by
    rw [← hevapp Sf hSf, hSfsub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hevapp, hevapp, hevapp]
  have hevSfle : ‖evalTsum t Sf‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm Sf := norm_evalTsum_le_supNorm (fun s => (ht1 s).le) Sf hSf.1
  have hHlow' : ‖coeff I₀ H‖ * r ^ I₀.degree ≤ ‖evalTsum t H‖ := hHlow I₀
  have hI₀pos : 0 < ‖coeff I₀ H‖ := lt_of_le_of_lt (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hr10.le) hI₀
  have hevHpos : 0 < ‖evalTsum t H‖ := lt_of_lt_of_le (mul_pos hI₀pos (pow_pos hr0 _)) hHlow'
  have hevH0 : evalTsum t H ≠ 0 := norm_pos_iff.1 hevHpos
  have hSflt : ‖evalTsum t Sf‖ < ‖evalTsum t H‖ ^ e := by
    calc ‖evalTsum t Sf‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm Sf := hevSfle
      _ < ‖coeff I₀ H‖ ^ e * r ^ (I₀.degree * e) := hr
      _ = (‖coeff I₀ H‖ * r ^ I₀.degree) ^ e := by rw [mul_pow, pow_mul]
      _ ≤ ‖evalTsum t H‖ ^ e := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) hHlow' e
  set y := evalTsum t F / evalTsum t H with hy
  set cc : ℕ → Q := fun i => evalTsum t (Λ (f₀.coeff i)) with hcc
  have hfy : ‖∑ i ∈ Finset.range (e + 1), cc i * y ^ i‖ < 1 := by
    have h := halg cc (evalTsum t F) (evalTsum t H) hevH0
    have hn : ‖evalTsum t Sf‖ = ‖evalTsum t H‖ ^ e * ‖∑ i ∈ Finset.range (e + 1), cc i * y ^ i‖ := by
      rw [hevSf, h, norm_mul, norm_pow]
    by_contra hc; push Not at hc
    have : ‖evalTsum t H‖ ^ e ≤ ‖evalTsum t Sf‖ := by
      rw [hn]; exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) hc
    linarith
  have hΛev : ∀ b : A, ‖ι b‖ ≤ 1 → ‖evalTsum t (Λ b) - ι b‖ < 1 ∧ ‖evalTsum t (Λ b)‖ ≤ 1 := by
    intro b hb
    have hsub : evalTsum t (Λ b) - ι b = evalTsum t (Λ b - MvPowerSeries.C (ι b)) := by
      rw [evalTsum_sub ht1 (hΛ b).1 (hasBoundedCoeffs_C _), evalTsum_C]
    refine ⟨?_, ?_⟩
    · rw [hsub]
      refine lt_of_le_of_lt (norm_evalTsum_le hr0.le hr1'.le htr' ?_ ?_) hr1'
      · rw [map_sub, hΛ0, constantCoeff_C, sub_self]
      · intro I; rw [map_sub]
        refine (norm_sub_le_max _ _).trans (max_le ((hΛle b I).trans hb) ?_)
        rw [MvPowerSeries.coeff_C]; split_ifs
        · exact hb
        · simp
    · exact (norm_evalTsum_le_supNorm (fun s => (ht1 s).le) _ (hΛ b).1).trans
        (supNorm_le zero_le_one fun I => (hΛle b I).trans hb)
  have hcc1 : ∀ i, ‖cc i‖ ≤ 1 := fun i => (hΛev _ (hfι i)).2
  have hcce : ‖cc e‖ = 1 := by
    show ‖evalTsum t (Λ (f₀.coeff e))‖ = 1
    have h := (hΛev _ (hfι e)).1
    rw [hcoe] at h ⊢
    rw [map_one] at h
    exact norm_eq_one_of_norm_sub_lt_one (by simp) h
  have hyle : ‖y‖ ≤ 1 := norm_le_one_of_norm_sum_lt_one cc e hcc1 hcce y hfy
  have hev : (f₀.map ι).eval y = ∑ i ∈ Finset.range (e + 1), ι (f₀.coeff i) * y ^ i := by
    rw [eval_eq_sum_range, natDegree_map]; simp only [Polynomial.coeff_map]; rfl
  have hfιy : ‖(f₀.map ι).eval y‖ < 1 := by
    refine norm_lt_one_of_norm_sub_lt_one hfy ?_
    rw [hev, ← Finset.sum_sub_distrib]
    refine norm_sum_lt_one _ _ fun i _ => ?_
    rw [← sub_mul, norm_mul, norm_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hyle)) ?_
    rw [norm_sub_rev]; exact (hΛev _ (hfι i)).1
  set Fu := IntermediateField.adjoin (residueSubfield B.subtype) {residue u} with hFu
  have hymem : residue y ∈ Fu := by
    rcases hExistsSupportFinset w hwF with hF0 | ⟨cF, hcFB, hcF0, hevF, hrsF⟩
    · rw [hy, hF0, zero_div, residue_zero]; exact Fu.zero_mem
    · have hcH1 : ‖evalTsum t H / cH‖ = 1 := by
        rw [norm_div, hevH, div_self (norm_ne_zero_iff.2 hcH0)]
      have hcF1 : ‖evalTsum t F / cF‖ = 1 := by
        rw [norm_div, hevF, div_self (norm_ne_zero_iff.2 hcF0)]
      have hq : y = cF / cH * ((evalTsum t F / cF) * (evalTsum t H / cH)⁻¹) := by
        rw [hy]; field_simp
      have hq1 : ‖cF / cH‖ ≤ 1 := by
        rw [norm_div, ← hevF, ← hevH, ← norm_div]; exact hyle
      have hinv1 : ‖(evalTsum t H / cH)⁻¹‖ = 1 := by rw [norm_inv, hcH1, inv_one]
      rw [hq, residue_mul hq1 (by rw [norm_mul, hcF1, hinv1, one_mul]), residue_mul hcF1.le hinv1.le, residue_inv hcH1]
      refine Fu.mul_mem ?_ (Fu.mul_mem hrsF (Fu.inv_mem hrsH))
      have hm : residue (cF / cH) ∈ residueSubfield B.subtype := residue_mem_residueSubfield B (B.div_mem hcFB hcHB)
      exact Fu.algebraMap_mem ⟨_, hm⟩
  have hιmem : ∀ i, residue (ι (f₀.coeff i)) ∈ residueSubfield B.subtype := fun i => residue_mem_residueSubfield B (hιB _)
  set PolB : (residueSubfield B.subtype)[X] := ∑ i ∈ Finset.range (e + 1),
    Polynomial.C (⟨residue (ι (f₀.coeff i)), hιmem i⟩ : residueSubfield B.subtype) * Polynomial.X ^ i with hPolBdef
  have hPolB : Polynomial.aeval (residue y) PolB = residue ((f₀.map ι).eval y) := by
    rw [hev, residue_sum _ _ (fun i _ => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (hfι i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hyle))]
    simp only [PolB, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hfι i) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hyle), residue_pow hyle]; rfl
  have hPolB0 : PolB ≠ 0 := by
    intro h0
    have hc := congrArg (fun P => P.coeff e) h0
    simp only [PolB, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single e] at hc
    · simp only [if_true, mul_one] at hc
      have hc' := congrArg Subtype.val hc
      simp only [hcoe, map_one, residue_one, ZeroMemClass.coe_zero] at hc'
      exact one_ne_zero hc'
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.self_mem_range_succ e) h
  have halgy : IsAlgebraic (residueSubfield B.subtype) (residue y) :=
    ⟨PolB, hPolB0, by rw [hPolB, (residue_eq_zero_iff (norm_eval_le_one ι f₀ hfι hyle)).2 hfιy]⟩
  obtain ⟨⟨θ', hθ'⟩, hθ'eq⟩ := mem_range_algebraMap_of_isAlgebraic_of_mem_adjoin (residue u) htr (residue y) hymem halgy
  obtain ⟨⟨z, hzB⟩, hz1, hzθ⟩ := (mem_residueSubfield_iff B.subtype).1 hθ'
  have hz1' : ‖z‖ ≤ 1 := hz1
  have hrszy : residue z = residue y := by rw [← hθ'eq]; exact hzθ
  have hyz : ‖z - y‖ < 1 := (residue_eq_residue_iff hz1' hyle).1 hrszy
  have hfz : ‖(f₀.map ι).eval z‖ < 1 := norm_lt_one_of_norm_sub_lt_one hfιy (norm_eval_sub_eval_lt_one ι f₀ hfι hz1' hyle hyz)
  have hdz := norm_eval_derivative_eq_one ι f₀ u₀ v₀ hfι (fun i => by rw [← hnorm]; exact hu i)
    (fun i => by rw [← hnorm]; exact hv i) (fun i => by rw [← hnorm]; exact hΔ i) hz1' hfz
  obtain ⟨c, hc⟩ := hB z hzB f₀ hfι hz1' hfz hdz
  have hc1 : ‖ι c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (ι c - z) z
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by rw [norm_sub_rev]; exact hc.le) hz1')
  have hfc : ‖(f₀.map ι).eval (ι c)‖ < 1 :=
    norm_lt_one_of_norm_sub_lt_one hfz (norm_eval_sub_eval_lt_one ι f₀ hfι hc1 hz1' (by rw [norm_sub_rev]; exact hc))
  have hflc : ‖(f₀.map la).eval (la c)‖ < 1 := by
    rw [eval_map, eval₂_at_apply, hnorm, ← eval₂_at_apply, ← eval_map]; exact hfc
  have hlc1 : ‖la c‖ ≤ 1 := by rw [hnorm]; exact hc1
  have hroot' := (hroot (la c) hlc1).1 hflc
  set ρ : residueSubfield la := ⟨residue (la c), (mem_residueSubfield_iff la).2 ⟨c, hlc1, rfl⟩⟩ with hρdef
  have hρ : (minpoly (residueSubfield la) (residue x)).eval ρ = 0 := by
    apply Subtype.ext
    have : (residueSubfield la).subtype ((minpoly (residueSubfield la) (residue x)).eval ρ) = 0 := by
      rw [← Polynomial.eval₂_at_apply]; exact hroot'
    exact this
  have hθ := eq_algebraMap_of_minpoly_eval_eq_zero (residue x) hint ρ hρ
  exact ⟨c, (residue_eq_residue_iff hx hlc1).1 hθ⟩

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end SimpleRootsNearRangeSeries
