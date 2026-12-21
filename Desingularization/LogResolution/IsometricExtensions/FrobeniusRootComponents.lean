import Desingularization.LogResolution.IsometricExtensions.SpanRangeBoundedCoeffs

section CoefficientMinors

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_det_le_one {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul, norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => hA _ _
  · rw [Units.neg_smul, one_smul, norm_neg, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => hA _ _

lemma norm_adjugate_le_one {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : n) : ‖A.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  by_cases h : a = j
  · subst h; rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  · rw [Matrix.updateRow_ne h]; exact hA a b

variable {σ : Type}

noncomputable def coeffMinor {d : ℕ} (w : Fin d → MvPowerSeries σ F) (I : Fin d → (σ →₀ ℕ)) :
    Matrix (Fin d) (Fin d) F :=
  Matrix.of fun a b => coeff (I a) (w b)

lemma coeff_sum_smul {d : ℕ} (w : Fin d → MvPowerSeries σ F) (c : Fin d → F) (J : σ →₀ ℕ) :
    coeff J (∑ b, c b • w b) = ∑ b, c b * coeff J (w b) := by
  rw [map_sum]; simp [coeff_smul]

theorem exists_norm_le_coeff_sum_of_norm_det_eq_one {d : ℕ} (w : Fin d → MvPowerSeries σ F) (I : Fin d → (σ →₀ ℕ))
    (hw : ∀ a b, ‖coeff (I a) (w b)‖ ≤ 1) (hdet : ‖(coeffMinor w I).det‖ = 1) (c : Fin d → F)
    (b : Fin d) : ∃ a, ‖c b‖ ≤ ‖coeff (I a) (∑ b', c b' • w b')‖ := by
  classical
  set A := coeffMinor w I
  have hdet0 : A.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  have hv : ∀ a, coeff (I a) (∑ b', c b' • w b') = (A.mulVec c) a := by
    intro a; rw [coeff_sum_smul]; simp [A, coeffMinor, Matrix.mulVec, dotProduct, mul_comm]
  have hc : c = A⁻¹.mulVec (A.mulVec c) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0),
      Matrix.one_mulVec]
  have hinv : ∀ i j, ‖A⁻¹ i j‖ ≤ 1 := by
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      hdet, inv_one, one_mul]
    exact norm_adjugate_le_one A (fun a b' => hw a b') i j
  have hb : ‖c b‖ = ‖∑ a, A⁻¹ b a * (A.mulVec c) a‖ := by
    conv_lhs => rw [hc]
    rfl
  obtain ⟨a, -, ha⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := (Finset.univ : Finset (Fin d))) ⟨b, Finset.mem_univ _⟩
    (fun a => A⁻¹ b a * (A.mulVec c) a)
  refine ⟨a, ?_⟩
  rw [hb, hv]
  refine ha.trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hinv b a)

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {σ : Type}

theorem exists_norm_det_coeffMinor_eq_one : ∀ (d : ℕ) (w : Fin d → MvPowerSeries σ F), (∀ b J, ‖coeff J (w b)‖ ≤ 1) →
    (∀ (c : Fin d → F) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w b')‖) →
    ∃ I : Fin d → (σ →₀ ℕ), ‖(coeffMinor w I).det‖ = 1
  | 0, w, _, _ => ⟨Fin.elim0, by simp [coeffMinor, Matrix.det_fin_zero]⟩
  | d + 1, w, hw1, hw => by
    classical
    obtain ⟨I₀, hI₀⟩ := hw (Pi.single 0 1) 0
    have hsum : ∑ b', (Pi.single 0 1 : Fin (d + 1) → F) b' • w b' = w 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hsum, Pi.single_eq_same, norm_one] at hI₀
    set pv := coeff I₀ (w 0) with hpv
    have hπ : ‖pv‖ = 1 := le_antisymm (hw1 0 I₀) hI₀
    have hπ0 : pv ≠ 0 := by intro h; rw [h, norm_zero] at hπ; exact zero_ne_one hπ
    set r : Fin d → F := fun b => coeff I₀ (w b.succ) / pv with hrdef
    set w' : Fin d → MvPowerSeries σ F := fun b => w b.succ - r b • w 0 with hw'def
    have hr : ∀ b, ‖r b‖ ≤ 1 := fun b => by
      simp only [r]; rw [norm_div, hπ, div_one]; exact hw1 _ _
    have hw'1 : ∀ b J, ‖coeff J (w' b)‖ ≤ 1 := by
      intro b J
      simp only [w', map_sub, coeff_smul]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw1 _ _) ?_)
      rw [norm_neg, norm_mul]; exact mul_le_one₀ (hr b) (norm_nonneg _) (hw1 _ _)
    have hw' : ∀ (c : Fin d → F) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w' b')‖ := by
      intro c b
      set c'' : Fin (d + 1) → F := Fin.cons (-∑ b', c b' * r b') c with hc''
      have heq : ∑ b', c b' • w' b' = ∑ b', c'' b' • w b' := by
        rw [Fin.sum_univ_succ]
        simp only [c'', Fin.cons_zero, Fin.cons_succ, w', smul_sub, Finset.sum_sub_distrib,
          smul_smul, neg_smul, ← Finset.sum_smul]
        abel
      obtain ⟨J, hJ⟩ := hw c'' b.succ
      exact ⟨J, by rw [heq]; simpa [c''] using hJ⟩
    obtain ⟨I', hI'⟩ := exists_norm_det_coeffMinor_eq_one d w' hw'1 hw'
    refine ⟨Fin.cons I₀ I', ?_⟩
    have hN : (coeffMinor w (Fin.cons I₀ I')).det = (coeffMinor w (Fin.cons I₀ I')).transpose.det :=
      (Matrix.det_transpose _).symm
    set N := (coeffMinor w (Fin.cons I₀ I')).transpose with hNdef
    set cv : Fin (d + 1) → F := Fin.cons 0 (fun b => -r b) with hcv
    set A : Matrix (Fin (d + 1)) (Fin (d + 1)) F := Matrix.of fun b a => N b a + cv b * N 0 a
      with hAdef
    have hA : A.det = N.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const cv 0 (by simp [cv]) (fun i j => rfl)
    have hcol : ∀ i : Fin d, A i.succ 0 = 0 := by
      intro i
      simp only [A, N, cv, coeffMinor, r, Matrix.of_apply, Matrix.transpose_apply, Fin.cons_zero,
        Fin.cons_succ]
      rw [← hpv]; field_simp; ring
    have hsub : A.submatrix Fin.succ Fin.succ = (coeffMinor w' I').transpose := by
      ext b a
      simp only [A, N, cv, coeffMinor, w', Matrix.submatrix_apply, Matrix.of_apply, Matrix.transpose_apply,
        Fin.cons_succ, Fin.cons_zero, map_sub, coeff_smul]
      ring
    have h00 : A 0 0 = pv := by
      simp [A, N, cv, coeffMinor, pv]
    rw [hN, ← hA, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hsub,
      Matrix.det_transpose, h00]
    rw [norm_mul, norm_mul, hπ, hI']
    simp

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end CoefficientMinors

section CoefficientMinorsIsometry

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {σ : Type}

lemma coeffMinor_map {d : ℕ} (i : P →+* Q) (w : Fin d → MvPowerSeries σ P) (I : Fin d → (σ →₀ ℕ)) :
    coeffMinor (fun b => map i (w b)) I = (coeffMinor w I).map i := by
  ext a b; simp [coeffMinor, coeff_map]

theorem exists_norm_le_coeff_sum_map_of_isometry {d : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (y : Fin d → MvPowerSeries σ P)
    (hy1 : ∀ b J, ‖coeff J (y b)‖ ≤ 1)
    (hy : ∀ (c : Fin d → P) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • y b')‖)
    (c : Fin d → Q) (b : Fin d) : ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • map i (y b'))‖ := by
  obtain ⟨I, hI⟩ := exists_norm_det_coeffMinor_eq_one d y hy1 hy
  have hdet : ‖(coeffMinor (fun b => map i (y b)) I).det‖ = 1 := by
    rw [coeffMinor_map]
    have h2 := RingHom.map_det i (coeffMinor y I)
    rw [show (coeffMinor y I).map i = i.mapMatrix (coeffMinor y I) from rfl, ← h2, hi, hI]
  obtain ⟨a, ha⟩ := exists_norm_le_coeff_sum_of_norm_det_eq_one (fun b => map i (y b)) I
    (fun a b => by rw [coeff_map, hi]; exact hy1 _ _) hdet c b
  exact ⟨I a, ha⟩

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {m : ℕ}

theorem reductionsAlgIndependent_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {x : Fin m → MvPowerSeries (Fin m) P}
    (hx : ReductionsAlgIndependent x) : ReductionsAlgIndependent (fun a => map i (x a)) := by
  classical
  refine ⟨fun a I => by rw [coeff_map, hi]; exact hx.1 a I, fun G' I => ?_⟩
  by_cases hI : I ∈ G'.support
  swap
  · refine ⟨0, ?_⟩
    have : G'.coeff I = 0 := by simpa [MvPolynomial.mem_support_iff] using hI
    rw [this, norm_zero]; exact norm_nonneg _
  set s := G'.support
  set e := s.equivFin
  set K : Fin s.card → (Fin m →₀ ℕ) := fun b => (e.symm b : Fin m →₀ ℕ) with hK
  have hKinj : Function.Injective K := fun b b' h => e.symm.injective (Subtype.ext h)
  set w : Fin s.card → MvPowerSeries (Fin m) P := fun b => (K b).prod fun a k => x a ^ k with hw
  have hw1 : ∀ b J, ‖coeff J (w b)‖ ≤ 1 := by
    intro b J
    refine coeffNormLe_prod _ _ (fun a _ => ?_) J
    exact CoeffNormLe.pow (hx.1 a) _
  have haev : ∀ (R : Type u) [NormedField R] (x' : Fin m → MvPowerSeries (Fin m) R)
      (c : Fin s.card → R), MvPolynomial.aeval x' (∑ b, MvPolynomial.monomial (K b) (c b)) =
        ∑ b, c b • (K b).prod fun a k => x' a ^ k := by
    intro R _ x' c
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
  have hcoef : ∀ (R : Type u) [NormedField R] (c : Fin s.card → R) (b : Fin s.card),
      (∑ b', MvPolynomial.monomial (K b') (c b')).coeff (K b) = c b := by
    intro R _ c b
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb' (hKinj h))]
    · simp
  have hy : ∀ (c : Fin s.card → P) (b : Fin s.card), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w b')‖ := by
    intro c b
    obtain ⟨J, hJ⟩ := hx.2 (∑ b', MvPolynomial.monomial (K b') (c b')) (K b)
    rw [hcoef, haev] at hJ
    exact ⟨J, hJ⟩
  set b0 := e ⟨I, hI⟩
  have hKb0 : K b0 = I := by simp [K, b0]
  obtain ⟨J, hJ⟩ := exists_norm_le_coeff_sum_map_of_isometry i hi w hw1 hy (fun b => G'.coeff (K b)) b0
  refine ⟨J, ?_⟩
  have hG' : G' = ∑ b, MvPolynomial.monomial (K b) (G'.coeff (K b)) := by
    conv_lhs => rw [MvPolynomial.as_sum G']
    rw [← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp e.symm (fun t : s => MvPolynomial.monomial (t : Fin m →₀ ℕ)
      (G'.coeff t))).symm
  rw [hKb0] at hJ
  have hae : MvPolynomial.aeval (fun a => map i (x a)) G' =
      ∑ b, G'.coeff (K b) • map i (w b) := by
    conv_lhs => rw [hG']
    rw [haev]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [w]
    rw [map_finsuppProd]
    simp [map_pow]
  rw [hae]; exact hJ

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end CoefficientMinorsIsometry

section FrobeniusRootComponents

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {P : Type u} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ}
  (N : ℕ)

noncomputable def exponentOfFin (K : Fin m → Fin (p ^ N)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (K l : ℕ)

noncomputable def iterFrobeniusRootComponent (f : MvPowerSeries (Fin m) P) (K : Fin m → Fin (p ^ N)) :
    MvPowerSeries (Fin m) P :=
  fun L => (iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • L) f)

lemma coeff_iterFrobeniusRootComponent (f : MvPowerSeries (Fin m) P) (K : Fin m → Fin (p ^ N)) (L : Fin m →₀ ℕ) :
    coeff L (iterFrobeniusRootComponent N f K) = (iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • L) f) := rfl

lemma iterateFrobeniusEquiv_symm_pow (c : P) : ((iterateFrobeniusEquiv P p N).symm c) ^ p ^ N = c := by
  have := (iterateFrobeniusEquiv P p N).apply_symm_apply c
  rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this

omit [PerfectRing P p] in
lemma coeff_pow_char_pow_eq_coeff_expand_pow (g : MvPowerSeries (Fin m) P) (L : Fin m →₀ ℕ) :
    coeff L (g ^ p ^ N) = (coeff L (expand (p ^ N)
      (pow_ne_zero N (Fact.out : p.Prime).ne_zero) g)) ^ p ^ N := by
  haveI : ExpChar P p := ExpChar.prime (Fact.out : p.Prime)
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero g N, coeff_map,
    iterateFrobenius_def]

lemma eq_sum_monomial_mul_iterFrobeniusRootComponent_pow (f : MvPowerSeries (Fin m) P) :
    f = ∑ K : Fin m → Fin (p ^ N), monomial (exponentOfFin N K) (1 : P) * iterFrobeniusRootComponent N f K ^ p ^ N := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  ext I
  rw [map_sum]
  let K0 : Fin m → Fin (p ^ N) := fun l => ⟨I l % p ^ N, Nat.mod_lt _ hq⟩
  let Jq : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => I l / p ^ N
  have hK0 : exponentOfFin N K0 ≤ I := fun l => by simp [exponentOfFin, K0, Nat.mod_le]
  have hIq : I - exponentOfFin N K0 = p ^ N • Jq := by
    ext l
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, exponentOfFin, K0, Jq,
      Finsupp.coe_equivFunOnFinite_symm]
    have := Nat.div_add_mod (I l) (p ^ N)
    omega
  have hI : exponentOfFin N K0 + p ^ N • Jq = I := by rw [← hIq]; exact add_tsub_cancel_of_le hK0
  rw [Finset.sum_eq_single K0]
  · rw [coeff_monomial_mul, if_pos hK0, one_mul, coeff_pow_char_pow_eq_coeff_expand_pow, hIq, coeff_expand_smul, coeff_iterFrobeniusRootComponent, hI,
      iterateFrobeniusEquiv_symm_pow]
  · intro K _ hK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char_pow_eq_coeff_expand_pow]
      obtain ⟨l, hl⟩ : ∃ l, K l ≠ K0 l := by
        by_contra h; push Not at h; exact hK (funext h)
      have hnd : ¬ p ^ N ∣ (I - exponentOfFin N K) l := by
        intro hd
        apply hl; ext
        have hle' := hle l
        simp only [exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hle'
        simp only [Finsupp.coe_tsub, Pi.sub_apply, exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hd
        simp only [K0]
        have h1 := (K l).2
        obtain ⟨c, hc⟩ := hd
        have : I l = K l + p ^ N * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp.ne_zero) _ hnd,
        zero_pow (pow_ne_zero _ hp.ne_zero)]
    · rfl
  · intro h; exact absurd (Finset.mem_univ K0) h

lemma prod_X_pow_eq_monomial (e : Fin m → ℕ) :
    ∏ l, (X l : MvPowerSeries (Fin m) P) ^ e l =
      monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  classical
  have : Finsupp.equivFunOnFinite.symm e = ∑ l, Finsupp.single l (e l) := by
    ext l'; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [this]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

end


section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [PerfectRing P p] {m : ℕ} {O : Subalgebra P (MvPowerSeries (Fin m) P)}
  {E : Type u} [Field E] [CharP E p]

omit [IsUltrametricDist P] [CharP P p] [PerfectRing P p] in
lemma coeff_apply_pow_char_pow_eq_zero (tay : E →+* MvPowerSeries (Fin m) E) (N : ℕ) (a : E) (J : Fin m →₀ ℕ)
    (hJ0 : J ≠ 0) (hJ : ∀ l, J l < p ^ N) : coeff J (tay (a ^ p ^ N)) = 0 := by
  haveI : ExpChar E p := ExpChar.prime (Fact.out : p.Prime)
  rw [map_pow, ← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero (tay a) N, coeff_map]
  obtain ⟨l, hl⟩ : ∃ l, J l ≠ 0 := by
    by_contra h; push Not at h; exact hJ0 (Finsupp.ext h)
  have hnd : ¬ p ^ N ∣ J l := fun hd => hl (Nat.eq_zero_of_dvd_of_lt hd (hJ l))
  rw [coeff_expand_of_not_dvd _ _ _ hnd, map_zero]

lemma hasBoundedCoeffs_iterFrobeniusRootComponent {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (N : ℕ) (K : Fin m → Fin (p ^ N)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (iterFrobeniusRootComponent N f K) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_iterFrobeniusRootComponent]
  set t := ‖(iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • J) f)‖
  have ht : t ^ p ^ N ≤ C0 := by
    rw [← norm_pow, iterateFrobeniusEquiv_symm_pow]; exact hC _
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact ((le_self_pow₀ h1.le (pow_ne_zero N (Fact.out : p.Prime).ne_zero)).trans ht).trans
      (le_max_right _ _)

lemma coeffNormLe_iterFrobeniusRootComponent {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLe 1 f) (N : ℕ) (K : Fin m → Fin (p ^ N)) :
    CoeffNormLe 1 (iterFrobeniusRootComponent N f K) := by
  intro J
  rw [coeff_iterFrobeniusRootComponent]
  set t := ‖(iterateFrobeniusEquiv P p N).symm (coeff (exponentOfFin N K + p ^ N • J) f)‖
  have ht : t ^ p ^ N ≤ 1 := by rw [← norm_pow, iterateFrobeniusEquiv_symm_pow]; exact hf _
  by_contra h1
  push Not at h1
  have := one_lt_pow₀ h1 (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
  linarith

variable (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (u : Fin m → O)

noncomputable def iterFrobeniusRootComponentBounded (N : ℕ) (f : O) (K : Fin m → Fin (p ^ N)) : O :=
  ⟨iterFrobeniusRootComponent N (f : MvPowerSeries (Fin m) P) K, (hO _).2 (hasBoundedCoeffs_iterFrobeniusRootComponent ((hO _).1 f.2) N K)⟩

noncomputable def taylorMonomial (N : ℕ) (K : Fin m → Fin (p ^ N)) : MvPowerSeries (Fin m) O :=
  ∏ l, (C (u l) + X l) ^ (K l : ℕ)

noncomputable def taylorCoeff (N : ℕ) (f : O) (J : Fin m →₀ ℕ) : O :=
  ∑ K : Fin m → Fin (p ^ N), coeff J (taylorMonomial u N K) * iterFrobeniusRootComponentBounded hO N f K ^ p ^ N

variable {hO u}

lemma eq_sum_prod_pow_mul_iterFrobeniusRootComponentBounded (hu : ∀ l, (u l : MvPowerSeries (Fin m) P) = X l) (N : ℕ) (f : O) :
    f = ∑ K : Fin m → Fin (p ^ N), (∏ l, u l ^ (K l : ℕ)) * iterFrobeniusRootComponentBounded hO N f K ^ p ^ N := by
  apply Subtype.ext
  conv_lhs => rw [eq_sum_monomial_mul_iterFrobeniusRootComponent_pow N (f : MvPowerSeries (Fin m) P)]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finset_prod, hu, iterFrobeniusRootComponentBounded]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [prod_X_pow_eq_monomial]; rfl

end


section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [PerfectRing P p] {m : ℕ} {O : Subalgebra P (MvPowerSeries (Fin m) P)}
  {E : Type u} [Field E] [CharP E p] {hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} {u : Fin m → O}

omit [NormedField P] [IsUltrametricDist P] [CharP P p] [PerfectRing P p] in
lemma coeff_pow_char_pow_eq_zero (g : MvPowerSeries (Fin m) E) (N : ℕ) (J : Fin m →₀ ℕ)
    (hJ0 : J ≠ 0) (hJ : ∀ l, J l < p ^ N) : coeff J (g ^ p ^ N) = 0 := by
  haveI : ExpChar E p := ExpChar.prime (Fact.out : p.Prime)
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero g N, coeff_map]
  obtain ⟨l, hl⟩ : ∃ l, J l ≠ 0 := by
    by_contra h; push Not at h; exact hJ0 (Finsupp.ext h)
  have hnd : ¬ p ^ N ∣ J l := fun hd => hl (Nat.eq_zero_of_dvd_of_lt hd (hJ l))
  rw [coeff_expand_of_not_dvd _ _ _ hnd, map_zero]

variable (hu : ∀ l, (u l : MvPowerSeries (Fin m) P) = X l)
include hu

theorem coeff_taylor_apply_eq_taylorCoeff (ψ : O →+* E) (tay : E →+* MvPowerSeries (Fin m) E)
    (htc : ∀ x, constantCoeff (tay x) = x) (htu : ∀ l, tay (ψ (u l)) = C (ψ (u l)) + X l)
    (N : ℕ) (f : O) (J : Fin m →₀ ℕ) (hJ : ∀ l, J l < p ^ N) :
    coeff J (tay (ψ f)) = ψ (taylorCoeff hO u N f J) := by
  classical
  conv_lhs => rw [eq_sum_prod_pow_mul_iterFrobeniusRootComponentBounded (hO := hO) hu N f]
  simp only [map_sum, map_mul, map_pow, map_prod, taylorCoeff]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hW : map ψ (taylorMonomial u N K) = ∏ l, tay (ψ (u l)) ^ (K l : ℕ) := by
    simp [taylorMonomial, htu, map_prod]
  rw [coeff_mul, Finset.sum_eq_single (J, 0)]
  · rw [← hW, coeff_map, coeff_zero_eq_constantCoeff_apply, map_pow, htc]
  · rintro ⟨J1, J2⟩ hmem hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    simp only at hmem
    have hJ2 : J2 ≠ 0 := by
      rintro rfl; apply hne; rw [add_zero] at hmem; rw [hmem]
    have hle : ∀ l, J2 l < p ^ N := fun l => by
      have := congrArg (fun F => F l) hmem
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      have := hJ l; omega
    rw [coeff_pow_char_pow_eq_zero _ N J2 hJ2 hle, mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero J)) h

theorem constantCoeff_taylorCoeff (N : ℕ) (f : O) (J : Fin m →₀ ℕ) (hJ : ∀ l, J l < p ^ N) :
    constantCoeff (taylorCoeff hO u N f J : MvPowerSeries (Fin m) P) =
      coeff J (f : MvPowerSeries (Fin m) P) := by
  classical
  set φ : O →+* P := (constantCoeff (σ := Fin m) (R := P)).comp (O.val : O →+* MvPowerSeries (Fin m) P)
    with hφ
  have hφu : ∀ l, φ (u l) = 0 := by intro l; simp [φ, hu]
  have hW : ∀ K : Fin m → Fin (p ^ N), φ (coeff J (taylorMonomial u N K)) = if J = exponentOfFin N K then 1 else 0 := by
    intro K
    rw [← coeff_map]
    have : map φ (taylorMonomial u N K) = monomial (exponentOfFin N K) (1 : P) := by
      simp only [taylorMonomial, map_prod, map_pow, map_add, map_C, map_X, hφu, map_zero, zero_add]
      rw [prod_X_pow_eq_monomial]; rfl
    rw [this, coeff_monomial]
  have h1 : constantCoeff (taylorCoeff hO u N f J : MvPowerSeries (Fin m) P) = φ (taylorCoeff hO u N f J) := rfl
  rw [h1]
  simp only [taylorCoeff, map_sum, map_mul, map_pow, hW]
  set KJ : Fin m → Fin (p ^ N) := fun l => ⟨J l, hJ l⟩ with hKJdef
  have hKJ : exponentOfFin N KJ = J := by ext l; simp [exponentOfFin, KJ]
  rw [Finset.sum_eq_single KJ]
  · rw [if_pos hKJ.symm, one_mul]
    show (constantCoeff (iterFrobeniusRootComponent N (f : MvPowerSeries (Fin m) P) KJ)) ^ p ^ N = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_iterFrobeniusRootComponent, smul_zero, add_zero, iterateFrobeniusEquiv_symm_pow, hKJ]
  · intro K _ hK
    rw [if_neg, zero_mul]
    intro h; apply hK
    funext l; apply Fin.ext
    have := congrArg (fun F => F l) h
    simp [exponentOfFin, KJ] at this ⊢; omega
  · simp

omit hu in
def CoeffsIntegral (W : MvPowerSeries (Fin m) O) : Prop :=
  ∀ J, CoeffNormLe 1 (((coeff J W : O)) : MvPowerSeries (Fin m) P)

omit hu in
lemma coeffsIntegral_mul {A B : MvPowerSeries (Fin m) O} (hA : CoeffsIntegral A) (hB : CoeffsIntegral B) : CoeffsIntegral (A * B) := by
  intro J
  rw [coeff_mul, AddSubmonoidClass.coe_finsetSum]
  refine coeffNormLe_sum _ zero_le_one _ fun q _ => ?_
  rw [MulMemClass.coe_mul]
  simpa using (hA q.1).mul zero_le_one zero_le_one (hB q.2)

omit hu in
lemma coeffsIntegral_one : CoeffsIntegral (1 : MvPowerSeries (Fin m) O) := by
  classical
  intro J
  rw [coeff_one]
  split_ifs
  · simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : MvPowerSeries (Fin m) P))
  · simpa using coeffNormLe_zero (σ := Fin m) (P := P) zero_le_one

omit hu in
lemma coeffsIntegral_pow {A : MvPowerSeries (Fin m) O} (hA : CoeffsIntegral A) (n : ℕ) : CoeffsIntegral (A ^ n) := by
  induction n with
  | zero => simpa using coeffsIntegral_one
  | succ n ih => rw [pow_succ]; exact coeffsIntegral_mul ih hA

omit hu in
lemma coeffsIntegral_prod {ι : Type*} (s : Finset ι) (A : ι → MvPowerSeries (Fin m) O) (h : ∀ i ∈ s, CoeffsIntegral (A i)) :
    CoeffsIntegral (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsIntegral_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsIntegral_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffsIntegral_C_add_X (l : Fin m) : CoeffsIntegral (C (u l) + X l : MvPowerSeries (Fin m) O) := by
  classical
  intro J
  rw [map_add, coeff_C, coeff_X, AddMemClass.coe_add]
  refine CoeffNormLe.add ?_ ?_
  · split_ifs
    · rw [hu]; intro I; rw [coeff_X]; split_ifs <;> simp
    · simpa using coeffNormLe_zero (σ := Fin m) (P := P) zero_le_one
  · split_ifs
    · simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : MvPowerSeries (Fin m) P))
    · simpa using coeffNormLe_zero (σ := Fin m) (P := P) zero_le_one

theorem coeffNormLe_taylorCoeff (N : ℕ) (f : O) (hf : CoeffNormLe 1 (f : MvPowerSeries (Fin m) P)) (J : Fin m →₀ ℕ) :
    CoeffNormLe 1 (taylorCoeff hO u N f J : MvPowerSeries (Fin m) P) := by
  rw [taylorCoeff, AddSubmonoidClass.coe_finsetSum]
  refine coeffNormLe_sum _ zero_le_one _ fun K _ => ?_
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  have hW : CoeffsIntegral (taylorMonomial u N K) := coeffsIntegral_prod _ _ fun l _ => coeffsIntegral_pow (coeffsIntegral_C_add_X hu l) _
  simpa [iterFrobeniusRootComponentBounded] using (hW J).mul zero_le_one zero_le_one ((coeffNormLe_iterFrobeniusRootComponent hf N K).pow _)

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end FrobeniusRootComponents
