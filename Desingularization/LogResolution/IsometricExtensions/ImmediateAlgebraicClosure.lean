module

public import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
public import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound

@[expose] public section

section FrobeniusCoefficients

open scoped NNReal

universe u
namespace Desingularization.LogResolution.FiberSystems.LinearPartJacobian

section
variable {P : Type u} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] {m : ℕ}

lemma pow_char_eq_sum_monomial (T : MvPolynomial (Fin m) P) :
    T ^ p = ∑ v ∈ T.support, MvPolynomial.monomial (p • v) (T.coeff v ^ p) := by
  conv_lhs => rw [T.as_sum]
  rw [sum_pow_char]
  simp [MvPolynomial.monomial_pow]

lemma coeff_pow_char_smul (T : MvPolynomial (Fin m) P) (J : Fin m →₀ ℕ) :
    (T ^ p).coeff (p • J) = T.coeff J ^ p := by
  classical
  rw [pow_char_eq_sum_monomial, MvPolynomial.coeff_sum]
  have hinj : ∀ v : Fin m →₀ ℕ, p • v = p • J ↔ v = J := fun v => by
    constructor
    · intro h
      ext i
      have := congrArg (· i) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos this
    · rintro rfl
      rfl
  simp only [MvPolynomial.coeff_monomial, hinj]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_pow (Fact.out : p.Prime).ne_zero]

lemma dvd_of_coeff_pow_ne_zero (S : MvPolynomial (Fin m) P) (b : Fin m →₀ ℕ) (hb : (S ^ p).coeff b ≠ 0) :
    ∀ i, p ∣ b i := by
  classical
  rw [pow_char_eq_sum_monomial, MvPolynomial.coeff_sum] at hb
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [MvPolynomial.coeff_monomial] at hv
  split_ifs at hv with h
  · intro i
    rw [← h]
    simp
  · exact absurd rfl hv

lemma coeff_mul_pow_char_smul_eq_zero (G S : MvPolynomial (Fin m) P)
    (hG : ∀ v : Fin m →₀ ℕ, (∀ i, p ∣ v i) → G.coeff v = 0) (J : Fin m →₀ ℕ) :
    (G * S ^ p).coeff (p • J) = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases hb : (S ^ p).coeff ab.2 = 0
  · rw [hb, mul_zero]
  · have h2 := dvd_of_coeff_pow_ne_zero S ab.2 hb
    have h1 : ∀ i, p ∣ ab.1 i := fun i => by
      have e : ab.1 i + ab.2 i = p * J i := by
        have := congrArg (· i) hab
        simpa using this
      exact (Nat.dvd_add_left (h2 i)).mp (e ▸ dvd_mul_right p (J i))
    rw [hG _ h1, zero_mul]

lemma exists_eq_pow_char_add [IsAlgClosed P] (G : MvPolynomial (Fin m) P) : ∃ R G1 : MvPolynomial (Fin m) P,
    G = R ^ p + G1 ∧ ∀ v : Fin m →₀ ℕ, (∀ i, p ∣ v i) → G1.coeff v = 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  let s := G.support.filter (fun v => ∀ i, p ∣ v i)
  let rt : P → P := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
  have hrt : ∀ c, rt c ^ p = c := fun c =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
  let dv : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) := fun v => Finsupp.mapRange (· / p) (Nat.zero_div p) v
  let R := ∑ v ∈ s, MvPolynomial.monomial (dv v) (rt (G.coeff v))
  have hR : R ^ p = ∑ v ∈ s, MvPolynomial.monomial v (G.coeff v) := by
    simp only [R]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hdv : p • dv v = v := by
      ext i
      have := (Finset.mem_filter.mp hv).2 i
      simp [dv, Nat.mul_div_cancel' this]
    rw [MvPolynomial.monomial_pow, hrt, hdv]
  refine ⟨R, G - R ^ p, by ring, fun v hv => ?_⟩
  rw [MvPolynomial.coeff_sub, hR, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · ring
  · have : v ∉ G.support := fun hs => h (Finset.mem_filter.mpr ⟨hs, hv⟩)
    rw [MvPolynomial.notMem_support_iff.mp this]
    ring
end

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E] [NormedAlgebra P E] {m : ℕ}

lemma norm_aeval_le_of_norm_coeff_le (y : Fin m → E) (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ I, ‖G.coeff I‖ ≤ C) : ‖MvPolynomial.aeval y G‖ ≤ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [norm_mul, norm_algebraMap']
  have : ‖∏ i ∈ d.support, y i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hy i)
  calc ‖G.coeff d‖ * ‖∏ i ∈ d.support, y i ^ d i‖ ≤ C * 1 :=
        mul_le_mul (h d) this (norm_nonneg _) hC
    _ = C := mul_one C

lemma exists_norm_coeff_max (G : MvPolynomial (Fin m) P) : ∃ I, ∀ J, ‖G.coeff J‖ ≤ ‖G.coeff I‖ := by
  classical
  rcases G.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, fun J => ?_⟩
    have : J ∉ G.support := by simp [h]
    rw [MvPolynomial.notMem_support_iff.mp this, norm_zero]
    exact norm_nonneg _
  · obtain ⟨I, -, hI⟩ := Finset.exists_max_image G.support (fun I => ‖G.coeff I‖) h
    refine ⟨I, fun J => ?_⟩
    by_cases hJ : J ∈ G.support
    · exact hI J hJ
    · rw [MvPolynomial.notMem_support_iff.mp hJ, norm_zero]
      exact norm_nonneg _

lemma exists_norm_aeval_le_norm_coeff (y : Fin m → E) (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) :
    ∃ I, ‖MvPolynomial.aeval y G‖ ≤ ‖G.coeff I‖ := by
  obtain ⟨I, hI⟩ := exists_norm_coeff_max G
  exact ⟨I, norm_aeval_le_of_norm_coeff_le y hy G (norm_nonneg _) hI⟩
end

lemma sphericallyComplete_of_surjective_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (hf : ∀ a b, dist (f a) (f b) = dist a b) (hs : Function.Surjective f)
    (h : Desingularization.AbsorbingWords.SphericallyComplete X) : Desingularization.AbsorbingWords.SphericallyComplete Y := by
  intro S hne hpair
  let S' : Set (X × ℝ) := {q | (f q.1, q.2) ∈ S}
  have hne' : S'.Nonempty := by
    obtain ⟨⟨y0, r⟩, hy⟩ := hne
    obtain ⟨x0, rfl⟩ := hs y0
    exact ⟨(x0, r), hy⟩
  have hpair' : ∀ a ∈ S', ∀ b ∈ S',
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    intro a ha b hb
    obtain ⟨w, hw1, hw2⟩ := hpair _ ha _ hb
    obtain ⟨x, rfl⟩ := hs w
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hw1 ⊢
      rw [← hf]
      exact hw1
    · rw [Metric.mem_closedBall] at hw2 ⊢
      rw [← hf]
      exact hw2
  obtain ⟨x, hx⟩ := h S' hne' hpair'
  refine ⟨f x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  intro q hq
  obtain ⟨x1, hx1⟩ := hs q.1
  have hq' : (x1, q.2) ∈ S' := by
    show (f x1, q.2) ∈ S
    rw [hx1]
    exact hq
  have := hx _ hq'
  rw [Metric.mem_closedBall] at this ⊢
  rw [← hx1, hf]
  exact this

end Desingularization.LogResolution.FiberSystems.LinearPartJacobian

end FrobeniusCoefficients

section ClosureOfFrobenius

open scoped NNReal

universe u
namespace Desingularization.LogResolution.FiberSystems.LinearPartJacobian

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]
lemma norm_sub_le_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_eq_of_norm_sub_lt {w d : E} (h : ‖w - d‖ < ‖w‖) : ‖d‖ = ‖w‖ := by
  have h1 : ‖d‖ ≤ ‖w‖ := by
    have := norm_sub_le_max w (w - d)
    rw [sub_sub_cancel, max_eq_left h.le] at this; exact this
  refine le_antisymm h1 (not_lt.mp fun h2 => ?_)
  have := norm_sub_le_max d (d - w)
  rw [sub_sub_cancel] at this
  have e : ‖d - w‖ = ‖w - d‖ := norm_sub_rev _ _
  rw [e] at this
  exact absurd (lt_of_le_of_lt this (max_lt h2 h)) (lt_irrefl _)
end

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E] [NormedAlgebra P E]
  {p : ℕ} [Fact p.Prime] [CharP P p] {m : ℕ} (y : Fin m → E)

lemma exists_eq_aeval_div_aeval {f : E} (hf : f ∈ IntermediateField.adjoin P (Set.range y)) :
    ∃ A Q : MvPolynomial (Fin m) P, MvPolynomial.aeval y Q ≠ 0 ∧
    f = MvPolynomial.aeval y A / MvPolynomial.aeval y Q := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff P y f).mp hf
  by_cases hs : MvPolynomial.aeval y s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

lemma aeval_mem (A : MvPolynomial (Fin m) P) :
    MvPolynomial.aeval y A ∈ IntermediateField.adjoin P (Set.range y) := by
  rw [MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => IntermediateField.algebraMap_mem _ _)
    fun i => IntermediateField.subset_adjoin P _ ⟨i, rfl⟩

lemma pow_norm_le_norm_aeval_div_pow_sub_pow (hy : ∀ a, ‖y a‖ ≤ 1)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖)
    (G1 Q : MvPolynomial (Fin m) P) (hG1 : ∀ v : Fin m →₀ ℕ, (∀ i, p ∣ v i) → G1.coeff v = 0)
    (hQ : MvPolynomial.aeval y Q ≠ 0) {d : E} (hd : d ∈ IntermediateField.adjoin P (Set.range y)) :
    ‖d‖ ^ p ≤ ‖MvPolynomial.aeval y G1 / MvPolynomial.aeval y Q ^ p - d ^ p‖ := by
  obtain ⟨D, S, hS, rfl⟩ := exists_eq_aeval_div_aeval y hd
  set T := D * Q
  obtain ⟨J0, hJ0⟩ := exists_norm_aeval_le_norm_coeff y hy T
  have hc : (G1 * S ^ p - T ^ p).coeff (p • J0) = - T.coeff J0 ^ p := by
    rw [MvPolynomial.coeff_sub, coeff_mul_pow_char_smul_eq_zero G1 S hG1, coeff_pow_char_smul]; ring
  have claim : ‖MvPolynomial.aeval y T‖ ^ p ≤ ‖MvPolynomial.aeval y (G1 * S ^ p - T ^ p)‖ := by
    calc ‖MvPolynomial.aeval y T‖ ^ p ≤ ‖T.coeff J0‖ ^ p := pow_le_pow_left₀ (norm_nonneg _) hJ0 p
      _ = ‖(G1 * S ^ p - T ^ p).coeff (p • J0)‖ := by rw [hc, norm_neg, norm_pow]
      _ ≤ _ := hG _ _
  simp only [T, map_sub, map_mul, map_pow] at claim
  set g1 := MvPolynomial.aeval y G1
  set q := MvPolynomial.aeval y Q
  set s := MvPolynomial.aeval y S
  set dd := MvPolynomial.aeval y D
  have e : g1 / q ^ p - (dd / s) ^ p = (g1 * s ^ p - (dd * q) ^ p) / (q * s) ^ p := by
    rw [div_pow, div_sub_div _ _ (pow_ne_zero p hQ) (pow_ne_zero p hS)]; ring
  rw [e]
  simp only [norm_div, norm_pow, div_pow]
  rw [norm_mul, div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr hS) _)
      (pow_pos (mul_pos (norm_pos_iff.mpr hQ) (norm_pos_iff.mpr hS)) _)]
  rw [norm_mul] at claim
  calc ‖dd‖ ^ p * (‖q‖ * ‖s‖) ^ p = (‖dd‖ * ‖q‖) ^ p * ‖s‖ ^ p := by ring
    _ ≤ ‖g1 * s ^ p - (dd * q) ^ p‖ * ‖s‖ ^ p :=
        mul_le_mul_of_nonneg_right claim (pow_nonneg (norm_nonneg _) _)

lemma mem_closure_of_pow_char_mem_closure [IsAlgClosed P] (hy : ∀ a, ‖y a‖ ≤ 1)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ IntermediateField.adjoin P (Set.range y), ‖x - c‖ < ‖x‖)
    (z : E)
    (hz : z ^ p ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)) :
    z ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E) := by
  have hp := (Fact.out : p.Prime)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap P E).injective p
  rw [Metric.mem_closure_iff] at hz ⊢
  intro ε hε
  obtain ⟨f, hf, hdist⟩ := hz (ε ^ p) (pow_pos hε p)
  rw [dist_eq_norm] at hdist
  obtain ⟨A, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval y hf
  obtain ⟨R, G1, hdec, hG1⟩ := exists_eq_pow_char_add (p := p) (A * Q ^ (p - 1))
  set q := MvPolynomial.aeval y Q
  set a := MvPolynomial.aeval y R / q
  have ha : a ∈ IntermediateField.adjoin P (Set.range y) :=
    div_mem (aeval_mem y R) (aeval_mem y Q)
  have hid : MvPolynomial.aeval y A / q - a ^ p = MvPolynomial.aeval y G1 / q ^ p := by
    have h1 : MvPolynomial.aeval y A * q ^ (p - 1) =
        MvPolynomial.aeval y R ^ p + MvPolynomial.aeval y G1 := by
      have := congrArg (MvPolynomial.aeval y) hdec
      simpa [map_add, map_mul, map_pow] using this
    have hp1 : q ^ p = q ^ (p - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    simp only [a, div_pow]
    rw [hp1]
    field_simp
    linear_combination h1
  refine ⟨a, ha, ?_⟩
  rw [dist_eq_norm]
  set w := z - a
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact hε
  obtain ⟨d, hd, hwd⟩ := himm w hw
  have hnd : ‖d‖ = ‖w‖ := norm_eq_of_norm_sub_lt hwd
  have h1 : ‖w ^ p - d ^ p‖ < ‖w‖ ^ p := by
    rw [← sub_pow_char, norm_pow]
    exact pow_lt_pow_left₀ hwd (norm_nonneg _) hp.ne_zero
  have h2 := pow_norm_le_norm_aeval_div_pow_sub_pow y hy hG G1 Q hG1 hQ hd
  have e : MvPolynomial.aeval y G1 / q ^ p - d ^ p =
      (w ^ p - d ^ p) - (z ^ p - MvPolynomial.aeval y A / q) := by
    rw [← hid]; simp only [w]; rw [sub_pow_char]; ring
  rw [e, hnd] at h2
  have h3 : ‖w‖ ^ p ≤ ‖z ^ p - MvPolynomial.aeval y A / q‖ := by
    by_contra hcon
    push Not at hcon
    have := norm_sub_le_max (w ^ p - d ^ p) (z ^ p - MvPolynomial.aeval y A / q)
    exact absurd (lt_of_le_of_lt (h2.trans this) (max_lt h1 hcon)) (lt_irrefl _)
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hp.ne_zero).mp (lt_of_le_of_lt h3 hdist)

end
end Desingularization.LogResolution.FiberSystems.LinearPartJacobian

end ClosureOfFrobenius

section SphericallyCompleteFieldRange

open scoped NNReal

universe u
namespace Desingularization.LogResolution.FiberSystems.LinearPartJacobian

lemma exists_isSeparable_pow_char_pow {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime] [CharP K p]
    (x : L) (hx : IsIntegral K x) : ∃ n, IsSeparable K (x ^ p ^ n) := by
  obtain ⟨n, g, hg, hexp⟩ := Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hx)
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have h0 : Polynomial.aeval (x ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hexp, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd K _ h0)

lemma isAlgebraic_toSubfield {F E : Type*} [Field F] [Field E] [Algebra F E] (F0 : IntermediateField F E)
    {x : E} (hx : IsAlgebraic F0 x) : IsAlgebraic F0.toSubfield x := by
  obtain ⟨f, hf0, hfx⟩ := hx
  let φ : F0 →+* F0.toSubfield :=
    { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hf0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap F0.toSubfield E).comp φ = algebraMap F0 E := RingHom.ext fun z => rfl
  rw [this, ← Polynomial.aeval_def, hfx]

section
variable {P E : Type u} [NormedField P] [NormedField E] [NormedAlgebra P E] {m : ℕ} (y : Fin m → E)

lemma toSubfield_adjoin_eq_sup_closure :
    (IntermediateField.adjoin P (Set.range y)).toSubfield =
      (algebraMap P E).fieldRange ⊔ Subfield.closure (Set.range y) := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, ← RingHom.coe_fieldRange,
    Subfield.closure_eq]

lemma fieldRange_le_adjoin :
    ∀ c ∈ (algebraMap P E).fieldRange, c ∈ IntermediateField.adjoin P (Set.range y) := by
  rintro c ⟨c', rfl⟩
  exact IntermediateField.algebraMap_mem _ _

lemma aeval_fieldRange_mem_adjoin (A : MvPolynomial (Fin m) (algebraMap P E).fieldRange) :
    MvPolynomial.aeval y A ∈ IntermediateField.adjoin P (Set.range y) := by
  rw [MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => fieldRange_le_adjoin y _ (A.coeff i).2)
    fun i => IntermediateField.subset_adjoin P _ ⟨i, rfl⟩

lemma aeval_map_rangeRestrictField (A : MvPolynomial (Fin m) P) :
    MvPolynomial.aeval y (MvPolynomial.map (algebraMap P E).rangeRestrictField A) =
      MvPolynomial.aeval y A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

lemma coeff_map_rangeRestrictField (A : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    (((MvPolynomial.map (algebraMap P E).rangeRestrictField A).coeff I : (algebraMap P E).fieldRange) : E) =
      algebraMap P E (A.coeff I) := by
  rw [MvPolynomial.coeff_map]; rfl

lemma norm_coeff_le_norm_eval_of_coeff_mem_fieldRange (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) :
    ∀ G : MvPolynomial (Fin m) E, (∀ I, G.coeff I ∈ (algebraMap P E).fieldRange) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖ := by
  classical
  intro G hc I
  choose c hc' using fun J => (RingHom.mem_fieldRange).mp (hc J)
  let G' : MvPolynomial (Fin m) P := ∑ J ∈ G.support, MvPolynomial.monomial J (c J)
  have hmap : MvPolynomial.map (algebraMap P E) G' = G := by
    ext J
    rw [MvPolynomial.coeff_map]
    simp only [G', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · exact hc' J
    · rw [map_zero, MvPolynomial.notMem_support_iff.mp h]
  rw [← hmap, MvPolynomial.eval_map, MvPolynomial.coeff_map, norm_algebraMap', ← MvPolynomial.aeval_def]
  exact hG G' I

lemma sphericallyComplete_fieldRange [IsUltrametricDist E] (hP : Desingularization.AbsorbingWords.SphericallyComplete P) :
    Desingularization.AbsorbingWords.SphericallyComplete (algebraMap P E).fieldRange := by
  refine sphericallyComplete_of_surjective_isometry (fun x => (⟨algebraMap P E x, x, rfl⟩ : (algebraMap P E).fieldRange))
    (fun a b => ?_) (fun z => ?_) hP
  · rw [dist_eq_norm, dist_eq_norm]
    show ‖algebraMap P E a - algebraMap P E b‖ = ‖a - b‖
    rw [← map_sub, norm_algebraMap']
  · obtain ⟨x, hx⟩ := z.2
    exact ⟨x, Subtype.ext hx⟩

lemma isOrthonormalPBasis_empty [IsAlgClosed P] {p : ℕ} [Fact p.Prime] :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis (E := (algebraMap P E).fieldRange) p (Fin.elim0 : Fin 0 → (algebraMap P E).fieldRange) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => m.elim0⟩⟩
  · obtain ⟨c, hc⟩ := x.2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    refine ⟨fun _ => ⟨algebraMap P E r, r, rfl⟩, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    rw [← map_pow, hr, hc]
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique, norm_pow]
    exact le_of_eq (congrArg (fun t => ‖a t‖ ^ p) (Subsingleton.elim _ _))
end

end Desingularization.LogResolution.FiberSystems.LinearPartJacobian

end SphericallyCompleteFieldRange

section ImmediateAlgebraicClosure

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.FiberSystems
open Desingularization.LogResolution.FiberSystems.LinearPartJacobian

theorem immediateAlgebraicMemClosure_of_existsDenseOrthonormalFamily {p : ℕ} [Fact p.Prime] (hS : Desingularization.LogResolution.AlgClosedValuedFields.ExistsDenseOrthonormalFamily.{u} p) : ImmediateAlgebraicMemClosure.{u} p := by
  intro P E _ _ _ _ _ _ m y hP hy hG halg himm x
  have : IsAlgClosed P := hP.ac
  have : CharP E p := charP_of_injective_algebraMap (algebraMap P E).injective p
  set F0 := IntermediateField.adjoin P (Set.range y) with hF0
  set K' := (algebraMap P E).fieldRange with hK'
  set S : Subfield E := K' ⊔ Subfield.closure (Set.range y) with hSdef
  have hS0 : F0.toSubfield = S := toSubfield_adjoin_eq_sup_closure y
  have : CharP S p := ⟨fun k => by
    rw [← CharP.cast_eq_zero_iff E p k]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext (by simpa using h)⟩
  have hxS : IsIntegral S x := by
    have h1 := isAlgebraic_toSubfield F0 (halg x)
    rw [hS0] at h1
    exact h1.isIntegral
  obtain ⟨n, hsep⟩ := exists_isSeparable_pow_char_pow (K := S) (p := p) x hxS
  set θ := x ^ p ^ n with hθdef
  set Kcs : Subfield E := F0.toSubfield.topologicalClosure with hKcs
  have hθ : θ ∈ Kcs := by
    set F : Subfield E := K' ⊔ Subfield.closure (insert θ (Set.range y)) with hF
    obtain ⟨r, β, hβF, hβ1, horth, hdense⟩ := hS E K' F F.topologicalClosure (sphericallyComplete_fieldRange hP.sph)
      (fun r hr => by obtain ⟨a, ha⟩ := hP.onto r hr; exact ⟨_, ⟨a, rfl⟩, by rw [norm_algebraMap', ha]⟩)
      0 m Fin.elim0 y θ isOrthonormalPBasis_empty (norm_coeff_le_norm_eval_of_coeff_mem_fieldRange y hG) hy hsep rfl rfl
    have hβn : ∀ i, ‖β i‖ = 1 := fun i => le_antisymm (hβ1 i).2 (by
      have := horth (fun i' => if i' = i then 1 else 0) i 0
      simpa using this)
    have hr0 : r ≠ 0 := by
      rintro rfl
      obtain ⟨a, h, -, hlt⟩ := hdense 1 (one_mem _) 1 one_pos
      simp at hlt
    have hr1 : r < 2 := by
      by_contra hr2
      push Not at hr2
      set i0 : Fin r := ⟨0, by omega⟩
      set i1 : Fin r := ⟨1, by omega⟩
      have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      have hb0 : β i0 ≠ 0 := fun h => by
        have := hβn i0; rw [h, norm_zero] at this; exact zero_ne_one this
      have hb1 : β i1 ≠ 0 := fun h => by
        have := hβn i1; rw [h, norm_zero] at this; exact zero_ne_one this
      obtain ⟨c, hc, hlt⟩ := himm (β i1 / β i0) (div_ne_zero hb1 hb0)
      obtain ⟨A, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval y hc
      rw [norm_div (β i1), hβn, hβn, div_one] at hlt
      have e : β i1 / β i0 - aeval y A / aeval y Q =
          (β i1 * aeval y Q - β i0 * aeval y A) / (β i0 * aeval y Q) := by
        rw [div_sub_div _ _ hb0 hQ]
      rw [e, norm_div, norm_mul, hβn, one_mul, div_lt_one (norm_pos_iff.mpr hQ)] at hlt
      obtain ⟨I0, hI0⟩ := exists_norm_aeval_le_norm_coeff y hy Q
      have h2 := horth (fun i' => if i' = i1 then MvPolynomial.map (algebraMap P E).rangeRestrictField Q
        else if i' = i0 then -MvPolynomial.map (algebraMap P E).rangeRestrictField A else 0) i1 I0
      simp only [if_true] at h2
      rw [coeff_map_rangeRestrictField, norm_algebraMap'] at h2
      have hsum : (∑ i', β i' * aeval y (if i' = i1 then MvPolynomial.map (algebraMap P E).rangeRestrictField Q
          else if i' = i0 then -MvPolynomial.map (algebraMap P E).rangeRestrictField A else 0)) = β i1 * aeval y Q - β i0 * aeval y A := by
        rw [Finset.sum_eq_add i1 i0 hne (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
        simp only [if_true, if_neg hne.symm, map_neg, aeval_map_rangeRestrictField]
        ring
      rw [hsum] at h2
      linarith
    obtain rfl : r = 1 := by omega
    have hβ0K : β 0 ∈ Kcs := by
      show β 0 ∈ closure (F0.toSubfield : Set E)
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, h, -, hlt⟩ := hdense (β 0 ^ 2) (pow_mem (hβ1 0).1 2) ε hε
      rw [Fin.sum_univ_one] at hlt
      refine ⟨aeval y (a 0) / aeval y h, div_mem (aeval_fieldRange_mem_adjoin y _) (aeval_fieldRange_mem_adjoin y _), ?_⟩
      rw [dist_eq_norm]
      have e : β 0 ^ 2 - β 0 * aeval y (a 0) / aeval y h = β 0 * (β 0 - aeval y (a 0) / aeval y h) := by
        ring
      rw [e, norm_mul, hβn, one_mul] at hlt
      exact hlt
    have hθK1 : θ ∈ F.topologicalClosure :=
      Subfield.le_topologicalClosure _ ((le_sup_right : Subfield.closure (insert θ (Set.range y)) ≤ F)
        (Subfield.subset_closure (Set.mem_insert _ _)))
    have hcl : θ ∈ closure (Kcs : Set E) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, h, -, hlt⟩ := hdense θ hθK1 ε hε
      rw [Fin.sum_univ_one] at hlt
      refine ⟨β 0 * aeval y (a 0) / aeval y h, ?_, by rw [dist_eq_norm]; exact hlt⟩
      rw [mul_div_assoc]
      exact mul_mem hβ0K (Subfield.le_topologicalClosure _ (div_mem (aeval_fieldRange_mem_adjoin y _) (aeval_fieldRange_mem_adjoin y _)))
    rw [(Subfield.isClosed_topologicalClosure _).closure_eq] at hcl
    exact hcl
  have key : ∀ n (z : E), z ^ p ^ n ∈ closure (F0 : Set E) → z ∈ closure (F0 : Set E) := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      apply mem_closure_of_pow_char_mem_closure y hy hG himm z
      apply ih
      rw [← pow_mul, ← pow_succ']
      exact hz
  exact key n x hθ

end Desingularization.LogResolution.FiberSystems

end ImmediateAlgebraicClosure
