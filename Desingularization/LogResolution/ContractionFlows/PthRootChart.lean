module

public import Desingularization.LogResolution.UniformizationStates.TangentModels
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section OrthoPBasisRepresentation

open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [Fact p.Prime] [CharP K p]

theorem exists_bounded_pow_representation_of_isOrthoPBasis {n : ℕ} {τ : Fin n → K} {c : ℝ≥0} (hτ : IsOrthoPBasis v p τ c) (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → K) (C : ℝ≥0), ∀ g : K, ∃ b : ι → K,
      g = ∑ i, m i * b i ^ p ^ N ∧ ∀ i, v (m i * b i ^ p ^ N) ≤ C * v g := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, fun _ => 1, 1, fun g => ⟨fun _ => g, by simp, by simp⟩⟩
  | succ N ih =>
    obtain ⟨ι, _, m, C, h⟩ := ih
    refine ⟨ι × (Fin n → Fin p), inferInstance, fun x => m x.1 * evalMonomial τ x.2 ^ p ^ N,
      c ^ p ^ N * C, fun g => ?_⟩
    obtain ⟨b, hb, hbC⟩ := h g
    choose a ha hac using fun i => hτ.2 (b i)
    refine ⟨fun x => a x.1 x.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      conv_lhs => rw [hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i, sum_pow_char_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_succ']
      ring
    · rintro ⟨i, J⟩
      have h1 : m i * evalMonomial τ J ^ p ^ N * a i J ^ p ^ (N + 1) =
          m i * (evalMonomial τ J * a i J ^ p) ^ p ^ N := by
        rw [mul_pow (evalMonomial τ J), ← pow_mul, ← pow_succ']; ring
      simp only
      rw [h1, map_mul, map_pow]
      calc v (m i) * v (evalMonomial τ J * a i J ^ p) ^ p ^ N ≤ v (m i) * (c * v (b i)) ^ p ^ N := by
            gcongr; exact hac i J
        _ = c ^ p ^ N * v (m i * b i ^ p ^ N) := by rw [map_mul, map_pow, mul_pow]; ring
        _ ≤ c ^ p ^ N * (C * v g) := by gcongr; exact hbC i
        _ = c ^ p ^ N * C * v g := by ring

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP k p]

theorem exists_valuation_derivation_le_of_pow_mem (M : IntermediateField k K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M)
    {ι : Type} [Fintype ι] (m : ι → K) (C : ℝ≥0)
    (hrep : ∀ g : K, ∃ b : ι → K, g = ∑ i, m i * b i ^ p ^ (a + 1) ∧
      ∀ i, v (m i * b i ^ p ^ (a + 1)) ≤ C * v g)
    (D : Derivation k M M) : ∃ C' : ℝ≥0, ∀ g : M, v (D g : K) ≤ C' * v (g : K) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hD : ∀ y : M, D (y ^ p) = 0 := by
    intro y
    rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let F : Subfield K := (iterateFrobenius K p (a + 1)).fieldRange
  have hF : ∀ f : F, ∃ y : M, (f : K) = (y : K) ^ p := by
    rintro ⟨f, hf⟩
    obtain ⟨h, rfl⟩ := RingHom.mem_fieldRange.1 hf
    refine ⟨⟨h ^ p ^ a, hM h⟩, ?_⟩
    simp only [iterateFrobenius_def]
    rw [← pow_mul, ← pow_succ]
  let N : Submodule F K :=
    { carrier := (M : Set K)
      add_mem' := fun hx hy => M.add_mem hx hy
      zero_mem' := M.zero_mem
      smul_mem' := fun f x hx => by
        obtain ⟨y, hy⟩ := hF f
        show (f : K) * x ∈ M
        rw [hy]
        exact M.mul_mem (pow_mem y.2 p) hx }
  let L : N →ₗ[F] K :=
    { toFun := fun x => (D ⟨x.1, x.2⟩ : K)
      map_add' := fun x y => by
        have : (⟨(x + y : N).1, (x + y).2⟩ : M) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ := rfl
        rw [this, map_add]; rfl
      map_smul' := fun f x => by
        obtain ⟨y, hy⟩ := hF f
        have : (⟨(f • x : N).1, (f • x).2⟩ : M) = y ^ p * ⟨x.1, x.2⟩ := by
          apply Subtype.ext
          show (f : K) * x.1 = _
          rw [hy]; rfl
        rw [this, D.leibniz, hD, smul_zero, add_zero, RingHom.id_apply]
        show ((y ^ p * D ⟨x.1, x.2⟩ : M) : K) = (f : K) * _
        rw [hy]; rfl }
  obtain ⟨G, hG⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  let E : K →ₗ[F] K := L.comp G
  have hE : ∀ g : M, E g = D g := by
    intro g
    have : G (N.subtype ⟨g.1, g.2⟩) = ⟨g.1, g.2⟩ := by rw [← LinearMap.comp_apply, hG]; rfl
    show L (G (N.subtype ⟨g.1, g.2⟩)) = _
    rw [this]; rfl
  have hq : ∀ b : K, (b ^ p ^ (a + 1) : K) ∈ F := fun b => RingHom.mem_fieldRange.2 ⟨b, by
    simp [iterateFrobenius_def]⟩
  refine ⟨C * ∑ i, v (E (m i)) / v (m i), fun g => ?_⟩
  obtain ⟨b, hb, hbC⟩ := hrep g
  rw [← hE]
  conv_lhs => rw [hb, map_sum]
  apply Valuation.map_sum_le
  intro i _
  have hsm : m i * b i ^ p ^ (a + 1) = (⟨_, hq (b i)⟩ : F) • m i := by
    rw [Subfield.smul_def]; ring
  rw [hsm, E.map_smul, Subfield.smul_def, smul_eq_mul, map_mul]
  by_cases h0 : m i = 0
  · simp [h0]
  · have hv : v (m i) ≠ 0 := by simpa using h0
    calc v (b i ^ p ^ (a + 1)) * v (E (m i))
        = v (m i * b i ^ p ^ (a + 1)) * (v (E (m i)) / v (m i)) := by
          rw [map_mul]; field_simp
      _ ≤ (C * v g) * ∑ j, v (E (m j)) / v (m j) := by
          gcongr
          · exact hbC i
          · exact Finset.single_le_sum (f := fun j => v (E (m j)) / v (m j))
              (fun j _ => zero_le) (Finset.mem_univ i)
      _ = C * (∑ j, v (E (m j)) / v (m j)) * v g := by ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

end OrthoPBasisRepresentation

section PowVariableCoordinateChange

section CoeffEqZeroBelowTotalDegree

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} {R : Type u} [CommRing R]

def CoeffEqZeroBelowTotalDegree (n : ℕ) (h : MvPowerSeries σ R) : Prop := ∀ I : σ →₀ ℕ, I.degree < n → coeff I h = 0

lemma CoeffEqZeroBelowTotalDegree.zero (n : ℕ) : CoeffEqZeroBelowTotalDegree n (0 : MvPowerSeries σ R) := fun _ _ => by simp

lemma CoeffEqZeroBelowTotalDegree.add {n : ℕ} {f g : MvPowerSeries σ R} (hf : CoeffEqZeroBelowTotalDegree n f) (hg : CoeffEqZeroBelowTotalDegree n g) : CoeffEqZeroBelowTotalDegree n (f + g) :=
  fun I hI => by rw [map_add, hf I hI, hg I hI, add_zero]

lemma CoeffEqZeroBelowTotalDegree.neg {n : ℕ} {f : MvPowerSeries σ R} (hf : CoeffEqZeroBelowTotalDegree n f) : CoeffEqZeroBelowTotalDegree n (-f) :=
  fun I hI => by rw [map_neg, hf I hI, neg_zero]

lemma CoeffEqZeroBelowTotalDegree.sub {n : ℕ} {f g : MvPowerSeries σ R} (hf : CoeffEqZeroBelowTotalDegree n f) (hg : CoeffEqZeroBelowTotalDegree n g) : CoeffEqZeroBelowTotalDegree n (f - g) :=
  fun I hI => by rw [map_sub, hf I hI, hg I hI, sub_zero]

lemma CoeffEqZeroBelowTotalDegree.mono {m n : ℕ} {f : MvPowerSeries σ R} (hf : CoeffEqZeroBelowTotalDegree n f) (h : m ≤ n) : CoeffEqZeroBelowTotalDegree m f :=
  fun I hI => hf I (lt_of_lt_of_le hI h)

lemma CoeffEqZeroBelowTotalDegree.zero_left (f : MvPowerSeries σ R) : CoeffEqZeroBelowTotalDegree 0 f := fun _ hI => absurd hI (Nat.not_lt_zero _)

lemma CoeffEqZeroBelowTotalDegree.mul {a b : ℕ} {f g : MvPowerSeries σ R} (hf : CoeffEqZeroBelowTotalDegree a f) (hg : CoeffEqZeroBelowTotalDegree b g) : CoeffEqZeroBelowTotalDegree (a + b) (f * g) := by
  classical
  intro I hI
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨J, K⟩ hJK
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hJK
  have hd : J.degree + K.degree = I.degree := by rw [← hJK, map_add]
  by_cases hJ : J.degree < a
  · simp [hf J hJ]
  · have : K.degree < b := by omega
    simp [hg K this]

lemma CoeffEqZeroBelowTotalDegree.pow {a : ℕ} {f : MvPowerSeries σ R} (hf : CoeffEqZeroBelowTotalDegree a f) (k : ℕ) : CoeffEqZeroBelowTotalDegree (a * k) (f ^ k) := by
  induction k with
  | zero => exact CoeffEqZeroBelowTotalDegree.zero_left _
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hf

lemma CoeffEqZeroBelowTotalDegree.sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → MvPowerSeries σ R) (h : ∀ i ∈ s, CoeffEqZeroBelowTotalDegree n (f i)) :
    CoeffEqZeroBelowTotalDegree n (∑ i ∈ s, f i) := fun I hI => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi I hI

lemma CoeffEqZeroBelowTotalDegree.prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, CoeffEqZeroBelowTotalDegree (n i) (f i)) : CoeffEqZeroBelowTotalDegree (∑ i ∈ s, n i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CoeffEqZeroBelowTotalDegree.zero_left _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffEqZeroBelowTotalDegree_one_iff {f : MvPowerSeries σ R} : CoeffEqZeroBelowTotalDegree 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h I hI
    have : I = 0 := by
      have h0 : I.degree = 0 := by omega
      ext m
      have : I m ≤ I.degree := by
        rw [Finsupp.degree]
        by_cases hm : m ∈ I.support
        · exact Finset.single_le_sum (f := fun x => I x) (fun _ _ => Nat.zero_le _) hm
        · simp [Finsupp.notMem_support_iff.1 hm]
      simp; omega
    rw [this, coeff_zero_eq_constantCoeff_apply, h]

lemma coeffEqZeroBelowTotalDegree_one_X (m : σ) : CoeffEqZeroBelowTotalDegree 1 (X m : MvPowerSeries σ R) := coeffEqZeroBelowTotalDegree_one_iff.2 (by simp)

lemma eq_of_forall_coeffEqZeroBelowTotalDegree_sub {f g : MvPowerSeries σ R} (h : ∀ n, CoeffEqZeroBelowTotalDegree n (f - g)) : f = g := by
  ext I
  have := h (I.degree + 1) I (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

noncomputable def updateVariable (i : σ) (y : MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun m => if m = i then y else X m

lemma constantCoeff_updateVariable {i : σ} {y : MvPowerSeries σ R} (hy : constantCoeff y = 0) :
    ∀ m, constantCoeff (updateVariable i y m) = 0 := by
  intro m; unfold updateVariable; split_ifs <;> simp [hy]

lemma hasSubst_updateVariable {i : σ} {y : MvPowerSeries σ R} (hy : constantCoeff y = 0) : HasSubst (updateVariable i y) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_updateVariable hy)

lemma coeffEqZeroBelowTotalDegree_subst_sub_subst {a a' : σ → MvPowerSeries σ R} (ha : HasSubst a) (ha' : HasSubst a')
    (u : MvPowerSeries σ R) (N : ℕ)
    (h : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 →
      CoeffEqZeroBelowTotalDegree N ((d.prod fun s e => a s ^ e) - d.prod fun s e => a' s ^ e)) :
    CoeffEqZeroBelowTotalDegree N (subst a u - subst a' u) := by
  intro I hI
  rw [map_sub, coeff_subst ha, coeff_subst ha',
    ← finsum_sub_distrib (coeff_subst_finite ha u I) (coeff_subst_finite ha' u I)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : coeff d u = 0
  · simp [hd]
  · rw [← smul_sub, ← map_sub, h d hd I hI, smul_zero]

lemma finsuppProd_updateVariable_pow (i : σ) (y : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    (d.prod fun s e => updateVariable i y s ^ e) =
      y ^ d i * ∏ s ∈ Finset.univ.erase i, (X s : MvPowerSeries σ R) ^ d s := by
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [updateVariable]
  · apply Finset.prod_congr rfl; intro s hs; simp [updateVariable, Finset.ne_of_mem_erase hs]

lemma coeffEqZeroBelowTotalDegree_pow_sub_pow {n : ℕ} {y y' : MvPowerSeries σ R} (hy : CoeffEqZeroBelowTotalDegree 1 y) (hy' : CoeffEqZeroBelowTotalDegree 1 y') (h : CoeffEqZeroBelowTotalDegree n (y - y'))
    (k : ℕ) : CoeffEqZeroBelowTotalDegree (n + (k - 1)) (y ^ k - y' ^ k) := by
  rw [← geom_sum₂_mul y y' k, add_comm]
  apply CoeffEqZeroBelowTotalDegree.mul _ h
  apply CoeffEqZeroBelowTotalDegree.sum; intro j hj
  rw [Finset.mem_range] at hj
  exact ((hy.pow j).mul (hy'.pow (k - 1 - j))).mono (by simp only [one_mul]; omega)

lemma coeffEqZeroBelowTotalDegree_subst_updateVariable_sub (i : σ) (u : MvPowerSeries σ R)
    (hu : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 → 1 ≤ d i → 2 ≤ d.degree)
    {y y' : MvPowerSeries σ R} (hy : constantCoeff y = 0) (hy' : constantCoeff y' = 0) {n : ℕ}
    (h : CoeffEqZeroBelowTotalDegree n (y - y')) : CoeffEqZeroBelowTotalDegree (n + 1) (subst (updateVariable i y) u - subst (updateVariable i y') u) := by
  apply coeffEqZeroBelowTotalDegree_subst_sub_subst (hasSubst_updateVariable hy) (hasSubst_updateVariable hy') u
  intro d hd
  rw [finsuppProd_updateVariable_pow, finsuppProd_updateVariable_pow, ← sub_mul]
  by_cases hdi : d i = 0
  · rw [hdi, pow_zero, pow_zero, sub_self, zero_mul]; exact CoeffEqZeroBelowTotalDegree.zero _
  · have h2 := hu d hd (Nat.one_le_iff_ne_zero.2 hdi)
    have hX : CoeffEqZeroBelowTotalDegree (∑ s ∈ Finset.univ.erase i, d s)
        (∏ s ∈ Finset.univ.erase i, (X s : MvPowerSeries σ R) ^ d s) :=
      CoeffEqZeroBelowTotalDegree.prod _ _ _ (fun s _ => by simpa using (coeffEqZeroBelowTotalDegree_one_X (R := R) s).pow (d s))
    have hdeg : d.degree = d i + ∑ s ∈ Finset.univ.erase i, d s := by
      rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact ((coeffEqZeroBelowTotalDegree_pow_sub_pow (coeffEqZeroBelowTotalDegree_one_iff.2 hy) (coeffEqZeroBelowTotalDegree_one_iff.2 hy') h (d i)).mul hX).mono (by omega)

end

section
variable {σ : Type} [Fintype σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_mul_le_one {f g : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (hg : ∀ I, ‖coeff I g‖ ≤ 1) :
    ∀ I, ‖coeff I (f * g)‖ ≤ 1 := by
  classical
  intro I
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro p _
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma norm_coeff_one_le_one : ∀ I, ‖coeff I (1 : MvPowerSeries σ P)‖ ≤ 1 := by
  classical
  intro I; rw [coeff_one]; split_ifs <;> simp

lemma norm_coeff_pow_le_one {f : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (k : ℕ) :
    ∀ I, ‖coeff I (f ^ k)‖ ≤ 1 := by
  induction k with
  | zero => simpa using norm_coeff_one_le_one
  | succ k ih => rw [pow_succ]; exact norm_coeff_mul_le_one ih hf

lemma norm_coeff_finsuppProd_pow_le_one {a : σ → MvPowerSeries σ P} (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1) (d : σ →₀ ℕ) :
    ∀ I, ‖coeff I (d.prod fun s e => a s ^ e)‖ ≤ 1 := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun x : MvPowerSeries σ P => ∀ I, ‖coeff I x‖ ≤ 1)
    (fun x y hx hy => norm_coeff_mul_le_one hx hy) norm_coeff_one_le_one (fun s _ => norm_coeff_pow_le_one (ha s) _)

lemma norm_coeff_subst_le {a : σ → MvPowerSeries σ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha1 : ∀ s I, ‖coeff I (a s)‖ ≤ 1) {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ ≤ B) (e : σ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ B := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB
  intro d _
  rw [smul_eq_mul, norm_mul]
  calc _ ≤ B * 1 := mul_le_mul (hf d) (norm_coeff_finsuppProd_pow_le_one ha1 d e) (norm_nonneg _) hB
    _ = B := mul_one B

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

end CoeffEqZeroBelowTotalDegree

section SubstInverseLimit

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R] (i : σ) (u : MvPowerSeries σ R)

noncomputable def substInverseIterate : ℕ → MvPowerSeries σ R
  | 0 => X i
  | n + 1 => X i - subst (updateVariable i (substInverseIterate n)) u

noncomputable def substInverseLimit : MvPowerSeries σ R := fun J => coeff J (substInverseIterate i u J.degree)

lemma coeff_substInverseLimit (J : σ →₀ ℕ) : coeff J (substInverseLimit i u) = coeff J (substInverseIterate i u J.degree) := rfl

variable {i u}

lemma updateVariable_X : updateVariable i (X i : MvPowerSeries σ R) = X := by
  funext m; unfold updateVariable; split_ifs with h <;> simp [h]

lemma constantCoeff_substInverseIterate (hu0 : constantCoeff u = 0) : ∀ n, constantCoeff (substInverseIterate i u n) = 0
  | 0 => by simp [substInverseIterate]
  | n + 1 => by
    rw [substInverseIterate, map_sub, constantCoeff_subst_eq_zero (hasSubst_updateVariable (constantCoeff_substInverseIterate hu0 n)) (constantCoeff_updateVariable (constantCoeff_substInverseIterate hu0 n)) hu0]
    simp

variable (hu0 : constantCoeff u = 0) (hu : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 → 1 ≤ d i → 2 ≤ d.degree)
include hu0 hu

lemma coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub : ∀ n, CoeffEqZeroBelowTotalDegree (n + 1) (substInverseIterate i u (n + 1) - substInverseIterate i u n)
  | 0 => by
    simp only [substInverseIterate]
    rw [updateVariable_X, subst_self, id, sub_sub_cancel_left]
    exact (coeffEqZeroBelowTotalDegree_one_iff.2 hu0).neg
  | n + 1 => by
    have h := coeffEqZeroBelowTotalDegree_subst_updateVariable_sub i u hu (constantCoeff_substInverseIterate hu0 (n + 1)) (constantCoeff_substInverseIterate hu0 n) (coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub n)
    have e : substInverseIterate i u (n + 1 + 1) - substInverseIterate i u (n + 1) =
        -(subst (updateVariable i (substInverseIterate i u (n + 1))) u - subst (updateVariable i (substInverseIterate i u n)) u) := by
      rw [substInverseIterate, substInverseIterate]; ring
    rw [e]; exact h.neg

lemma coeffEqZeroBelowTotalDegree_substInverseIterate_sub_of_le (L : ℕ) : ∀ n, L ≤ n → CoeffEqZeroBelowTotalDegree L (substInverseIterate i u n - substInverseIterate i u L)
  | 0 => fun h => by rw [Nat.le_zero.1 h, sub_self]; exact CoeffEqZeroBelowTotalDegree.zero _
  | n + 1 => fun h => by
    rcases Nat.lt_or_ge n L with h' | h'
    · rw [show n + 1 = L by omega, sub_self]; exact CoeffEqZeroBelowTotalDegree.zero _
    · have e : substInverseIterate i u (n + 1) - substInverseIterate i u L = (substInverseIterate i u (n + 1) - substInverseIterate i u n) + (substInverseIterate i u n - substInverseIterate i u L) := by
        ring
      rw [e]
      exact ((coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub hu0 hu n).mono (by omega)).add (coeffEqZeroBelowTotalDegree_substInverseIterate_sub_of_le L n h')

lemma coeffEqZeroBelowTotalDegree_substInverseLimit_sub (n : ℕ) : CoeffEqZeroBelowTotalDegree (n + 1) (substInverseLimit i u - substInverseIterate i u n) := by
  intro I hI
  rw [map_sub, coeff_substInverseLimit, sub_eq_zero]
  rcases Nat.lt_or_ge I.degree n with h | h
  · have h1 := coeffEqZeroBelowTotalDegree_substInverseIterate_sub_of_le hu0 hu (I.degree + 1) n (by omega) I (by omega)
    have h2 := coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub hu0 hu I.degree I (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · rw [show I.degree = n by omega]

lemma constantCoeff_substInverseLimit : constantCoeff (substInverseLimit i u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_substInverseLimit]
  simp [substInverseIterate]

lemma coeff_single_one_eq_zero : coeff (Finsupp.single i 1) u = 0 := by
  by_contra h
  have h2 := hu _ h (by simp)
  simp [Finsupp.degree_single] at h2

lemma coeff_single_one_substInverseLimit : coeff (Finsupp.single i 1) (substInverseLimit i u) = 1 := by
  rw [coeff_substInverseLimit, Finsupp.degree_single]
  simp only [substInverseIterate]
  rw [map_sub, updateVariable_X, subst_self, id, coeff_single_one_eq_zero hu0 hu]
  simp

lemma subst_updateVariable_substInverseLimit : subst (updateVariable i (substInverseLimit i u)) (X i + u) = X i := by
  have hs := hasSubst_updateVariable (i := i) (constantCoeff_substInverseLimit hu0 hu)
  have hx : subst (updateVariable i (substInverseLimit i u)) (X i : MvPowerSeries σ R) = substInverseLimit i u := by
    rw [subst_X hs]; simp [updateVariable]
  rw [subst_add hs, hx]
  apply eq_of_forall_coeffEqZeroBelowTotalDegree_sub
  intro n
  apply CoeffEqZeroBelowTotalDegree.mono _ (Nat.le_succ n)
  have e : substInverseLimit i u + subst (updateVariable i (substInverseLimit i u)) u - X i =
      (substInverseLimit i u - substInverseIterate i u n) + (subst (updateVariable i (substInverseLimit i u)) u - subst (updateVariable i (substInverseIterate i u n)) u) -
        (substInverseIterate i u (n + 1) - substInverseIterate i u n) := by
    rw [substInverseIterate]; ring
  rw [e]
  exact ((coeffEqZeroBelowTotalDegree_substInverseLimit_sub hu0 hu n).add ((coeffEqZeroBelowTotalDegree_subst_updateVariable_sub i u hu (constantCoeff_substInverseLimit hu0 hu) (constantCoeff_substInverseIterate hu0 n)
    (coeffEqZeroBelowTotalDegree_substInverseLimit_sub hu0 hu n)).mono (by omega))).sub (coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub hu0 hu n)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {i : σ} {u : MvPowerSeries σ P}

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_coeff_X_le_one (m : σ) : ∀ I, ‖coeff I (X m : MvPowerSeries σ P)‖ ≤ 1 := by
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma norm_coeff_substInverseIterate_le_one (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ n I, ‖coeff I (substInverseIterate i u n)‖ ≤ 1
  | 0 => norm_coeff_X_le_one i
  | n + 1 => fun I => by
    rw [substInverseIterate, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le (norm_coeff_X_le_one i I) ?_)
    refine norm_coeff_subst_le (constantCoeff_updateVariable (constantCoeff_substInverseIterate hu0 n)) (fun s => ?_) zero_le_one h1 I
    unfold updateVariable; split_ifs
    · exact norm_coeff_substInverseIterate_le_one hu0 h1 n
    · exact norm_coeff_X_le_one s

lemma norm_coeff_substInverseLimit_le_one (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ I, ‖coeff I (substInverseLimit i u)‖ ≤ 1 := fun I => norm_coeff_substInverseIterate_le_one hu0 h1 I.degree I

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

end SubstInverseLimit

section PthRootCoeffSeries

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

lemma coeff_nsmul_pow_eq_coeff_pow (h : MvPowerSeries σ P) (I : σ →₀ ℕ) : coeff (p • I) (h ^ p) = coeff I h ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_eq_zero_of_not_dvd (h : MvPowerSeries σ P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (h ^ p) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp, coeff_map, coeff_expand_of_not_dvd p hp h hm, map_zero]

lemma exists_eq_nsmul_of_dvd {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : ∃ I : σ →₀ ℕ, J = p • I :=
  ⟨J.mapRange (· / p) (Nat.zero_div p), by ext m; simp [Nat.mul_div_cancel' (h m)]⟩

variable (p) in
noncomputable def pthRootCoeffSeries (rt : P → P) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun I => rt (coeff (p • I) f)

variable {rt : P → P} (hrt : ∀ x, rt x ^ p = x) (f : MvPowerSeries σ P)
include hrt

lemma coeff_pthRootCoeffSeries_pow_of_dvd {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : coeff J (pthRootCoeffSeries p rt f ^ p) = coeff J f := by
  obtain ⟨I, rfl⟩ := exists_eq_nsmul_of_dvd h
  rw [coeff_nsmul_pow_eq_coeff_pow]
  exact hrt _

variable (p) in
noncomputable def remainderDivSeries (rt : P → P) (f : MvPowerSeries σ P) (κ : P) : MvPowerSeries σ P :=
  C κ⁻¹ * (f - pthRootCoeffSeries p rt f ^ p)

omit hrt in
lemma eq_C_mul_remainderDivSeries_add_pow {κ : P} (hκ : κ ≠ 0) : f = C κ * remainderDivSeries p rt f κ + pthRootCoeffSeries p rt f ^ p := by
  unfold remainderDivSeries
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel]

lemma coeff_remainderDivSeries_of_dvd (κ : P) {J : σ →₀ ℕ} (h : ∀ m, p ∣ J m) : coeff J (remainderDivSeries p rt f κ) = 0 := by
  rw [remainderDivSeries, coeff_C_mul, map_sub, coeff_pthRootCoeffSeries_pow_of_dvd hrt f h, sub_self, mul_zero]

omit hrt in
lemma coeff_remainderDivSeries_of_not_dvd (κ : P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (remainderDivSeries p rt f κ) = κ⁻¹ * coeff J f := by
  rw [remainderDivSeries, coeff_C_mul, map_sub, coeff_pow_eq_zero_of_not_dvd _ hm, sub_zero]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {p : ℕ} [Fact p.Prime] [CharP P p]

lemma eq_single_of_degree_lt_two {d : σ →₀ ℕ} {i : σ} (h1 : 1 ≤ d i) (h2 : d.degree < 2) :
    d = Finsupp.single i 1 := by
  have hdeg : d.degree = d i + ∑ s ∈ Finset.univ.erase i, d s := by
    rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hz : ∑ s ∈ Finset.univ.erase i, d s = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hz
  ext m
  by_cases hm : m = i
  · subst hm; simp; omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    exact hz m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ _⟩)

variable {rt : P → P} (hrt : ∀ x, rt x ^ p = x) (f : MvPowerSeries σ P) (i : σ)
include hrt

lemma constantCoeff_remainderDivSeries_sub_X : constantCoeff (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f) - X i) = 0 := by
  rw [map_sub, constantCoeff_X, sub_zero, ← coeff_zero_eq_constantCoeff_apply,
    coeff_remainderDivSeries_of_dvd hrt f _ (fun m => by simp)]

omit hrt in
lemma two_le_degree_of_coeff_remainderDivSeries_sub_X_ne_zero (hκ : coeff (Finsupp.single i 1) f ≠ 0) :
    ∀ d : σ →₀ ℕ, coeff d (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f) - X i) ≠ 0 → 1 ≤ d i →
      2 ≤ d.degree := by
  intro d hd h1
  by_contra h2
  push Not at h2
  obtain rfl := eq_single_of_degree_lt_two h1 h2
  apply hd
  have hnd : ¬ p ∣ (Finsupp.single i 1 : σ →₀ ℕ) i := by
    simpa using (Fact.out : p.Prime).not_dvd_one
  rw [map_sub, coeff_remainderDivSeries_of_not_dvd f _ hnd, coeff_X, if_pos rfl, inv_mul_cancel₀ hκ, sub_self]

lemma norm_coeff_remainderDivSeries_le_one (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1) :
    ∀ J, ‖coeff J (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f))‖ ≤ 1 := by
  intro J
  by_cases h : ∀ m, p ∣ J m
  · rw [coeff_remainderDivSeries_of_dvd hrt f _ h]; simp
  · push Not at h
    obtain ⟨m, hm⟩ := h
    rw [coeff_remainderDivSeries_of_not_dvd f _ hm, norm_mul, norm_inv]
    have hJm : 1 ≤ J m := Nat.pos_of_ne_zero (fun h0 => hm (h0 ▸ dvd_zero p))
    have hle : Finsupp.single m 1 ≤ J := Finsupp.single_le_iff.2 hJm
    obtain ⟨J', hJ⟩ : ∃ J' : σ →₀ ℕ, J' + Finsupp.single m 1 = J :=
      ⟨_, tsub_add_cancel_of_le hle⟩
    have hJ'm : J' m + 1 = J m := by
      have := congrArg (fun K : σ →₀ ℕ => K m) hJ
      simpa using this
    have := hpd m J'
    change ‖((J' m + 1 : ℕ) : P) * coeff (J' + Finsupp.single m 1) f‖ ≤ _ at this
    rw [hJ, hJ'm, norm_mul, hnat _ hm, one_mul] at this
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hκ), mul_one]
    exact this

lemma norm_coeff_remainderDivSeries_sub_X_le_one (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1) :
    ∀ J, ‖coeff J (remainderDivSeries p rt f (coeff (Finsupp.single i 1) f) - X i)‖ ≤ 1 := fun J => by
  rw [map_sub]
  exact (norm_sub_le_max _ _).trans (max_le (norm_coeff_remainderDivSeries_le_one hrt f i hκ hpd hnat J) (norm_coeff_X_le_one i J))

omit [Fintype σ] [DecidableEq σ] [IsUltrametricDist P] in
lemma norm_coeff_pthRootCoeffSeries_le {B : ℝ} (hB : ∀ I, ‖coeff I f‖ ≤ B) : ∀ I, ‖coeff I (pthRootCoeffSeries p rt f)‖ ≤ max 1 B := by
  intro I
  change ‖rt (coeff (p • I) f)‖ ≤ _
  by_cases h : ‖rt (coeff (p • I) f)‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    calc ‖rt (coeff (p • I) f)‖ ≤ ‖rt (coeff (p • I) f)‖ ^ p := le_self_pow₀ h.le hp
      _ = ‖coeff (p • I) f‖ := by rw [← norm_pow, hrt]
      _ ≤ B := hB _
      _ ≤ max 1 B := le_max_right _ _

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

end PthRootCoeffSeries

section PowVariableCoordinateChange

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [CommRing P]

noncomputable def substPowVariable (i : σ) (p : ℕ) : σ → MvPowerSeries σ P := fun m => if m = i then X m ^ p else X m

lemma constantCoeff_substPowVariable {i : σ} {p : ℕ} (hp : p ≠ 0) : ∀ m, constantCoeff (substPowVariable (P := P) i p m) = 0 := by
  intro m
  unfold substPowVariable
  split_ifs <;> simp [hp]

lemma prod_X_pow_eq_monomial (S : Finset σ) (E : σ → ℕ) :
    ∏ s ∈ S, (X s : MvPowerSeries σ P) ^ E s = monomial (∑ s ∈ S, Finsupp.single s (E s)) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X_pow_eq, monomial_mul_monomial, mul_one]

lemma coeff_single_one_subst_substPowVariable {i : σ} {p : ℕ} (hp : 2 ≤ p) (H : MvPowerSeries σ P) :
    coeff (Finsupp.single i 1) (subst (substPowVariable (P := P) i p) H) = 0 := by
  have hs : HasSubst (substPowVariable (P := P) i p) := hasSubst_of_constantCoeff_zero (constantCoeff_substPowVariable (by omega))
  rw [coeff_subst hs]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  have e : (d.prod fun s e => substPowVariable (P := P) i p s ^ e) =
      ∏ s, (X s : MvPowerSeries σ P) ^ (if s = i then p * d s else d s) := by
    rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _)]
    apply Finset.prod_congr rfl
    intro s _
    unfold substPowVariable
    split_ifs <;> simp [pow_mul]
  rw [e, prod_X_pow_eq_monomial, coeff_monomial, if_neg, smul_zero]
  intro h
  have := congrArg (fun K : σ →₀ ℕ => K i) h
  simp only [Finsupp.single_eq_same, Finsupp.finsetSum_apply, Finsupp.single_apply] at this
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (by simp), if_pos rfl, if_pos rfl] at this
  rcases Nat.eq_zero_or_pos (d i) with h0 | h0
  · rw [h0] at this
    simp at this
  · nlinarith

lemma det_linearCoeff_updateVariable (i : σ) (y : MvPowerSeries σ P) (hy : coeff (Finsupp.single i 1) y = 1) :
    Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (updateVariable i y l)) = 1 := by
  have hM : (Matrix.of fun l m => coeff (Finsupp.single m 1) (updateVariable i y l)) =
      (1 : Matrix σ σ P).updateRow i
        (∑ k, (fun m => coeff (Finsupp.single m 1) y) k • (1 : Matrix σ σ P) k) := by
    ext l m
    by_cases hl : l = i
    · subst hl
      rw [Matrix.updateRow_self]
      simp [updateVariable, Matrix.one_apply]
    · rw [Matrix.updateRow_ne hl]
      simp only [Matrix.of_apply, updateVariable, if_neg hl, coeff_X, Matrix.one_apply]
      by_cases hlm : l = m
      · subst hlm
        simp
      · rw [if_neg hlm, if_neg]
        intro h
        exact hlm ((Finsupp.single_left_inj one_ne_zero).1 h).symm
  rw [hM, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
  exact hy

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {p : ℕ} [Fact p.Prime] [CharP P p]

theorem exists_coordinate_change_pow_eq_subst (rt : P → P) (hrt : ∀ x, rt x ^ p = x)
    (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (f : MvPowerSeries σ P) (i : σ) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hκ : coeff (Finsupp.single i 1) f ≠ 0)
    (hpd : ∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖) :
    ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
      (∀ m, AlgClosedValuedFields.CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧
      g ^ p = subst (fun m => if m = i then (X m : MvPowerSeries σ P) ^ p else X m) (subst c f) ∧
      coeff (Finsupp.single i 1) g ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : p ≠ 0 := by omega
  obtain ⟨B, hB⟩ := hf
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = coeff (Finsupp.single i 1) f := ⟨_, rfl⟩
  have hu0 := constantCoeff_remainderDivSeries_sub_X hrt f i
  have hu := two_le_degree_of_coeff_remainderDivSeries_sub_X_ne_zero (rt := rt) f i hκ
  have hu1 := norm_coeff_remainderDivSeries_sub_X_le_one hrt f i hκ hpd hnat
  rw [← hκd] at hu0 hu hu1 hκ hpd
  obtain ⟨u, hud⟩ : ∃ u, u = remainderDivSeries p rt f κ - X i := ⟨_, rfl⟩
  rw [← hud] at hu0 hu hu1
  obtain ⟨c, hcd⟩ : ∃ c, c = updateVariable i (substInverseLimit i u) := ⟨_, rfl⟩
  have hc0 : ∀ m, constantCoeff (c m) = 0 := hcd ▸ constantCoeff_updateVariable (constantCoeff_substInverseLimit hu0 hu)
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc1 : ∀ m I, ‖coeff I (c m)‖ ≤ 1 := fun m => by
    rw [hcd]
    unfold updateVariable
    split_ifs
    · exact norm_coeff_substInverseLimit_le_one hu0 hu1
    · exact norm_coeff_X_le_one m
  have hφ0 := constantCoeff_substPowVariable (P := P) (i := i) hp0
  have hφs : HasSubst (substPowVariable (P := P) i p) := hasSubst_of_constantCoeff_zero hφ0
  have hφ1 : ∀ m I, ‖coeff I (substPowVariable (P := P) i p m)‖ ≤ 1 := fun m => by
    unfold substPowVariable
    split_ifs
    · exact norm_coeff_pow_le_one (norm_coeff_X_le_one m) p
    · exact norm_coeff_X_le_one m
  have hw : subst c (remainderDivSeries p rt f κ) = X i := by
    have := subst_updateVariable_substInverseLimit hu0 hu
    rwa [hud, add_sub_cancel, ← hud, ← hcd] at this
  have hcf : subst c f = C κ * X i + (subst c (pthRootCoeffSeries p rt f)) ^ p := by
    conv_lhs => rw [eq_C_mul_remainderDivSeries_add_pow (p := p) (rt := rt) f hκ]
    rw [subst_add hcs, subst_mul hcs, subst_pow hcs, subst_C, hw]
  have hch : CharP (MvPowerSeries σ P) p :=
    charP_of_injective_algebraMap (algebraMap P (MvPowerSeries σ P)).injective p
  refine ⟨c, C (rt κ) * X i + subst (substPowVariable i p) (subst c (pthRootCoeffSeries p rt f)),
    fun m => ⟨hc1 m, hc0 m⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcd, det_linearCoeff_updateVariable i (substInverseLimit i u) (coeff_single_one_substInverseLimit hu0 hu), norm_one]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := max 1 B) ?_)
    exact norm_coeff_subst_le hφ0 hφ1 (le_trans zero_le_one (le_max_left _ _))
      (norm_coeff_subst_le hc0 hc1 (le_trans zero_le_one (le_max_left _ _)) (norm_coeff_pthRootCoeffSeries_le hrt f hB))
  · change _ = subst (substPowVariable i p) (subst c f)
    rw [add_pow_char, mul_pow, ← map_pow, hrt, hcf, subst_add hφs, subst_mul hφs, subst_pow hφs,
      subst_C, subst_X hφs]
    simp [substPowVariable]
  · rw [map_add, coeff_single_one_subst_substPowVariable hp2, add_zero, coeff_C_mul, coeff_X, if_pos rfl, mul_one]
    intro h
    apply hκ
    rw [← hrt κ, h, zero_pow hp0]

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

end PowVariableCoordinateChange

end PowVariableCoordinateChange

open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem thickOfPowMem_of_existsOrthoPBasisOfThick {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hopb : ExistsOrthoPBasisOfThick k p) : ThickOfPowMem k p := by
  intro K _ _ v hfin hthick M a hM
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨n, τ, hτ, -⟩ := hopb K v hfin hthick 2 one_lt_two
  obtain ⟨ι, _, m, C, hrep⟩ := SubstitutionInverseLimit.exists_bounded_pow_representation_of_isOrthoPBasis v hτ (a + 1)
  intro D
  obtain ⟨C', hC'⟩ := SubstitutionInverseLimit.exists_valuation_derivation_le_of_pow_mem v M a hM m C hrep D
  exact ⟨C', fun g => by simpa using hC' g⟩

theorem existsPthRootChart {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsPthRootChart k p := by
  intro P _ _ _ hB σ _ _ f i hf hκ hpd
  have : IsAlgClosed P := hB.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrt : ∀ x : P, (fun y => Classical.choose (IsAlgClosed.exists_pow_nat_eq y hp)) x ^ p = x :=
    fun x => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)
  have hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)]
    exact hB.triv _ (fun h => hn ((CharP.cast_eq_zero_iff k p n).1 h))
  exact SubstitutionInverseLimit.exists_coordinate_change_pow_eq_subst _ hrt hnat f i hf hκ hpd

end Desingularization.LogResolution.ArtinSchreierFlows
