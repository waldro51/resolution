module

public import Desingularization.CompleteValuedFields.SubstApproxCoeffBound
public import Desingularization.CompleteValuedFields.UltrametricSeminorm
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

section BoxPresentation

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

section
variable {P : Type u} [CommRing P] {n : ℕ}

lemma monomial_one_eq_prod_X_pow (I : Fin n →₀ ℕ) :
    (monomial I (1 : P) : MvPowerSeries (Fin n) P) = ∏ i, X i ^ I i := by
  classical
  have key : ∀ s : Finset (Fin n), ∏ i ∈ s, (X i : MvPowerSeries (Fin n) P) ^ I i =
      monomial (∑ i ∈ s, Finsupp.single i (I i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_eq_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial,
        one_mul]
  rw [key, Finsupp.univ_sum_single]

noncomputable def boxExponents (p N : ℕ) (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (p ^ N)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_boxExponents {p N : ℕ} (I : Fin n →₀ ℕ) : I ∈ boxExponents p N n ↔ IsInBox p N I := by
  simp only [boxExponents, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa using hf i
  · intro h
    exact ⟨I, fun i => h i, by simp⟩

instance instDecidablePredIsInBox (p N : ℕ) : DecidablePred (IsInBox (n := n) p N) :=
  fun I => by unfold IsInBox; infer_instance

noncomputable def truncBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) : MvPowerSeries (Fin n) P :=
  ∑ I ∈ boxExponents p N n, monomial I (coeff I f)

lemma coeff_truncBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) (J : Fin n →₀ ℕ) :
    coeff J (truncBox p N f) = if IsInBox p N J then coeff J f else 0 := by
  classical
  simp only [truncBox, map_sum, coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp only [mem_boxExponents]

lemma coeffEqOnBox_truncBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) : CoeffEqOnBox p N (truncBox p N f) f := fun J hJ => by
  rw [coeff_truncBox, if_pos hJ]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] (v : Valuation K ℝ≥0) {n : ℕ} (Θ : K →ₐ[k] MvPowerSeries (Fin n) P) (p : ℕ)

def HasBoxPresentationLE (N : ℕ) (c : ℝ) (f : MvPowerSeries (Fin n) P) : Prop :=
  ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P), (∀ s, ‖a s‖ * v (h s) ≤ c) ∧
    CoeffEqOnBox p N f (∑ s, a s • Θ (h s))

variable {v Θ p}

lemma HasBoxPresentationLE.mono {N : ℕ} {c c' : ℝ} {f : MvPowerSeries (Fin n) P} (h : HasBoxPresentationLE v Θ p N c f)
    (hc : c ≤ c') : HasBoxPresentationLE v Θ p N c' f := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, fun s => (hc' s).trans hc, he⟩

lemma HasBoxPresentationLE.congr {N : ℕ} {c : ℝ} {f g : MvPowerSeries (Fin n) P} (h : HasBoxPresentationLE v Θ p N c f)
    (hfg : CoeffEqOnBox p N g f) : HasBoxPresentationLE v Θ p N c g := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, hc', hfg.trans he⟩

lemma HasBoxPresentationLE.of_level_le {N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') {c : ℝ} {f : MvPowerSeries (Fin n) P}
    (h : HasBoxPresentationLE v Θ p N' c f) : HasBoxPresentationLE v Θ p N c f := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, hc', he.mono hp hN⟩

lemma HasBoxPresentationLE.zero (N : ℕ) (c : ℝ) : HasBoxPresentationLE v Θ p N c 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simpa using CoeffEqOnBox.refl p N 0⟩

lemma HasBoxPresentationLE.add {N : ℕ} {c : ℝ} {f g : MvPowerSeries (Fin n) P} (hf : HasBoxPresentationLE v Θ p N c f)
    (hg : HasBoxPresentationLE v Θ p N c g) : HasBoxPresentationLE v Θ p N c (f + g) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  obtain ⟨r', h', a', hc', he'⟩ := hg
  refine ⟨r + r', Fin.append h h', Fin.append a a', fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa using hc s
    · simpa using hc' s
  · rw [Fin.sum_univ_add]
    simpa using he.add he'

lemma HasBoxPresentationLE.smul {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (hf : HasBoxPresentationLE v Θ p N c f) (b : P) :
    HasBoxPresentationLE v Θ p N (‖b‖ * c) (b • f) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  refine ⟨r, h, fun s => b * a s, fun s => ?_, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc s) (norm_nonneg _)
  · have hs := he.smul b
    rw [Finset.smul_sum] at hs
    simpa [smul_smul] using hs

lemma HasBoxPresentationLE.smul_generator (N : ℕ) (b : P) (g : K) : HasBoxPresentationLE v Θ p N (‖b‖ * v g) (b • Θ g) :=
  ⟨1, fun _ => g, fun _ => b, fun _ => le_rfl, by simpa using CoeffEqOnBox.refl p N (b • Θ g)⟩

lemma HasBoxPresentationLE.mul {N : ℕ} {c d : ℝ} {f g : MvPowerSeries (Fin n) P} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hf : HasBoxPresentationLE v Θ p N c f) (hg : HasBoxPresentationLE v Θ p N d g) : HasBoxPresentationLE v Θ p N (c * d) (f * g) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  obtain ⟨r', h', a', hc', he'⟩ := hg
  let e := (finProdFinEquiv : Fin r × Fin r' ≃ Fin (r * r'))
  refine ⟨r * r', fun t => h (e.symm t).1 * h' (e.symm t).2,
    fun t => a (e.symm t).1 * a' (e.symm t).2, fun t => ?_, ?_⟩
  · rw [norm_mul, map_mul, NNReal.coe_mul]
    calc ‖a (e.symm t).1‖ * ‖a' (e.symm t).2‖ * ((v (h (e.symm t).1) : ℝ) * v (h' (e.symm t).2))
        = (‖a (e.symm t).1‖ * v (h (e.symm t).1)) * (‖a' (e.symm t).2‖ * v (h' (e.symm t).2)) := by
          ring
      _ ≤ c * d := mul_le_mul (hc _) (hc' _) (by positivity) hc0
  · refine (he.mul he').trans ?_
    have key : (∑ t, (a (e.symm t).1 * a' (e.symm t).2) •
        Θ (h (e.symm t).1 * h' (e.symm t).2)) =
        (∑ s, a s • Θ (h s)) * ∑ s, a' s • Θ (h' s) := by
      rw [← Fintype.sum_equiv e (fun x : Fin r × Fin r' => (a x.1 * a' x.2) • Θ (h x.1 * h' x.2))
        _ (fun x => by simp), Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, smul_mul_smul_comm]
    rw [key]
    exact CoeffEqOnBox.refl _ _ _

end

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

end BoxPresentation

section TruncTensorSeminorm

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

lemma HasBoxPresentationLE.sum {N : ℕ} {c : ℝ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) P}
    (h : ∀ i ∈ s, HasBoxPresentationLE v Θ p N c (f i)) : HasBoxPresentationLE v Θ p N c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasBoxPresentationLE.zero (v := v) (Θ := Θ) (p := p) N c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def HasUnitCostCoordinatePresentation (v : Valuation K ℝ≥0) (Θ : K →ₐ[k] MvPowerSeries (Fin n) P) : Prop :=
  ∀ i, ∃ (g : K) (a b : P), X i = a • Θ g + b • (1 : MvPowerSeries (Fin n) P) ∧ ‖a‖ * v g ≤ 1 ∧ ‖b‖ ≤ 1

variable (hX : HasUnitCostCoordinatePresentation v Θ)
include hX

lemma hasBoxPresentationLE_X (N : ℕ) (i : Fin n) : HasBoxPresentationLE v Θ p N 1 (X i) := by
  obtain ⟨g, a, b, he, ha, hb⟩ := hX i
  rw [he]
  have h1 := (HasBoxPresentationLE.smul_generator (v := v) (Θ := Θ) (p := p) N a g).mono ha
  have h2 := (HasBoxPresentationLE.smul_generator (v := v) (Θ := Θ) (p := p) N b 1).mono (by simpa using hb)
  rw [map_one] at h2
  exact h1.add h2

lemma hasBoxPresentationLE_prod_X_pow (N : ℕ) (I : Fin n →₀ ℕ) : HasBoxPresentationLE v Θ p N 1 (∏ i, X i ^ I i) := by
  classical
  have hone : HasBoxPresentationLE v Θ p N 1 (1 : MvPowerSeries (Fin n) P) := by
    have := HasBoxPresentationLE.smul_generator (v := v) (Θ := Θ) (p := p) N 1 1
    simpa using this
  have hpow : ∀ i (e : ℕ), HasBoxPresentationLE v Θ p N 1 ((X i : MvPowerSeries (Fin n) P) ^ e) := by
    intro i e
    induction e with
    | zero => simpa using hone
    | succ e ih => rw [pow_succ]; simpa using ih.mul zero_le_one zero_le_one (hasBoxPresentationLE_X hX N i)
  have : ∀ s : Finset (Fin n), HasBoxPresentationLE v Θ p N 1 (∏ i ∈ s, X i ^ I i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]; simpa using (hpow a (I a)).mul zero_le_one zero_le_one ih
  exact this _

lemma hasBoxPresentationLE_monomial (N : ℕ) (I : Fin n →₀ ℕ) (c : P) : HasBoxPresentationLE v Θ p N ‖c‖ (monomial I c) := by
  have : (monomial I c : MvPowerSeries (Fin n) P) = c • ∏ i, X i ^ I i := by
    rw [← monomial_one_eq_prod_X_pow, ← map_smul, smul_eq_mul, mul_one]
  rw [this]; simpa using (hasBoxPresentationLE_prod_X_pow hX N I).smul c

noncomputable def truncCostBound (p N : ℕ) (f : MvPowerSeries (Fin n) P) : ℝ := ∑ I ∈ boxExponents p N n, ‖coeff I f‖

lemma hasBoxPresentationLE_truncCostBound (N : ℕ) (f : MvPowerSeries (Fin n) P) : HasBoxPresentationLE v Θ p N (truncCostBound p N f) f := by
  refine HasBoxPresentationLE.congr ?_ (coeffEqOnBox_truncBox p N f).symm
  refine HasBoxPresentationLE.sum _ fun I hI => (hasBoxPresentationLE_monomial hX N I _).mono ?_
  exact Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI

omit hX in
lemma truncCostBound_nonneg (N : ℕ) (f : MvPowerSeries (Fin n) P) : 0 ≤ truncCostBound p N f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit hX in
lemma isInBox_one_single (hp : 2 ≤ p) (l : Fin n) : IsInBox p 1 (Finsupp.single l 1) := by
  intro i
  by_cases h : i = l
  · subst h; simp; omega
  · simp [Finsupp.single_apply, Ne.symm h]; omega

omit hX in
lemma isInBox_zero (hp : 1 ≤ p) (N : ℕ) : IsInBox p N (0 : Fin n →₀ ℕ) := fun i => by
  simp; exact Nat.pow_pos (by omega)

variable (v Θ p) in
noncomputable def truncTensorSeminorm (N : ℕ) (f : MvPowerSeries (Fin n) P) : ℝ :=
  sInf {c | 0 ≤ c ∧ HasBoxPresentationLE v Θ p N c f}

lemma presentationCosts_nonempty (N : ℕ) (f : MvPowerSeries (Fin n) P) : {c | 0 ≤ c ∧ HasBoxPresentationLE v Θ p N c f}.Nonempty :=
  ⟨_, truncCostBound_nonneg N f, hasBoxPresentationLE_truncCostBound hX N f⟩

omit hX in
lemma bddBelow_presentationCosts (N : ℕ) (f : MvPowerSeries (Fin n) P) : BddBelow {c | 0 ≤ c ∧ HasBoxPresentationLE v Θ p N c f} :=
  ⟨0, fun _ hc => hc.1⟩

omit hX in
lemma truncTensorSeminorm_le {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (hc : 0 ≤ c) (h : HasBoxPresentationLE v Θ p N c f) :
    truncTensorSeminorm v Θ p N f ≤ c := csInf_le (bddBelow_presentationCosts N f) ⟨hc, h⟩

lemma truncTensorSeminorm_nonneg (N : ℕ) (f : MvPowerSeries (Fin n) P) : 0 ≤ truncTensorSeminorm v Θ p N f :=
  le_csInf (presentationCosts_nonempty hX N f) fun _ hc => hc.1

lemma hasBoxPresentationLE_of_truncTensorSeminorm_lt {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (h : truncTensorSeminorm v Θ p N f < c) :
    HasBoxPresentationLE v Θ p N c f := by
  obtain ⟨c', ⟨_, hc'⟩, hlt⟩ := exists_lt_of_csInf_lt (presentationCosts_nonempty hX N f) h
  exact hc'.mono hlt.le

lemma truncTensorSeminorm_le_of_forall_lt {N : ℕ} {a : ℝ} {f : MvPowerSeries (Fin n) P} (ha : 0 ≤ a)
    (h : ∀ c, a < c → HasBoxPresentationLE v Θ p N c f) : truncTensorSeminorm v Θ p N f ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c hc => truncTensorSeminorm_le (ha.trans hc.le) (h c hc)

lemma truncTensorSeminorm_congr {N : ℕ} {f g : MvPowerSeries (Fin n) P} (h : CoeffEqOnBox p N f g) :
    truncTensorSeminorm v Θ p N f = truncTensorSeminorm v Θ p N g := by
  unfold truncTensorSeminorm; congr 1; ext c
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, h1.congr h.symm⟩, fun ⟨h0, h1⟩ => ⟨h0, h1.congr h⟩⟩

lemma truncTensorSeminorm_smul_le (N : ℕ) (b : P) (f : MvPowerSeries (Fin n) P) :
    truncTensorSeminorm v Θ p N (b • f) ≤ ‖b‖ * truncTensorSeminorm v Θ p N f := by
  refine truncTensorSeminorm_le_of_forall_lt hX (by have := truncTensorSeminorm_nonneg (p := p) hX N f; positivity) fun c hc => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using HasBoxPresentationLE.zero (v := v) (Θ := Θ) (p := p) N c
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have := (hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (c := c / ‖b‖) (f := f) (by rwa [lt_div_iff₀ hb', mul_comm])).smul b
  rwa [mul_div_cancel₀ _ hb'.ne'] at this

lemma isUltrametricSeminorm_truncTensorSeminorm (N : ℕ) : IsUltrametricSeminorm (P := P) (truncTensorSeminorm v Θ p N) where
  add f g := truncTensorSeminorm_le_of_forall_lt hX (le_max_of_le_left (truncTensorSeminorm_nonneg hX N f)) fun c hc =>
    (hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt (le_max_left _ _) hc)).add
      (hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt (le_max_right _ _) hc))
  smul b f := by
    refine le_antisymm (truncTensorSeminorm_smul_le hX N b f) ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [norm_zero, zero_mul]; exact truncTensorSeminorm_nonneg hX N _
    have := truncTensorSeminorm_smul_le (p := p) hX N b⁻¹ (b • f)
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul, norm_inv] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hb)] at this

lemma truncTensorSeminorm_mono {N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') (f : MvPowerSeries (Fin n) P) :
    truncTensorSeminorm v Θ p N f ≤ truncTensorSeminorm v Θ p N' f :=
  csInf_le_csInf (bddBelow_presentationCosts N f) (presentationCosts_nonempty hX N' f) fun _ ⟨h0, h1⟩ => ⟨h0, h1.of_level_le hp hN⟩

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

end TruncTensorSeminorm

section LinearPartSeminorm

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

variable (v Θ p) in
def linearPartCosts (y : Fin n → P) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ f, HasBoxPresentationLE v Θ p 1 c f ∧ constantCoeff f = 0 ∧ ∀ l, coeff (Finsupp.single l 1) f = y l}

variable (v Θ p) in
noncomputable def linearPartSeminorm (y : Fin n → P) : ℝ := sInf (linearPartCosts v Θ p y)

variable (hX : HasUnitCostCoordinatePresentation v Θ) (hp : 2 ≤ p)
include hX hp

lemma linearPartCosts_nonempty (y : Fin n → P) : (linearPartCosts v Θ p y).Nonempty := by
  classical
  refine ⟨_, truncCostBound_nonneg 1 (∑ l, y l • X l), ∑ l, y l • X l, hasBoxPresentationLE_truncCostBound hX 1 _, ?_, fun l => ?_⟩
  · simp [map_sum]
  · simp only [map_sum, coeff_smul, coeff_X, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb
      rw [if_neg]
      · simp
      intro h
      exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp

omit hX hp in
lemma bddBelow_linearPartCosts (y : Fin n → P) : BddBelow (linearPartCosts v Θ p y) := ⟨0, fun _ hc => hc.1⟩

omit hX hp in
lemma linearPartSeminorm_le {y : Fin n → P} {c : ℝ} (h : c ∈ linearPartCosts v Θ p y) : linearPartSeminorm v Θ p y ≤ c :=
  csInf_le (bddBelow_linearPartCosts y) h

lemma linearPartSeminorm_nonneg (y : Fin n → P) : 0 ≤ linearPartSeminorm v Θ p y := le_csInf (linearPartCosts_nonempty hX hp y) fun _ hc => hc.1

lemma mem_linearPartCosts_of_linearPartSeminorm_lt {y : Fin n → P} {c : ℝ} (h : linearPartSeminorm v Θ p y < c) : c ∈ linearPartCosts v Θ p y := by
  obtain ⟨c', ⟨h0, f, hf, hf0, hf1⟩, hlt⟩ := exists_lt_of_csInf_lt (linearPartCosts_nonempty hX hp y) h
  exact ⟨h0.trans hlt.le, f, hf.mono hlt.le, hf0, hf1⟩

lemma linearPartSeminorm_le_of_forall_lt {y : Fin n → P} {a : ℝ} (ha : 0 ≤ a) (h : ∀ c, a < c → c ∈ linearPartCosts v Θ p y) :
    linearPartSeminorm v Θ p y ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c hc => linearPartSeminorm_le (h c hc)

lemma linearPartSeminorm_smul_le (b : P) (y : Fin n → P) : linearPartSeminorm v Θ p (b • y) ≤ ‖b‖ * linearPartSeminorm v Θ p y := by
  refine linearPartSeminorm_le_of_forall_lt hX hp (by have := linearPartSeminorm_nonneg hX hp y; positivity) fun c hc => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨(by rw [norm_zero, zero_mul] at hc; exact hc.le), 0, HasBoxPresentationLE.zero 1 c, by simp,
      fun l => by simp⟩
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨h0, f, hf, hf0, hf1⟩ :=
    mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (y := y) (c := c / ‖b‖) (by rwa [lt_div_iff₀ hb', mul_comm])
  refine ⟨(lt_of_le_of_lt (by have := linearPartSeminorm_nonneg hX hp y; positivity) hc).le, b • f, ?_,
    by simp [hf0], fun l => by simp [hf1]⟩
  have := hf.smul b
  rwa [mul_div_cancel₀ _ hb'.ne'] at this

lemma isUltrametricSeminorm_linearPartSeminorm : IsUltrametricSeminorm (P := P) (linearPartSeminorm v Θ p) where
  add y z := linearPartSeminorm_le_of_forall_lt hX hp (le_max_of_le_left (linearPartSeminorm_nonneg hX hp y)) fun c hc => by
    obtain ⟨h0, f, hf, hf0, hf1⟩ := mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (lt_of_le_of_lt (le_max_left _ _) hc)
    obtain ⟨-, g, hg, hg0, hg1⟩ := mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (lt_of_le_of_lt (le_max_right _ _) hc)
    exact ⟨h0, f + g, hf.add hg, by simp [hf0, hg0], fun l => by simp [hf1, hg1]⟩
  smul b y := by
    refine le_antisymm (linearPartSeminorm_smul_le hX hp b y) ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [norm_zero, zero_mul]
      exact linearPartSeminorm_nonneg hX hp _
    have := linearPartSeminorm_smul_le hX hp b⁻¹ (b • y)
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul, norm_inv] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hb)] at this

lemma norm_le_mul_linearPartSeminorm {C : ℝ} (hC : 0 < C) (hΘb : ∀ g I, ‖coeff I (Θ g)‖ ≤ C ^ I.degree * v g)
    (y : Fin n → P) (l : Fin n) : ‖y l‖ ≤ C * linearPartSeminorm v Θ p y := by
  rw [← div_le_iff₀' hC]
  refine le_csInf (linearPartCosts_nonempty hX hp y) fun c ⟨hc0, f, ⟨r, h, a, hcost, he⟩, _, hf1⟩ => ?_
  rw [div_le_iff₀' hC, ← hf1 l, he _ (isInBox_one_single hp l), map_sum]
  refine norm_sum_le_of_forall_norm_le _ _ (by positivity) fun s _ => ?_
  rw [coeff_smul, norm_mul]
  calc ‖a s‖ * ‖coeff (Finsupp.single l 1) (Θ (h s))‖ ≤ ‖a s‖ * (C * v (h s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [Finsupp.degree_single] using hΘb (h s) (Finsupp.single l 1)
    _ = C * (‖a s‖ * v (h s)) := by ring
    _ ≤ C * c := mul_le_mul_of_nonneg_left (hcost s) hC.le

theorem exists_orthonormal_basis_linearPartSeminorm (hP : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {C : ℝ}
    (hC : 0 < C) (hΘb : ∀ g I, ‖coeff I (Θ g)‖ ≤ C ^ I.degree * v g) :
    ∃ x : Fin n → (Fin n → P), (∀ m, linearPartSeminorm v Θ p (x m) ≤ 1) ∧
      ∀ (c : Fin n → P) (m : Fin n), ‖c m‖ ≤ linearPartSeminorm v Θ p (∑ j, c j • x j) := by
  classical
  obtain ⟨f, hspan, hlow⟩ := exists_orthogonal_spanning_family hP (isUltrametricSeminorm_linearPartSeminorm hX hp) n (fun i => Pi.single i (1 : P))
  have htop : Submodule.span P
      (Set.range fun i : Fin n => (Pi.single i (1 : P) : Fin n → P)) = ⊤ := by
    have := (Pi.basisFun P (Fin n)).span_eq
    have he : (⇑(Pi.basisFun P (Fin n))) = fun i => (Pi.single i (1 : P) : Fin n → P) :=
      funext fun i => Pi.basisFun_apply P (Fin n) i
    rwa [he] at this
  have hli : LinearIndependent P f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan, htop]) (by simp)
  have hpos : ∀ i, 0 < linearPartSeminorm v Θ p (f i) := by
    intro i
    obtain ⟨l, hl⟩ : ∃ l, f i l ≠ 0 := by
      by_contra h
      push Not at h
      exact hli.ne_zero i (funext h)
    have := norm_le_mul_linearPartSeminorm hX hp hC hΘb (f i) l
    have h1 : 0 < ‖f i l‖ := norm_pos_iff.2 hl
    by_contra h2
    push Not at h2
    nlinarith [linearPartSeminorm_nonneg hX hp (f i)]
  choose b hb using fun i => honto (linearPartSeminorm v Θ p (f i))⁻¹ (inv_nonneg.2 (hpos i).le)
  refine ⟨fun i => b i • f i, fun m => ?_, fun c m => ?_⟩
  · rw [(isUltrametricSeminorm_linearPartSeminorm hX hp).smul, hb, inv_mul_cancel₀ (hpos m).ne']
  · have h := hlow (fun j => c j * b j) m
    have heq : ∑ j, (c j * b j) • f j = ∑ j, c j • b j • f j := by simp [smul_smul]
    rw [heq, norm_mul, hb, mul_assoc, inv_mul_cancel₀ (hpos m).ne', mul_one] at h
    exact h

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

end LinearPartSeminorm

section MonomialSpanApprox

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

section
variable {P : Type u} [Field P] {n : ℕ}

noncomputable def monomialSpan (S : Finset (Fin n →₀ ℕ)) : Submodule P (MvPowerSeries (Fin n) P) :=
  Submodule.span P (Set.range fun j : Fin S.card => (monomial (S.equivFin.symm j) 1 : MvPowerSeries (Fin n) P))

lemma coeff_eq_zero_of_mem_monomialSpan {S : Finset (Fin n →₀ ℕ)} {f : MvPowerSeries (Fin n) P} (hf : f ∈ monomialSpan S)
    (J : Fin n →₀ ℕ) (hJ : J ∉ S) : coeff J f = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [coeff_monomial, if_neg]
    intro h; apply hJ; rw [h]; exact (S.equivFin.symm j).2
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [coeff_smul, hx, mul_zero]

lemma mem_monomialSpan_of_coeff_eq_zero {S : Finset (Fin n →₀ ℕ)} {f : MvPowerSeries (Fin n) P}
    (hf : ∀ J, J ∉ S → coeff J f = 0) : f ∈ monomialSpan S := by
  classical
  have : f = ∑ I ∈ S, coeff I f • (monomial I 1 : MvPowerSeries (Fin n) P) := by
    ext J
    simp only [map_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hf J h
  rw [this]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S.equivFin ⟨I, hI⟩, ?_⟩)
  simp

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

variable (hX : HasUnitCostCoordinatePresentation v Θ) (hp : 2 ≤ p) (hP : Desingularization.AbsorbingWords.SphericallyComplete P)
include hX hp hP

lemma exists_best_approx_monomialSpan (N : ℕ) (S : Finset (Fin n →₀ ℕ)) (x0 : MvPowerSeries (Fin n) P) :
    ∃ s₀ ∈ monomialSpan S, ∀ s ∈ monomialSpan S, truncTensorSeminorm v Θ p N (x0 - s₀) ≤ truncTensorSeminorm v Θ p N (x0 - s) :=
  exists_mem_forall_le_of_isSphericallyCompleteOn (isUltrametricSeminorm_truncTensorSeminorm hX N) _ (isSphericallyCompleteOn_span hP (isUltrametricSeminorm_truncTensorSeminorm hX N) _ _) x0

omit hX hp hP in
lemma apply_le_degree (J : Fin n →₀ ℕ) (i : Fin n) : J i ≤ J.degree := by
  classical
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit hX hp hP in
lemma coeff_sum_smul_X (x : Fin n → P) (J : Fin n →₀ ℕ) :
    coeff J (∑ l, x l • X l : MvPowerSeries (Fin n) P) =
      ∑ l, if J = Finsupp.single l 1 then x l else 0 := by
  classical
  simp only [map_sum, coeff_smul, coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]

omit hX hp hP in
lemma coeff_single_sum_smul_X (x : Fin n → P) (l : Fin n) :
    coeff (Finsupp.single l 1) (∑ l, x l • X l : MvPowerSeries (Fin n) P) = x l := by
  classical
  rw [coeff_sum_smul_X, Finset.sum_eq_single l]
  · simp
  · intro b _ hb; rw [if_neg]
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

omit hX hp hP in
lemma coeff_sum_smul_X_of_ne_single (x : Fin n → P) (J : Fin n →₀ ℕ) (hJ : ∀ l, J ≠ Finsupp.single l 1) :
    coeff J (∑ l, x l • X l : MvPowerSeries (Fin n) P) = 0 := by
  rw [coeff_sum_smul_X]; exact Finset.sum_eq_zero fun l _ => if_neg (hJ l)

lemma exists_lift_level_one_of_linearPartSeminorm_le_one (x : Fin n → P) (hx : linearPartSeminorm v Θ p x ≤ 1) :
    ∃ g : MvPowerSeries (Fin n) P, constantCoeff g = 0 ∧ (∀ l, coeff (Finsupp.single l 1) g = x l) ∧
      (∀ J, ¬ IsInBox p 1 J → coeff J g = 0) ∧ truncTensorSeminorm v Θ p 1 g ≤ 1 := by
  classical
  set S := (boxExponents p 1 n).filter (fun I => 2 ≤ I.degree)
  set x0 : MvPowerSeries (Fin n) P := ∑ l, x l • X l
  have hnotS : ∀ J, J ∉ S → ¬ IsInBox p 1 J ∨ J.degree < 2 := by
    intro J hJ
    simp only [S, Finset.mem_filter, mem_boxExponents, not_and_or, not_le] at hJ
    exact hJ
  obtain ⟨s₀, hs₀, hmin⟩ := exists_best_approx_monomialSpan hX hp hP 1 S x0
  have h0S : (0 : Fin n →₀ ℕ) ∉ S := by simp [S]
  have hlS : ∀ l, Finsupp.single l 1 ∉ S := fun l => by simp [S, Finsupp.degree_single]
  refine ⟨truncBox p 1 (x0 - s₀), ?_, fun l => ?_, fun J hJ => ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_truncBox, if_pos (isInBox_zero (by omega) 1), map_sub,
      coeff_eq_zero_of_mem_monomialSpan hs₀ 0 h0S, sub_zero,
      coeff_sum_smul_X_of_ne_single x 0 (fun l h => by have := congrArg Finsupp.degree h; simp at this)]
  · rw [coeff_truncBox, if_pos (isInBox_one_single hp l), map_sub, coeff_eq_zero_of_mem_monomialSpan hs₀ _ (hlS l), sub_zero,
      coeff_single_sum_smul_X]
  · rw [coeff_truncBox, if_neg hJ]
  · rw [truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox p 1 _)]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨hc0, f, hf, hf0, hf1⟩ := mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (lt_of_le_of_lt hx hc)
    have hs : x0 - truncBox p 1 f ∈ monomialSpan S := by
      refine mem_monomialSpan_of_coeff_eq_zero fun J hJ => ?_
      rw [map_sub, coeff_truncBox]
      rcases hnotS J hJ with hb | hd
      · rw [if_neg hb, sub_zero]
        exact coeff_sum_smul_X_of_ne_single x J (fun l h => hb (h ▸ isInBox_one_single hp l))
      · have hbx : IsInBox p 1 J := fun i => by
          have := apply_le_degree J i
          rw [pow_one]; omega
        rw [if_pos hbx]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h0 | h1
        · have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
          subst this
          rw [coeff_sum_smul_X_of_ne_single x 0 (fun l h => by have := congrArg Finsupp.degree h; simp at this),
            coeff_zero_eq_constantCoeff_apply, hf0, sub_zero]
        · obtain ⟨l, rfl⟩ := eq_single_of_degree_eq_one J h1
          rw [coeff_single_sum_smul_X, hf1, sub_self]
    calc truncTensorSeminorm v Θ p 1 (x0 - s₀) ≤ truncTensorSeminorm v Θ p 1 (x0 - (x0 - truncBox p 1 f)) := hmin _ hs
      _ = truncTensorSeminorm v Θ p 1 f := by rw [sub_sub_cancel]; exact truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox p 1 f)
      _ ≤ c := truncTensorSeminorm_le hc0 hf

lemma exists_succ_level_extension_of_truncTensorSeminorm_le (N : ℕ) (g : MvPowerSeries (Fin n) P) (hsupp : ∀ J, ¬ IsInBox p N J → coeff J g = 0)
    (hnu : truncTensorSeminorm v Θ p N g ≤ 1) :
    ∃ g' : MvPowerSeries (Fin n) P, CoeffEqOnBox p N g' g ∧ (∀ J, ¬ IsInBox p (N + 1) J → coeff J g' = 0) ∧
      truncTensorSeminorm v Θ p (N + 1) g' ≤ 1 := by
  classical
  set S := (boxExponents p (N + 1) n).filter (fun I => ¬ IsInBox p N I)
  obtain ⟨s₀, hs₀, hmin⟩ := exists_best_approx_monomialSpan hX hp hP (N + 1) S g
  have hmono : ∀ J : Fin n →₀ ℕ, IsInBox p N J → IsInBox p (N + 1) J := fun J hJ i =>
    lt_of_lt_of_le (hJ i) (Nat.pow_le_pow_right (by omega : p > 0) (Nat.le_succ N))
  refine ⟨truncBox p (N + 1) (g - s₀), fun J hJ => ?_, fun J hJ => ?_, ?_⟩
  · rw [coeff_truncBox, if_pos (hmono J hJ), map_sub, coeff_eq_zero_of_mem_monomialSpan hs₀ J (by simp [S, hJ]), sub_zero]
  · rw [coeff_truncBox, if_neg hJ]
  · rw [truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox p (N + 1) _)]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hc0 : 0 ≤ c := by linarith
    obtain ⟨r, h, a, hcost, he⟩ := hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt hnu hc)
    set F := ∑ s, a s • Θ (h s)
    have hs : g - truncBox p (N + 1) F ∈ monomialSpan S := by
      refine mem_monomialSpan_of_coeff_eq_zero fun J hJ => ?_
      rw [map_sub, coeff_truncBox]
      by_cases hb : IsInBox p N J
      · rw [if_pos (hmono J hb), he J hb, sub_self]
      · have hb' : ¬ IsInBox p (N + 1) J := fun h' => hJ (by simp [S, mem_boxExponents, h', hb])
        rw [if_neg hb', hsupp J hb, sub_zero]
    calc truncTensorSeminorm v Θ p (N + 1) (g - s₀) ≤ truncTensorSeminorm v Θ p (N + 1) (g - (g - truncBox p (N + 1) F)) := hmin _ hs
      _ = truncTensorSeminorm v Θ p (N + 1) F := by rw [sub_sub_cancel]; exact truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox _ _ F)
      _ ≤ c := truncTensorSeminorm_le hc0 ⟨r, h, a, hcost, CoeffEqOnBox.refl _ _ _⟩

theorem exists_lift_of_linearPartSeminorm_le_one (x : Fin n → P) (hx : linearPartSeminorm v Θ p x ≤ 1) :
    ∃ E : MvPowerSeries (Fin n) P, constantCoeff E = 0 ∧
      (∀ l, coeff (Finsupp.single l 1) E = x l) ∧ ∀ N, truncTensorSeminorm v Θ p N E ≤ 1 := by
  classical
  obtain ⟨g₀, hg0c, hg0l, hg0s, hg0n⟩ := exists_lift_level_one_of_linearPartSeminorm_le_one hX hp hP x hx
  let good : ℕ → MvPowerSeries (Fin n) P → Prop := fun j g =>
    (∀ J, ¬ IsInBox p (j + 1) J → coeff J g = 0) ∧ truncTensorSeminorm v Θ p (j + 1) g ≤ 1
  have hstep : ∀ j g, good j g → ∃ g', CoeffEqOnBox p (j + 1) g' g ∧ good (j + 1) g' := fun j g hg => by
    obtain ⟨g', h1, h2, h3⟩ := exists_succ_level_extension_of_truncTensorSeminorm_le hX hp hP (j + 1) g hg.1 hg.2
    exact ⟨g', h1, h2, h3⟩
  let nxt : ℕ → MvPowerSeries (Fin n) P → MvPowerSeries (Fin n) P := fun j g =>
    if h : good j g then Classical.choose (hstep j g h) else g
  let sq' : ℕ → MvPowerSeries (Fin n) P := fun j => Nat.rec g₀ (fun j g => nxt j g) j
  have hsq0 : sq' 0 = g₀ := rfl
  have hsqS : ∀ j, sq' (j + 1) = nxt j (sq' j) := fun j => rfl
  have hinv : ∀ j, good j (sq' j) ∧ CoeffEqOnBox p (j + 1) (sq' (j + 1)) (sq' j) := by
    intro j
    induction j with
    | zero =>
      have hg : good 0 (sq' 0) := ⟨fun J hJ => hg0s J hJ, hg0n⟩
      refine ⟨hg, ?_⟩
      rw [hsqS]; simp only [nxt, dif_pos hg]; exact (Classical.choose_spec (hstep 0 _ hg)).1
    | succ j ih =>
      have hg : good (j + 1) (sq' (j + 1)) := by
        rw [hsqS]; simp only [nxt, dif_pos ih.1]; exact (Classical.choose_spec (hstep j _ ih.1)).2
      refine ⟨hg, ?_⟩
      rw [hsqS (j + 1)]; simp only [nxt, dif_pos hg]; exact (Classical.choose_spec (hstep _ _ hg)).1
  have hchain : ∀ j j', j ≤ j' → CoeffEqOnBox p (j + 1) (sq' j') (sq' j) := by
    intro j j' hjj
    induction j', hjj using Nat.le_induction with
    | base => exact CoeffEqOnBox.refl _ _ _
    | succ j' hj ih =>
      exact ((hinv j').2.mono (by omega) (by omega)).trans ih
  let E : MvPowerSeries (Fin n) P := fun I => coeff I (sq' I.degree)
  have hE : ∀ j, CoeffEqOnBox p (j + 1) E (sq' j) := by
    intro j I hI
    show coeff I (sq' I.degree) = coeff I (sq' j)
    rcases le_total I.degree j with h | h
    · exact (hchain I.degree j h I (isInBox_degree_add_one p hp I)).symm
    · exact (hchain j I.degree h I hI)
  refine ⟨E, ?_, fun l => ?_, fun N => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hE 0 0 (isInBox_zero (by omega) 1), hsq0,
      coeff_zero_eq_constantCoeff_apply, hg0c]
  · rw [hE 0 _ (isInBox_one_single hp l), hsq0, hg0l]
  · calc truncTensorSeminorm v Θ p N E ≤ truncTensorSeminorm v Θ p (N + 1) E := truncTensorSeminorm_mono hX (by omega) (Nat.le_succ N) E
      _ = truncTensorSeminorm v Θ p (N + 1) (sq' N) := truncTensorSeminorm_congr hX (hE N)
      _ ≤ 1 := (hinv N).1.2

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

end MonomialSpanApprox
