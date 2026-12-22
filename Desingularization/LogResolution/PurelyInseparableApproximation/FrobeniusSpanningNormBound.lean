module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.LogResolution.PurelyInseparableApproximation.FrobeniusPowerCoeff
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.SeparablyGenerated

@[expose] public section

section RowDeterminant

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {β τ : Type*} [Fintype β] [DecidableEq β]
  [Fintype τ] [DecidableEq τ]

noncomputable def rowDet (u : τ → β → P) (σ : β → τ) : P := (Matrix.of fun J => u (σ J)).det

lemma rowDet_update (u : τ → β → P) (σ : β → τ) (J : β) (t : τ) :
    rowDet u (Function.update σ J t) = ((Matrix.of fun J => u (σ J)).updateRow J (u t)).det := by
  unfold rowDet
  congr 1
  ext a b
  by_cases h : a = J
  · subst h
    simp [Matrix.updateRow_self]
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

lemma det_updateRow_sum (M : Matrix β β P) (J : β) {ι : Type*} (s : Finset ι) (g : ι → β → P) :
    (M.updateRow J (∑ i ∈ s, g i)).det = ∑ i ∈ s, (M.updateRow J (g i)).det := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have : M.updateRow J 0 = M.updateRow J ((0 : P) • (0 : β → P)) := by simp
    rw [this, Matrix.det_updateRow_smul, zero_mul]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Matrix.det_updateRow_add, ih, Finset.sum_insert has]

lemma exists_rowDet_ne_zero (u : τ → β → P) (γ : β → τ → P) (hsum : ∀ I, ∑ t, γ I t • u t = Pi.single I 1) :
    ∃ σ, rowDet u σ ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have h1 : (Matrix.of fun I => ∑ t, γ I t • u t).det = 1 := by
    have : (Matrix.of fun I => ∑ t, γ I t • u t) = 1 := by
      ext I K
      simp only [Matrix.of_apply, hsum, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one]
  have h2 : (Matrix.of fun I => ∑ t, γ I t • u t).det = 0 := by
    have e := MultilinearMap.map_sum
      ((Matrix.detRowAlternating (n := β) (R := P)) : MultilinearMap (RingHom.id P) (fun _ : β => β → P) P)
      (fun I t => γ I t • u t)
    change Matrix.det (fun I => ∑ t, γ I t • u t)
      = ∑ r : β → τ, Matrix.det (fun I => γ I (r I) • u (r I)) at e
    rw [show (Matrix.of fun I => ∑ t, γ I t • u t) = (fun I => ∑ t, γ I t • u t) from rfl, e]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have := (Matrix.detRowAlternating (n := β) (R := P)).map_smul_univ (fun I => γ I (σ I))
      (fun I => u (σ I))
    change Matrix.det (fun I => γ I (σ I) • u (σ I)) = (∏ I, γ I (σ I)) • rowDet u σ at this
    rw [this, h σ, smul_zero]
  rw [h1] at h2
  exact one_ne_zero h2

theorem exists_norm_le_norm_sum_smul_rows (u : τ → β → P) (γ : β → τ → P) (hγ : ∀ I t, ‖γ I t‖ ≤ 1)
    (hsum : ∀ I, ∑ t, γ I t • u t = Pi.single I 1) :
    ∃ σ : β → τ, ∀ Z : β → P, ∀ J, ‖Z J‖ ≤ ‖∑ J', Z J' • u (σ J')‖ := by
  classical
  obtain ⟨σ₀, h0⟩ := exists_rowDet_ne_zero u γ hsum
  obtain ⟨σ, -, hσ⟩ := Set.Finite.exists_maximalFor (fun σ => ‖rowDet u σ‖) Set.univ Set.finite_univ
    ⟨σ₀, trivial⟩
  have hmax : ∀ σ', ‖rowDet u σ'‖ ≤ ‖rowDet u σ‖ := fun σ' => by
    rcases le_total ‖rowDet u σ'‖ ‖rowDet u σ‖ with h | h
    · exact h
    · exact hσ trivial h
  have hpos : 0 < ‖rowDet u σ‖ := lt_of_lt_of_le (norm_pos_iff.2 h0) (hmax σ₀)
  refine ⟨σ, fun Z J => ?_⟩
  set M : Matrix β β P := Matrix.of fun J => u (σ J) with hM
  set w := ∑ J', Z J' • u (σ J') with hw
  have e1 : (M.updateRow J w).det = Z J * rowDet u σ := by
    have := Matrix.det_updateRow_sum M J Z
    rw [smul_eq_mul] at this
    exact this
  have hw2 : w = ∑ I, ∑ t, (w I * γ I t) • u t := by
    conv_lhs => rw [show w = ∑ I, w I • Pi.single I (1 : P) by
      ext K; simp [Finset.sum_apply, Pi.single_apply]]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← hsum I, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_smul]
  have e2 : (M.updateRow J w).det = ∑ I, ∑ t, (w I * γ I t) * rowDet u (Function.update σ J t) := by
    rw [congrArg (fun v => (M.updateRow J v).det) hw2]
    rw [det_updateRow_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [det_updateRow_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.det_updateRow_smul, rowDet_update]
  have hb : ‖(M.updateRow J w).det‖ ≤ ‖w‖ * ‖rowDet u σ‖ := by
    rw [e2]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
    rw [norm_mul, norm_mul]
    have h1 := norm_le_pi_norm w I
    have h2 := hγ I t
    have h3 := hmax (Function.update σ J t)
    calc ‖w I‖ * ‖γ I t‖ * ‖rowDet u (Function.update σ J t)‖ ≤ ‖w‖ * 1 * ‖rowDet u σ‖ := by gcongr
      _ = _ := by ring
  rw [e1, norm_mul] at hb
  exact le_of_mul_le_mul_right hb hpos
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end RowDeterminant

section FrobeniusSpan

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open scoped IntermediateField

section
variable {K : Type u} [Field K] {n : ℕ}

def InFrobeniusSpan (q : ℕ) (y : Fin n → K) (a : K) : Prop :=
  ∃ c : (Fin n → Fin q) → K, a = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ q

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {D : ℕ} {y : Fin n → K}

lemma inFrobeniusSpan_sub {a b : K} (ha : InFrobeniusSpan (p ^ D) y a) (hb : InFrobeniusSpan (p ^ D) y b) : InFrobeniusSpan (p ^ D) y (a - b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c - d, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.sub_apply, sub_pow_char_pow, mul_sub]

lemma inFrobeniusSpan_add {a b : K} (ha : InFrobeniusSpan (p ^ D) y a) (hb : InFrobeniusSpan (p ^ D) y b) : InFrobeniusSpan (p ^ D) y (a + b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c + d, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char_pow, mul_add]

lemma inFrobeniusSpan_zero : InFrobeniusSpan (p ^ D) y (0 : K) :=
  ⟨0, by simp [zero_pow (pow_ne_zero D hp.out.ne_zero)]⟩

lemma inFrobeniusSpan_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, InFrobeniusSpan (p ^ D) y (f i)) :
    InFrobeniusSpan (p ^ D) y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using inFrobeniusSpan_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact inFrobeniusSpan_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma inFrobeniusSpan_monomial_mul_pow (e : Fin n → ℕ) (f : K) : InFrobeniusSpan (p ^ D) y ((∏ m, y m ^ e m) * f ^ p ^ D) := by
  classical
  have hq : 0 < p ^ D := pow_pos hp.out.pos D
  set I : Fin n → Fin (p ^ D) := fun m => ⟨e m % p ^ D, Nat.mod_lt _ hq⟩
  have hy : ∏ m, y m ^ e m = (∏ m, y m ^ (I m : ℕ)) * (∏ m, y m ^ (e m / p ^ D)) ^ p ^ D := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    simp only [I]
    rw [mul_comm]
    exact (Nat.mod_add_div _ _).symm
  refine ⟨fun J => if J = I then (∏ m, y m ^ (e m / p ^ D)) * f else 0, ?_⟩
  rw [Finset.sum_eq_single I]
  · dsimp only
    rw [if_pos rfl, hy, mul_pow, mul_assoc]
  · intro J _ hJ
    dsimp only
    rw [if_neg hJ, zero_pow (pow_ne_zero D hp.out.ne_zero), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ I) h

lemma inFrobeniusSpan_mul {a b : K} (ha : InFrobeniusSpan (p ^ D) y a) (hb : InFrobeniusSpan (p ^ D) y b) : InFrobeniusSpan (p ^ D) y (a * b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  rw [Finset.sum_mul]
  refine inFrobeniusSpan_sum _ _ fun I _ => ?_
  rw [Finset.mul_sum]
  refine inFrobeniusSpan_sum _ _ fun J _ => ?_
  have : (∏ m, y m ^ (I m : ℕ)) * c I ^ p ^ D * ((∏ m, y m ^ (J m : ℕ)) * d J ^ p ^ D) =
      (∏ m, y m ^ ((I m : ℕ) + J m)) * (c I * d J) ^ p ^ D := by
    simp only [pow_add, Finset.prod_mul_distrib, mul_pow]
    ring
  rw [this]
  exact inFrobeniusSpan_monomial_mul_pow _ _

lemma inFrobeniusSpan_one : InFrobeniusSpan (p ^ D) y (1 : K) := by
  simpa using inFrobeniusSpan_monomial_mul_pow (y := y) (D := D) (fun _ => 0) 1

lemma inFrobeniusSpan_pow {a : K} (ha : InFrobeniusSpan (p ^ D) y a) (e : ℕ) : InFrobeniusSpan (p ^ D) y (a ^ e) := by
  induction e with
  | zero => simpa using inFrobeniusSpan_one
  | succ e ih =>
    rw [pow_succ]
    exact inFrobeniusSpan_mul ih ha

lemma inFrobeniusSpan_pow_char_pow (f : K) : InFrobeniusSpan (p ^ D) y (f ^ p ^ D) := by
  simpa using inFrobeniusSpan_monomial_mul_pow (y := y) (D := D) (fun _ => 0) f

lemma inFrobeniusSpan_inv {a : K} (ha : InFrobeniusSpan (p ^ D) y a) : InFrobeniusSpan (p ^ D) y a⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]
    exact inFrobeniusSpan_zero
  have hq : 0 < p ^ D := pow_pos hp.out.pos D
  have : a⁻¹ = a ^ (p ^ D - 1) * (a⁻¹) ^ p ^ D := by
    rw [inv_pow]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hq
    rw [he, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [this]
  exact inFrobeniusSpan_mul (inFrobeniusSpan_pow ha _) (inFrobeniusSpan_pow_char_pow _)

variable (p D y) in
def frobeniusSpanSubfield : Subfield K where
  carrier := {a | InFrobeniusSpan (p ^ D) y a}
  zero_mem' := inFrobeniusSpan_zero
  one_mem' := inFrobeniusSpan_one
  add_mem' := inFrobeniusSpan_add
  mul_mem' := inFrobeniusSpan_mul
  neg_mem' := fun {a} ha => by simpa using inFrobeniusSpan_sub inFrobeniusSpan_zero ha
  inv_mem' := fun _ ha => inFrobeniusSpan_inv ha

open IntermediateField in
theorem exists_inFrobeniusSpan_of_trdeg_eq {k : Type u} [Field k] [Desingularization.PerfectBaseField k] [Algebra k K] [Algebra.EssFiniteType k K]
    (hn : (n : Cardinal.{u}) = Algebra.trdeg k K) (D : ℕ) : ∃ y : Fin n → K, ∀ a : K, InFrobeniusSpan (p ^ D) y a := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hc : s.card = n := by
    have := hs.cardinalMk_eq_trdeg
    rw [Cardinal.mk_coe_finset, ← hn] at this
    exact_mod_cast this
  set e := s.equivFinOfCardEq hc
  set y : Fin n → K := fun m => (e.symm m : K)
  refine ⟨y, fun x => ?_⟩
  have hkV : ∀ c : k, algebraMap k K c ∈ frobeniusSpanSubfield p D y := fun c => by
    have : CharP k p := (RingHom.charP_iff_charP (algebraMap k K) p).2 inferInstance
    obtain ⟨z, hz⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p D c
    rw [← hz, map_pow]
    exact inFrobeniusSpan_pow_char_pow _
  set V' : IntermediateField k K := (frobeniusSpanSubfield p D y).toIntermediateField hkV
  have hB : adjoin k (s : Set K) ≤ V' := by
    rw [adjoin_le_iff]
    intro z hz
    have hze : z = y (e ⟨z, hz⟩) := by simp [y]
    change InFrobeniusSpan (p ^ D) y z
    rw [hze]
    simpa [Finset.prod_pow_eq_pow_sum, Pi.single_apply] using
      inFrobeniusSpan_monomial_mul_pow (y := y) (D := D) (Pi.single (e ⟨z, hz⟩) 1) 1
  set B := adjoin k (s : Set K)
  set V'' : IntermediateField B K := (frobeniusSpanSubfield p D y).toIntermediateField (fun b => hB b.2)
  have : CharP V'' p := (RingHom.charP_iff_charP (algebraMap V'' K) p).2 inferInstance
  have : ExpChar V'' p := ExpChar.prime hp.out
  have hs' : IsSeparable V'' x := (Algebra.IsSeparable.isSeparable B x).tower_top V''
  have : Algebra.IsSeparable V'' V''⟮x⟯ := (isSeparable_adjoin_simple_iff_isSeparable V'' K).2 hs'
  have : IsPurelyInseparable V'' V''⟮x⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem V'' K p).2 ⟨D, ⟨⟨x ^ p ^ D, inFrobeniusSpan_pow_char_pow x⟩, rfl⟩⟩
  have hx' := mem_adjoin_simple_self V'' x
  rw [V''⟮x⟯.eq_bot_of_isPurelyInseparable_of_isSeparable, mem_bot] at hx'
  obtain ⟨z, hz⟩ := hx'
  rw [← hz]
  exact z.2

end
end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end FrobeniusSpan

section RepresentedInBox

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p : ℕ} {n : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

def RepresentedInBox (η : K →ₐ[k] P) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (p D : ℕ) (f : MvPowerSeries (Fin n) P)
    (C : ℝ) : Prop :=
  ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ C) ∧
    Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p D (∑ s, a s • Φ (h s)) f

lemma RepresentedInBox.mono {D : ℕ} {f : MvPowerSeries (Fin n) P} {C C' : ℝ} (h : RepresentedInBox η Φ p D f C) (hC : C ≤ C') :
    RepresentedInBox η Φ p D f C' := by
  obtain ⟨r, g, a, h1, h2⟩ := h
  exact ⟨r, g, a, fun s => (h1 s).trans hC, h2⟩

lemma representedInBox_one (D : ℕ) : RepresentedInBox η Φ p D 1 1 :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => by simp, by
    intro I _; simp⟩

lemma RepresentedInBox.mul {D : ℕ} {f g : MvPowerSeries (Fin n) P} {C C' : ℝ} (hf : RepresentedInBox η Φ p D f C)
    (hg : RepresentedInBox η Φ p D g C') (hC : 0 ≤ C) : RepresentedInBox η Φ p D (f * g) (C * C') := by
  obtain ⟨r, h, a, h1, h2⟩ := hf
  obtain ⟨r', h', a', h1', h2'⟩ := hg
  refine ⟨r * r', fun s => h (finProdFinEquiv.symm s).1 * h' (finProdFinEquiv.symm s).2,
    fun s => a (finProdFinEquiv.symm s).1 * a' (finProdFinEquiv.symm s).2, fun s => ?_, ?_⟩
  · rw [norm_mul, map_mul, norm_mul]
    have e1 := h1 (finProdFinEquiv.symm s).1
    have e2 := h1' (finProdFinEquiv.symm s).2
    calc ‖a (finProdFinEquiv.symm s).1‖ * ‖a' (finProdFinEquiv.symm s).2‖ *
          (‖η (h (finProdFinEquiv.symm s).1)‖ * ‖η (h' (finProdFinEquiv.symm s).2)‖)
        = (‖a (finProdFinEquiv.symm s).1‖ * ‖η (h (finProdFinEquiv.symm s).1)‖) *
          (‖a' (finProdFinEquiv.symm s).2‖ * ‖η (h' (finProdFinEquiv.symm s).2)‖) := by ring
      _ ≤ C * C' := mul_le_mul e1 e2 (by positivity) hC
  · have : (∑ s : Fin (r * r'), (a (finProdFinEquiv.symm s).1 * a' (finProdFinEquiv.symm s).2) •
        Φ (h (finProdFinEquiv.symm s).1 * h' (finProdFinEquiv.symm s).2)) =
        (∑ s, a s • Φ (h s)) * (∑ s, a' s • Φ (h' s)) := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun s => ?_
      simp only [map_mul, smul_mul_smul_comm]
    rw [this]
    exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.mul h2 h2'

lemma representedInBox_pow {D : ℕ} {f : MvPowerSeries (Fin n) P} {C : ℝ} (hf : RepresentedInBox η Φ p D f C) (hC : 0 ≤ C) (e : ℕ) :
    RepresentedInBox η Φ p D (f ^ e) (C ^ e) := by
  induction e with
  | zero => simpa using representedInBox_one D
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hf (pow_nonneg hC e)

lemma representedInBox_prod {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) P) (C : ι → ℝ)
    (hf : ∀ i ∈ s, RepresentedInBox η Φ p D (f i) (C i)) (hC : ∀ i ∈ s, 0 ≤ C i) :
    RepresentedInBox η Φ p D (∏ i ∈ s, f i) (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using representedInBox_one D
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hC i (Finset.mem_insert_of_mem hi)))
      (hC a (Finset.mem_insert_self _ _))

variable (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
include vc

lemma representedInBox_X (D : ℕ) (m : Fin n) {c : ℝ} (hc : 1 < c) : RepresentedInBox η Φ p D (X m) c := by
  obtain ⟨r, h, a, h1, h2⟩ := vc.gen D m c hc
  exact ⟨r, h, a, h1, fun I hI => h2 I hI⟩

lemma representedInBox_monomial (D : ℕ) (I : Fin n →₀ ℕ) {c : ℝ} (hc : 1 < c) :
    RepresentedInBox η Φ p D (monomial I 1) (c ^ ∑ m, I m) := by
  classical
  have key : ∀ d : Fin n →₀ ℕ, (monomial d (1 : P) : MvPowerSeries (Fin n) P) =
      d.prod fun s e => (X s : MvPowerSeries (Fin n) P) ^ e := by
    intro d
    induction d using Finsupp.induction with
    | zero => simp
    | single_add a b f ha hb ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ← ih,
        Finsupp.prod_single_index (by simp), X_pow_eq, monomial_mul_monomial, one_mul]
  have e1 : (monomial I (1 : P) : MvPowerSeries (Fin n) P) = ∏ m, X m ^ I m := by
    rw [key, Finsupp.prod_fintype _ _ (by simp)]
  rw [e1, ← Finset.prod_pow_eq_pow_sum]
  exact representedInBox_prod _ _ _ (fun m _ => representedInBox_pow (representedInBox_X vc D m hc) (by linarith) _)
    (fun m _ => pow_nonneg (by linarith) _)

end
end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end RepresentedInBox

section BoxCoefficients

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

noncomputable def boxExponent {n q : ℕ} (I : Fin n → Fin q) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma boxExponent_apply {n q : ℕ} (I : Fin n → Fin q) (m : Fin n) : boxExponent I m = I m := rfl

lemma eq_of_boxExponent_eq {n q : ℕ} {I J : Fin n → Fin q} (h : boxExponent I = boxExponent J) : I = J := by
  funext m; exact Fin.ext (by simpa [boxExponent_apply] using DFunLike.congr_fun h m)

lemma isInBox_boxExponent {n p D : ℕ} (I : Fin n → Fin (p ^ D)) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p D (boxExponent I) := fun m => (I m).2

noncomputable def boxCoeffs {n q : ℕ} {P : Type u} [CommRing P] (f : MvPowerSeries (Fin n) P) : (Fin n → Fin q) → P :=
  fun I => coeff (boxExponent I) f

section
variable {P : Type u} [CommRing P] {n p D : ℕ}

lemma boxCoeffs_smul (a : P) (f : MvPowerSeries (Fin n) P) :
    (boxCoeffs (a • f) : (Fin n → Fin (p ^ D)) → P) = a • boxCoeffs f := by
  funext I; simp [boxCoeffs]

lemma boxCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) P) :
    (boxCoeffs (∑ i ∈ s, f i) : (Fin n → Fin (p ^ D)) → P) = ∑ i ∈ s, boxCoeffs (f i) := by
  funext I; simp [boxCoeffs, Finset.sum_apply]

lemma boxCoeffs_eq_of_coeffEqOnBox {f g : MvPowerSeries (Fin n) P} (h : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p D f g) :
    (boxCoeffs f : (Fin n → Fin (p ^ D)) → P) = boxCoeffs g := by
  funext I; exact h _ (isInBox_boxExponent I)

lemma boxCoeffs_monomial [DecidableEq (Fin n → Fin (p ^ D))] (I : Fin n → Fin (p ^ D)) :
    (boxCoeffs (monomial (boxExponent I) (1 : P)) : (Fin n → Fin (p ^ D)) → P) = Pi.single I 1 := by
  funext J
  simp only [boxCoeffs, coeff_monomial, Pi.single_apply]
  by_cases h : J = I
  · subst h; simp
  · rw [if_neg (fun e => h (eq_of_boxExponent_eq e)), if_neg h]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {n : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

lemma exists_one_lt_pow_le {c₀ : ℝ} (hc : 1 < c₀) (N : ℕ) : ∃ c : ℝ, 1 < c ∧ c ^ N ≤ c₀ := by
  refine ⟨c₀ ^ ((1 : ℝ) / (N + 1)), Real.one_lt_rpow hc (by positivity), ?_⟩
  calc (c₀ ^ ((1 : ℝ) / (N + 1))) ^ N ≤ (c₀ ^ ((1 : ℝ) / (N + 1))) ^ (N + 1) :=
        pow_le_pow_right₀ (Real.one_le_rpow hc.le (by positivity)) (Nat.le_succ N)
    _ = c₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), Real.rpow_one]

theorem exists_scaled_boxCoeffs_norm_le_norm_sum (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) {c₀ : ℝ} (hc : 1 < c₀) :
    ∃ (g : (Fin n → Fin (p ^ D)) → K) (α : (Fin n → Fin (p ^ D)) → P), (∀ J, α J ≠ 0) ∧
      (∀ J, ‖α J‖ * ‖η (g J)‖ ≤ c₀) ∧ ∀ Z : (Fin n → Fin (p ^ D)) → P, ∀ J,
        ‖Z J‖ ≤ ‖∑ J', Z J' • (α J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P))‖ := by
  classical
  obtain ⟨c, hc1, hcN⟩ := exists_one_lt_pow_le hc (n * p ^ D)
  have hrep : ∀ I : Fin n → Fin (p ^ D), RepresentedInBox η Φ p D (monomial (boxExponent I) 1) c₀ := fun I => by
    refine (representedInBox_monomial vc D (boxExponent I) hc1).mono (le_trans ?_ hcN)
    refine pow_le_pow_right₀ hc1.le ?_
    calc ∑ m, boxExponent I m ≤ ∑ _m : Fin n, p ^ D := Finset.sum_le_sum fun m _ => (I m).2.le
      _ = n * p ^ D := by simp
  choose r h a hb heq using hrep
  set u : (Σ I : Fin n → Fin (p ^ D), Fin (r I)) → (Fin n → Fin (p ^ D)) → P :=
    fun x => a x.1 x.2 • boxCoeffs (Φ (h x.1 x.2)) with hu
  set γ : (Fin n → Fin (p ^ D)) → (Σ I : Fin n → Fin (p ^ D), Fin (r I)) → P :=
    fun I x => if x.1 = I then 1 else 0 with hγ
  have hsum : ∀ I, ∑ x, γ I x • u x = Pi.single I 1 := fun I => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single I]
    · simp only [hγ, hu, if_true, one_smul]
      rw [← boxCoeffs_monomial I, ← boxCoeffs_eq_of_coeffEqOnBox (heq I), boxCoeffs_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [boxCoeffs_smul]
    · intro I' _ hI'; simp [hγ, hI']
    · intro hI; exact absurd (Finset.mem_univ I) hI
  obtain ⟨σ, hσ⟩ := exists_norm_le_norm_sum_smul_rows u γ (fun I x => by by_cases e : x.1 = I <;> simp [hγ, e]) hsum
  refine ⟨fun J => h (σ J).1 (σ J).2, fun J => a (σ J).1 (σ J).2, fun J hJ => ?_,
    fun J => hb _ _, fun Z J => hσ Z J⟩
  have := hσ (Pi.single J 1) J
  simp only [hu, hJ, zero_smul, Pi.single_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, norm_zero] at this
  simp at this
  linarith
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end BoxCoefficients

section BoxCoefficientIndependence

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} {η : K →ₐ[k] P}
  {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

lemma boxCoeffs_mul_pow_char_pow (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) (h b : K) :
    (boxCoeffs (Φ (h * b ^ p ^ D)) : (Fin n → Fin (p ^ D)) → P) = η b ^ p ^ D • boxCoeffs (Φ h) := by
  funext I
  simp only [boxCoeffs, map_mul, map_pow, Pi.smul_apply, smul_eq_mul]
  rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.coeff_mul_pow_char_pow_of_lt D _ _ _ (isInBox_boxExponent I), vc.const, mul_comm]

theorem exists_eq_sum_mul_pow_of_boxCoeffs_independent [CharP K p] (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) {y : Fin n → K} (hy : ∀ a : K, InFrobeniusSpan (p ^ D) y a)
    (g : (Fin n → Fin (p ^ D)) → K)
    (hind : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∑ J, Y J • (boxCoeffs (Φ (g J)) : (Fin n → Fin (p ^ D)) → P) = 0 → Y = 0) :
    ∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D := by
  classical
  have : ExpChar K p := ExpChar.prime hp.out
  set e : (Fin n → Fin (p ^ D)) → K := fun I => ∏ m, y m ^ (I m : ℕ) with he
  choose b hb using fun J => hy (g J)
  set Fk : K →+* K := iterateFrobenius K p D
  have hFk : ∀ x, Fk x = x ^ p ^ D := fun x => by simp [Fk, iterateFrobenius_def]
  set F : K →+* P := (η : K →+* P).comp Fk
  have hvg : ∀ J, (boxCoeffs (Φ (g J)) : (Fin n → Fin (p ^ D)) → P) = ∑ I, F (b J I) • boxCoeffs (Φ (e I)) := fun J => by
    conv_lhs => rw [hb J]
    rw [map_sum, boxCoeffs_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [boxCoeffs_mul_pow_char_pow vc D, show F (b J I) = η (b J I) ^ p ^ D by simp [F, hFk]]
  set Gm : Matrix (Fin n → Fin (p ^ D)) (Fin n → Fin (p ^ D)) P := Matrix.of fun J => boxCoeffs (Φ (g J))
  set Em : Matrix (Fin n → Fin (p ^ D)) (Fin n → Fin (p ^ D)) P := Matrix.of fun I => boxCoeffs (Φ (e I))
  have hG : Gm = (Matrix.of b).map F * Em := by
    ext J K'
    simp only [Gm, Em, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hvg J, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hGu : IsUnit Gm := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
    intro Y hY
    have := hind Y hY
    exact fun J => congrFun this J
  have hdet : F (Matrix.of b).det ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det Gm).1 hGu
    rw [hG, Matrix.det_mul, IsUnit.mul_iff] at hu
    rw [RingHom.map_det]; exact hu.1.ne_zero
  have hbu : IsUnit (Matrix.of b).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdet ?_
    rw [h0, map_zero]
  set bi := (Matrix.of b)⁻¹
  have hinv : bi.map Fk * (Matrix.of b).map Fk = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hbu, Matrix.map_one _ (map_zero Fk) (map_one Fk)]
  have hgv : g = ((Matrix.of b).map Fk).mulVec e := by
    funext J
    rw [hb J]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, hFk, he]
    exact Finset.sum_congr rfl fun I _ => mul_comm _ _
  have hev : e = (bi.map Fk).mulVec g := by
    rw [hgv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  intro a
  obtain ⟨c, hc⟩ := hy a
  refine ⟨fun J => ∑ I, bi I J * c I, ?_⟩
  rw [hc]
  have : ∀ I, ∏ m, y m ^ (I m : ℕ) = e I := fun I => rfl
  simp only [this]
  rw [hev]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hFk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_pow_char_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end BoxCoefficientIndependence

section FrobeniusSpanningNormBound

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} {η : K →ₐ[k] P}
  {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem norm_sum_coeff_boxExponent_le (T : SettingWithHull p η n n' j m) (D : ℕ) {ι : Type*} [Fintype ι] (g : ι → K) (w : ι → T.KK)
    (I : Fin n → Fin (p ^ D)) :
    ‖∑ J, (w J : P) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J))‖ ≤ ‖∑ J, η (g J) * (w J : P) ^ p ^ D‖ := by
  classical
  set x : T.KK := ∑ J, (⟨η (g J), T.L_le (g J)⟩ : T.KK) * w J ^ p ^ D
  have hx : (x : P) = ∑ J, η (g J) * (w J : P) ^ p ^ D := by simp [x]
  have hle := T.norm_coeff_taylor_le x (Finsupp.mapDomain Sum.inl (boxExponent I))
  have hco : coeff (Finsupp.mapDomain Sum.inl (boxExponent I)) (T.taylor x) =
      ∑ J, (w J : P) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J)) := by
    simp only [x, map_sum, map_mul, map_pow, T.taylor_map_eq_subst]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [coeff_mul_pow_char_pow_of_lt D, coeff_mapDomain_inl_subst_X_inl, T.constantCoeff_taylor, mul_comm]
    intro i
    rcases i with i | i
    · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      exact (I i).2
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      exact pow_pos hp.out.pos D
  rw [hco] at hle
  rw [← hx]
  exact hle
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end FrobeniusSpanningNormBound
