module

public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.LogResolution.SphericallyCompleteFields.LowerTriangularFrame
public import Mathlib.FieldTheory.RatFunc.Basic
public import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties
public import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugates
public import Desingularization.LogResolution.AbhyankarInequality.StableDiscs
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section PowCharApproximation

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {p : ℕ} [Fact p.Prime] [CharP N p]
  {K : Subfield N} {n : ℕ} {z : Fin n → K}

lemma neg_pow_char (y : N) : (-y) ^ p = -(y ^ p) := by
  have := sub_pow_char (p := p) (0 : N) y
  rw [zero_sub, zero_pow (Fact.out : p.Prime).ne_zero, zero_sub] at this
  exact this

lemma exists_norm_sub_pow_char_le (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) (κ : K) :
    ∃ κ₁ : K, ∀ x : N, ‖x - κ₁‖ ^ p ≤ ‖x ^ p - κ‖ := by
  obtain ⟨c, hc⟩ := hz.1 κ
  set I₀ : Fin n → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩ with hI₀
  refine ⟨c I₀, fun x => ?_⟩
  set d : (Fin n → Fin p) → N := fun I => if I = I₀ then x - (c I₀ : N) else -(c I : N) with hdd
  have key := (hz'.2 d I₀).1
  have hdI₀ : d I₀ = x - (c I₀ : N) := by simp [hdd]
  have hd : ∀ I, d I ^ p = (if I = I₀ then x ^ p else 0) - (c I : N) ^ p := by
    intro I
    by_cases h : I = I₀
    · rw [h, hdI₀, sub_pow_char, if_pos rfl]
    · simp only [hdd, if_neg h, zero_sub]; exact neg_pow_char _
  have hκ : (κ : N) = ∑ I, (∏ m, ((z m : K) : N) ^ (I m : ℕ)) * (c I : N) ^ p := by
    rw [hc]; push_cast; rfl
  have e : ∑ I, (∏ m, (z m : N) ^ (I m : ℕ)) * d I ^ p = x ^ p - κ := by
    simp_rw [hd, mul_sub, Finset.sum_sub_distrib]
    rw [hκ]
    congr 1
    rw [Finset.sum_eq_single I₀ (fun I _ h => by rw [if_neg h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    simp [hI₀]
  rw [e, hdI₀] at key
  exact key

lemma exists_norm_sub_pow_char_pow_le (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) :
    ∀ (e : ℕ) (κ : K), ∃ κ₀ : K, ∀ x : N, ‖x - κ₀‖ ^ (p ^ e) ≤ ‖x ^ (p ^ e) - κ‖
  | 0, κ => ⟨κ, fun x => by simp⟩
  | e + 1, κ => by
    obtain ⟨κ₁, h₁⟩ := exists_norm_sub_pow_char_le hz hz' κ
    obtain ⟨κ₀, h₀⟩ := exists_norm_sub_pow_char_pow_le hz hz' e κ₁
    refine ⟨κ₀, fun x => ?_⟩
    rw [pow_succ, pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (h₀ x) p).trans (h₁ _)

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end PowCharApproximation

section NormBetweenRoots

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Polynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {Ω : Type u} [NormedField Ω] [IsAlgClosed Ω]

lemma exists_norm_between (x : Ω) (hx0 : x ≠ 0) (hx1 : ‖x‖ ≠ 1) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ t : Ω, r < ‖t‖ ∧ ‖t‖ < s := by
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  obtain ⟨x₁, hx₁0, hx₁⟩ : ∃ x₁ : Ω, x₁ ≠ 0 ∧ ‖x₁‖ < 1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx0, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ h
  have hg : 0 < ‖x₁‖ := norm_pos_iff.2 hx₁0
  have hβ : r / s < 1 := (div_lt_one hs).2 hrs
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hg hβ
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x₁ hN0
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0.ne'] at hy
    exact hx₁0 hy.symm
  set μ := ‖y‖ with hμ
  have hμ0 : 0 < μ := norm_pos_iff.2 hy0
  have hμN : μ ^ N = ‖x₁‖ := by rw [hμ, ← norm_pow, hy]
  have hμβ : r / s < μ := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ hμ0.le h N
    linarith
  have hμ1 : μ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := N) h
    linarith
  have ha : 1 < μ⁻¹ := one_lt_inv₀ hμ0 |>.2 hμ1
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hs ha
  refine ⟨y⁻¹ ^ n, ?_, ?_⟩
  · rw [norm_zpow, norm_inv, ← hμ]
    have e : μ⁻¹ ^ (n + 1) = μ⁻¹ ^ n * μ⁻¹ := zpow_add_one₀ (inv_ne_zero hμ0.ne') n
    rw [e] at hn2
    have h1 : s * μ ≤ μ⁻¹ ^ n := by
      have := mul_le_mul_of_nonneg_right hn2 hμ0.le
      rwa [mul_assoc, inv_mul_cancel₀ hμ0.ne', mul_one] at this
    have h2 : r < s * μ := by
      have := (div_lt_iff₀ hs).1 hμβ
      linarith
    linarith
  · rw [norm_zpow, norm_inv, ← hμ]
    exact hn1

lemma norm_eval_eq_of_forall_roots (P : Polynomial Ω) (x y : Ω) (h : ∀ τ ∈ P.roots, ‖x - τ‖ = ‖y - τ‖) :
    ‖P.eval x‖ = ‖P.eval y‖ := by
  have hP := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [← hP, eval_mul, eval_mul, eval_C, eval_C, norm_mul, norm_mul, eval_multiset_prod,
    eval_multiset_prod]
  congr 1
  rw [← normHom_apply, ← normHom_apply, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro τ hτ
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C, normHom_apply]
  exact h τ hτ

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end NormBetweenRoots

section AlgebraicOverImage

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {N Ω : Type u} [NormedField N] [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

def IsAlgebraicOverImage (f : N →+* Ω) (K : Subfield N) (τ : Ω) : Prop :=
  ∃ P : Polynomial K, P ≠ 0 ∧ P.eval₂ (f.comp K.subtype) τ = 0

omit [IsAlgClosed Ω] in
lemma norm_add_eq_left_of_lt {x y : Ω} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      have := norm_sub_le_max (x + y) y; rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 this with h1 | h1 <;> linarith

omit [IsUltrametricDist Ω] [IsAlgClosed Ω] in
lemma isAlgebraicOverImage_sub_one {f : N →+* Ω} {K : Subfield N} {τ : Ω} (h : IsAlgebraicOverImage f K τ) : IsAlgebraicOverImage f K (τ - 1) := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.comp (Polynomial.X + Polynomial.C 1), Polynomial.comp_X_add_C_ne_zero_iff.2 hP, ?_⟩
  rw [Polynomial.eval₂_comp]
  simp [h0]

lemma exists_lt_norm_forall_norm_add_sub_eq (f : N →+* Ω) (K : Subfield N) (A : Ω) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hfar : ∀ τ, IsAlgebraicOverImage f K τ → s ≤ ‖A - τ‖) :
    ∃ t : Ω, r < ‖t‖ ∧ ∀ τ, IsAlgebraicOverImage f K τ → ‖A + t - τ‖ = ‖A - τ‖ := by
  by_cases hex : ∃ x : Ω, x ≠ 0 ∧ ‖x‖ ≠ 1
  · obtain ⟨x, hx0, hx1⟩ := hex
    obtain ⟨t, h1, h2⟩ := exists_norm_between x hx0 hx1 hr hrs
    refine ⟨t, h1, fun τ hτ => ?_⟩
    rw [show A + t - τ = (A - τ) + t by ring]
    exact norm_add_eq_left_of_lt (lt_of_lt_of_le h2 (hfar τ hτ))
  · push Not at hex
    have h0 : IsAlgebraicOverImage f K 0 := ⟨Polynomial.X, Polynomial.X_ne_zero, by simp⟩
    have hA1 : ‖A‖ ≤ 1 := by
      by_cases hA : A = 0
      · rw [hA, norm_zero]; exact zero_le_one
      · exact (hex A hA).le
    have hs1 : s ≤ 1 := by
      have := hfar 0 h0; rw [sub_zero] at this; linarith
    refine ⟨1, by rw [norm_one]; linarith, fun τ hτ => ?_⟩
    have hne1 : A - τ ≠ 0 := fun h => by
      have := hfar τ hτ; rw [h, norm_zero] at this; linarith
    have hne2 : A + 1 - τ ≠ 0 := by
      intro h
      have := hfar (τ - 1) (isAlgebraicOverImage_sub_one hτ)
      rw [show A - (τ - 1) = A + 1 - τ by ring, h, norm_zero] at this
      linarith
    rw [hex _ hne1, hex _ hne2]

omit [IsUltrametricDist Ω] [IsAlgClosed Ω] in
lemma liftRingHom_algebraMap {K : Type u} [Field K] (φ : Polynomial K →+* Ω)
    (hφ : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors Ω).comap φ) (P : Polynomial K) :
    RatFunc.liftRingHom φ hφ (algebraMap _ (RatFunc K) P) = φ P := by
  have := RatFunc.liftRingHom_apply_div φ hφ P 1
  rwa [map_one, div_one, map_one, div_one] at this

lemma exists_isAlgebraicOverImage_norm_sub_lt (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →+* Ω) (hf : ∀ x, ‖f x‖ = ‖x‖) (K : Subfield N) (a : N)
    {r : ℝ} (hr : 0 ≤ r) (hP : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ r)) {s : ℝ}
    (hrs : r < s) : ∃ τ : Ω, IsAlgebraicOverImage f K τ ∧ ‖f a - τ‖ < s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hiso⟩ := exists_lt_norm_forall_norm_add_sub_eq f K (f a) hr hrs hcon
  set φ₀ : K →+* Ω := f.comp K.subtype with hφ₀
  set b := f a + t with hb
  have hnorm : ∀ P : Polynomial K, ‖P.eval₂ φ₀ b‖ = ‖P.eval₂ φ₀ (f a)‖ := by
    intro P
    rw [← Polynomial.eval_map, ← Polynomial.eval_map]
    apply norm_eval_eq_of_forall_roots
    intro τ hτ
    have hne := Polynomial.ne_zero_of_mem_roots hτ
    have hroot := (Polynomial.mem_roots hne).1 hτ
    refine hiso τ ⟨P, fun h => hne (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [← Polynomial.eval_map]; exact hroot
  have hnz : ∀ P : Polynomial K, P ≠ 0 → P.eval₂ φ₀ (f a) ≠ 0 := by
    intro P hP0 h
    have := hcon (f a) ⟨P, hP0, h⟩
    rw [sub_self, norm_zero] at this; linarith
  have hnzb : ∀ P : Polynomial K, P ≠ 0 → P.eval₂ φ₀ b ≠ 0 := by
    intro P hP0 h
    have := hnorm P; rw [h, norm_zero] at this
    exact hnz P hP0 (norm_eq_zero.1 this.symm)
  set ψA := Polynomial.eval₂RingHom φ₀ (f a) with hψA
  set ψB := Polynomial.eval₂RingHom φ₀ b with hψB
  have hA : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors Ω).comap ψA := fun P hP =>
    mem_nonZeroDivisors_of_ne_zero (hnz P (nonZeroDivisors.ne_zero hP))
  have hB : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors Ω).comap ψB := fun P hP =>
    mem_nonZeroDivisors_of_ne_zero (hnzb P (nonZeroDivisors.ne_zero hP))
  set gA := RatFunc.liftRingHom ψA hA with hgA
  set gB := RatFunc.liftRingHom ψB hB with hgB
  letI : NormedField (RatFunc K) := NormedField.induced (RatFunc K) Ω gA gA.injective
  have hgBn : ∀ x : RatFunc K, ‖gB x‖ = ‖x‖ := by
    intro x
    show ‖gB x‖ = ‖gA x‖
    rw [hgA, hgB, RatFunc.liftRingHom_apply, RatFunc.liftRingHom_apply, norm_div, norm_div]
    simp only [hψA, hψB, Polynomial.coe_eval₂RingHom, hnorm]
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomm⟩ :=
    hAm (RatFunc K) Ω Ω gA gB (fun x => ⟨rfl, hgBn x⟩)
  have hev : ∀ P : Polynomial K, f₁ (ψA P) = f₂ (ψB P) := by
    intro P
    have := congrArg (fun g : RatFunc K →+* S => g (algebraMap _ (RatFunc K) P)) hcomm
    simp only [RingHom.comp_apply, hgA, hgB, liftRingHom_algebraMap] at this
    exact this
  have hK : ∀ x ∈ K, (f₁.comp f) x = (f₂.comp f) x := by
    intro x hx
    have := hev (Polynomial.C ⟨x, hx⟩)
    simp only [hψA, hψB, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hφ₀,
      RingHom.comp_apply, Subfield.subtype_apply] at this
    simpa using this
  have hX : f₁ (f a) = f₂ b := by
    have := hev Polynomial.X
    simpa [hψA, hψB] using this
  have h := hP S (f₁.comp f) (f₂.comp f) (fun x => ⟨by simp [hf₁, hf], by simp [hf₂, hf]⟩) hK
  simp only [RingHom.comp_apply] at h
  rw [hX, ← map_sub, hf₂, show b - f a = t by rw [hb]; ring] at h
  linarith

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end AlgebraicOverImage

section PerfectClosureImage

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]

abbrev primeSubfield : Subfield Ω := (ZMod.castHom (dvd_refl p) Ω).fieldRange

instance instCharPPrimeSubfield : CharP (primeSubfield p Ω) p := ((primeSubfield p Ω).subtype.charP_iff_charP p).2 inferInstance

lemma isTrivialOn_primeSubfield : Desingularization.LogResolution.Henselization.IsTrivialOn (primeSubfield p Ω) Ω (NormedField.valuation (K := Ω)) := by
  intro c hc
  obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 c.2
  have hc' : (c : Ω) = ZMod.castHom (dvd_refl p) Ω x := hx.symm
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hc; ext; rw [hc', map_zero]; rfl
  have h1 : (ZMod.castHom (dvd_refl p) Ω x) ^ (p - 1) = 1 := by
    rw [← map_pow, ZMod.pow_card_sub_one_eq_one hx0, map_one]
  have hn : ‖(c : Ω)‖ = 1 := by
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    rw [hc']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (by have := (Fact.out : p.Prime).two_le; omega)).1 this
  rw [NormedField.valuation_apply]
  ext
  simp only [coe_nnnorm, NNReal.coe_one]
  exact hn

variable {Ω} {N : Type u} [NormedField N]

lemma pow_char_pow_add_mem {K' : Subfield Ω} {x : Ω} {e : ℕ} (h : x ^ (p ^ e) ∈ K') (d : ℕ) :
    x ^ (p ^ (e + d)) ∈ K' := by
  rw [pow_add, pow_mul]; exact K'.pow_mem h _

def perfectClosureImage (f : N →+* Ω) (K : Subfield N) : Subfield Ω where
  carrier := {x | ∃ e : ℕ, x ^ (p ^ e) ∈ K.map f}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨d, hd⟩
    refine ⟨e + d, ?_⟩
    rw [mul_pow]
    exact Subfield.mul_mem _ (pow_char_pow_add_mem p he d) (by rw [add_comm]; exact pow_char_pow_add_mem p hd e)
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨d, hd⟩
    refine ⟨e + d, ?_⟩
    rw [add_pow_char_pow]
    exact Subfield.add_mem _ (pow_char_pow_add_mem p he d) (by rw [add_comm]; exact pow_char_pow_add_mem p hd e)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨e, he⟩
    refine ⟨e, ?_⟩
    have := sub_pow_char_pow (p := p) (0 : Ω) x (n := e)
    rw [zero_sub, zero_pow (pow_pos (Fact.out : p.Prime).pos e).ne', zero_sub] at this
    rw [this]
    exact Subfield.neg_mem _ he
  inv_mem' := by
    rintro x ⟨e, he⟩
    exact ⟨e, by rw [inv_pow]; exact Subfield.inv_mem _ he⟩

lemma map_le_perfectClosureImage (f : N →+* Ω) (K : Subfield N) : K.map f ≤ perfectClosureImage p f K :=
  fun x hx => ⟨0, by simpa using hx⟩

lemma exists_pow_char_pow_eq_of_mem_perfectClosureImage [IsAlgClosed Ω] (f : N →+* Ω) (K : Subfield N) {c : Ω} (hc : c ∈ perfectClosureImage p f K)
    (j : ℕ) : ∃ d ∈ perfectClosureImage p f K, d ^ (p ^ j) = c := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos j)
  refine ⟨d, ⟨j + e, ?_⟩, hd⟩
  rw [pow_add, pow_mul, hd]; exact he

lemma algebraMap_primeSubfield_mem_perfectClosureImage (f : N →+* Ω) (K : Subfield N) (x : primeSubfield p Ω) :
    algebraMap (primeSubfield p Ω) Ω x ∈ perfectClosureImage p f K := by
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 x.2
  refine map_le_perfectClosureImage p f K ?_
  show (x : Ω) ∈ K.map f
  rw [← hy, ZMod.castHom_apply, ZMod.cast_eq_val, ← map_natCast f]
  exact Subfield.mem_map.2 ⟨_, natCast_mem K _, rfl⟩

def perfectClosureImageIntermediateField (f : N →+* Ω) (K : Subfield N) : IntermediateField (primeSubfield p Ω) Ω :=
  (perfectClosureImage p f K).toIntermediateField (algebraMap_primeSubfield_mem_perfectClosureImage p f K)

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end PerfectClosureImage

section ConjugateNormBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames IntermediateField Polynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {N Ω k : Type u} [NormedField N] [NormedField Ω] [IsUltrametricDist Ω] [Field k]
  [Algebra k Ω]

lemma norm_sub_conj_le_max (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (E : IntermediateField k Ω)
    (hE : Desingularization.LogResolution.LocalMonomialization.HasIsometricConjugates (NormedField.valuation (K := Ω)) E) (f : N →+* Ω)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (K : Subfield N) (hKE : ∀ x ∈ K, f x ∈ E) (a : N) {r : ℝ}
    (hP : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ r)) (τ τ' : Ω) (hτ : IsIntegral E τ)
    (hτ' : aeval τ' (minpoly E τ) = 0) : ‖f a - τ'‖ ≤ max r ‖f a - τ‖ := by
  set L := E⟮τ⟯ with hL
  set pb := adjoin.powerBasis hτ with hpb
  have hgen : aeval τ' (minpoly E pb.gen) = 0 := by
    rw [hpb, adjoin.powerBasis, minpoly_gen]; exact hτ'
  set σ : L →ₐ[E] Ω := pb.lift τ' hgen with hσ
  have hfin : FiniteDimensional E L := adjoin.finiteDimensional hτ
  have hiso : ∀ x : L, ‖σ x‖ = ‖x‖ := by
    intro x
    have hx : IsIntegral E x := Algebra.IsIntegral.isIntegral x
    have hx' : IsIntegral E (x : Ω) := hx.algebraMap (B := Ω)
    have hroot : aeval (σ x) (minpoly E (x : Ω)) = 0 := by
      rw [show (x : Ω) = algebraMap L Ω x from rfl,
        minpoly.algebraMap_eq (algebraMap L Ω).injective x, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
    have := hE (x : Ω) (σ x) hx' hroot
    rw [NormedField.valuation_apply, NormedField.valuation_apply] at this
    exact congrArg NNReal.toReal this
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomm⟩ :=
    hAm L Ω Ω (L.val : L →+* Ω) (σ : L →+* Ω) (fun x => ⟨rfl, hiso x⟩)
  have hev : ∀ y : L, f₁ (y : Ω) = f₂ (σ y) := fun y => by
    have := congrArg (fun g : L →+* S => g y) hcomm
    simpa using this
  have hK : ∀ x ∈ K, (f₁.comp f) x = (f₂.comp f) x := by
    intro x hx
    have := hev (algebraMap E L ⟨f x, hKE x hx⟩)
    rw [AlgHom.commutes] at this
    simpa using this
  have hττ : f₁ τ = f₂ τ' := by
    have := hev pb.gen
    rw [hσ, PowerBasis.lift_gen] at this
    simpa [hpb, adjoin.powerBasis] using this
  have h := hP S (f₁.comp f) (f₂.comp f) (fun x => ⟨by simp [hf₁, hf], by simp [hf₂, hf]⟩) hK
  simp only [RingHom.comp_apply] at h
  have e : f₂ (f a - τ') = (f₂ (f a) - f₁ (f a)) + f₁ (f a - τ) := by
    rw [map_sub, map_sub, hττ]; ring
  rw [← hf₂ (f a - τ'), e, ← hf₁ (f a - τ)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ le_rfl)
  rw [norm_sub_rev]; exact h

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end ConjugateNormBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Polynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

theorem approxOfEmbeddingPairInvariant_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    ApproxOfEmbeddingPairInvariant.{u} p := by
  intro N _ _ _ K n z hz hz' a r r' hr hrr' hP
  obtain ⟨Ω, _, _, _, _, f, hf⟩ := hAmb N
  haveI : CharP Ω p := (f.charP_iff_charP p).1 inferInstance
  set r₂ := (r + r') / 2 with hr₂def
  have hr₂ : r < r₂ := by rw [hr₂def]; linarith
  have hr₂' : r₂ < r' := by rw [hr₂def]; linarith
  have hr₂0 : 0 ≤ r₂ := by linarith
  obtain ⟨τ, ⟨P, hP0, hPτ⟩, hτ⟩ := exists_isAlgebraicOverImage_norm_sub_lt hAm f hf K a hr hP hr₂
  set w := NormedField.valuation (K := Ω) with hw
  set F := perfectClosureImageIntermediateField p f K with hF
  obtain ⟨⟨E, hE⟩, hFsub, -, hE4⟩ := (Desingularization.LogResolution.Henselization.HenselizationField.henselizationBasicProperties (k := primeSubfield p Ω) w) F
  obtain ⟨-, hEE, hdist⟩ := hE4 E hE
  have hIso : Desingularization.LogResolution.LocalMonomialization.HasIsometricConjugates w E := Desingularization.LogResolution.Henselization.IsometricConjugates.hasIsometricConjugates_of_henselization_eq w E p hEE
  have hFE : ∀ c ∈ F, c ∈ E := fun c hc => by
    have := hFsub hc; rw [← hE] at this; exact this
  have hKE : ∀ x ∈ K, f x ∈ E := fun x hx =>
    hFE _ (map_le_perfectClosureImage p f K (Subfield.mem_map.2 ⟨x, hx, rfl⟩))
  set G := P.map (f.comp K.subtype) with hG
  have hG0 : G ≠ 0 := by
    rw [hG, Ne, Polynomial.map_eq_zero_iff (f.comp K.subtype).injective]; exact hP0
  have hint : IsIntegral E τ :=
    (Desingularization.LogResolution.Henselization.RootDiscs.isIntegral_and_natDegree_minpoly_le_of_root E G hG0 (fun i => by
      rw [hG, Polynomial.coeff_map]; exact hKE _ (P.coeff i).2) τ
      (by rw [hG, Polynomial.eval_map]; exact hPτ)).1
  have hconj : ∀ τ', aeval τ' (minpoly E τ) = 0 → ‖f a - τ'‖ < r₂ := fun τ' h =>
    lt_of_le_of_lt (norm_sub_conj_le_max hAm E hIso f hf K hKE a hP τ τ' hint h) (max_lt hr₂ hτ)
  set R : NNReal := r₂.toNNReal with hR
  have hwR : ∀ x : Ω, w x < R ↔ ‖x‖ < r₂ := fun x => by
    rw [hw, NormedField.valuation_apply, hR, Real.lt_toNNReal_iff_coe_lt, coe_nnnorm]
  have hdE : Desingularization.LogResolution.LocalMonomialization.valDist w (f a) E < R := by
    by_contra hcon
    push Not at hcon
    have hcond : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (f a - τ') < Desingularization.LogResolution.LocalMonomialization.valDist w (f a) E :=
      fun τ' h => lt_of_lt_of_le ((hwR _).2 (hconj τ' h)) hcon
    obtain ⟨j, -, -, b, hb, hlt⟩ :=
      Desingularization.LogResolution.Henselization.RootDiscs.exists_pow_sub_lt_valDist_pow_of_forall_root_lt w p (isTrivialOn_primeSubfield p Ω) E (f a) τ hint hcond
    set q := p ^ j with hq
    have h1 : Desingularization.LogResolution.LocalMonomialization.valDist w (f a ^ q) F < Desingularization.LogResolution.LocalMonomialization.valDist w (f a) E ^ q := by
      rw [← hdist]
      exact lt_of_le_of_lt (Desingularization.LogResolution.Henselization.HenselizationField.valDist_le_valuation_sub w _ E hb) hlt
    obtain ⟨c, hc, hc'⟩ := Desingularization.LogResolution.Henselization.HenselizationField.exists_mem_valuation_sub_lt_of_valDist_lt w _ F h1
    obtain ⟨d, hd, hdq⟩ := exists_pow_char_pow_eq_of_mem_perfectClosureImage p f K hc j
    have h2 : w (f a - d) ^ q < Desingularization.LogResolution.LocalMonomialization.valDist w (f a) E ^ q := by
      rw [← map_pow, hq, sub_pow_char_pow, ← hq, hdq]; exact hc'
    have h3 : w (f a - d) < Desingularization.LogResolution.LocalMonomialization.valDist w (f a) E :=
      lt_of_pow_lt_pow_left₀ q (by simp) h2
    exact absurd (Desingularization.LogResolution.Henselization.HenselizationField.valDist_le_valuation_sub w (f a) E (hFE d hd)) (not_le.2 h3)
  rw [hdist] at hdE
  obtain ⟨c, hc, hc'⟩ := Desingularization.LogResolution.Henselization.HenselizationField.exists_mem_valuation_sub_lt_of_valDist_lt w _ F hdE
  rw [hwR] at hc'
  obtain ⟨e, he⟩ := hc
  obtain ⟨κ, hκ, hκe⟩ := Subfield.mem_map.1 he
  obtain ⟨κ₀, hκ₀⟩ := exists_norm_sub_pow_char_pow_le hz hz' e ⟨κ, hκ⟩
  refine ⟨κ₀, κ₀.2, ?_⟩
  have h4 : ‖a ^ (p ^ e) - κ‖ = ‖f a - c‖ ^ (p ^ e) := by
    rw [← hf, map_sub, map_pow, hκe, ← norm_pow, sub_pow_char_pow]
  have h5 := hκ₀ a
  rw [h4] at h5
  have h6 : ‖a - κ₀‖ ^ (p ^ e) < r₂ ^ (p ^ e) :=
    lt_of_le_of_lt h5 (pow_lt_pow_left₀ hc' (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos e).ne')
  exact (lt_of_pow_lt_pow_left₀ _ hr₂0 h6).le.trans hr₂'.le

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows
