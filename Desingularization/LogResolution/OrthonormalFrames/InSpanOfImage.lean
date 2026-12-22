module

public import Desingularization.LogResolution.OrthonormalFrames.LiftedTaylorHom
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Mathlib.Algebra.MvPolynomial.Expand
public import Desingularization.PowerSeriesOrder.TranscendenceDegreeBound
public import Desingularization.LogResolution.IsometricExtensions.NormResidue

@[expose] public section

section CoeffNormBoundFirstVars

section NormOfPowerApproximation

open scoped NNReal

namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.NormOneCriterion

section
variable {Q : Type*} [NormedField Q] [IsUltrametricDist Q]

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt hle (h i hi)

theorem one_le_norm_of_norm_sub_lt_one {a b : Q} (hb : 1 ≤ ‖b‖) (hab : ‖a - b‖ < 1) : 1 ≤ ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖-(a - b)‖ := by
    have := IsUltrametricDist.norm_add_le_max a (-(a - b))
    simpa using this
  rw [norm_neg] at h1
  rcases le_max_iff.mp h1 with h | h
  · linarith
  · linarith

theorem norm_eq_one_of_norm_sub_lt_one {a b : Q} (ha : ‖a‖ = 1) (hab : ‖a - b‖ < 1) : ‖b‖ = 1 := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max a (-(a - b))
    simp only [neg_sub, add_sub_cancel] at this
    rw [norm_sub_rev] at hab
    rcases le_max_iff.mp this with h | h
    · linarith
    · linarith
  · exact one_le_norm_of_norm_sub_lt_one (b := a) (le_of_eq ha.symm) (by rw [norm_sub_rev]; exact hab)

end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.NormOneCriterion

namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.NormOneCriterion
open MvPolynomial

section
variable {Q : Type*} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [Fact p.Prime] [CharP Q p]

theorem exists_norm_pow_sub_lt_one_of_orthogonal_basis (K' Kj : Subfield Q) {d e : ℕ} (b : Fin d → Q)
    (hb : ∀ i, ‖b i‖ ≤ 1 ∧ ∃ c ∈ K', ‖b i ^ p ^ e - c‖ < 1)
    (hspan : ∀ x ∈ Kj, ∃ c : Fin d → Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i)
    (horth : ∀ c : Fin d → Q, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) :
    ∀ a ∈ Kj, ‖a‖ ≤ 1 → ∃ c ∈ K', ‖a ^ p ^ e - c‖ < 1 := by
  intro a ha ha1
  obtain ⟨c, hcK, rfl⟩ := hspan a ha
  choose dd hdK hdd using fun i => (hb i).2
  refine ⟨∑ i, c i ^ p ^ e * dd i,
    K'.sum_mem fun i _ => K'.mul_mem (K'.pow_mem (hcK i) _) (hdK i), ?_⟩
  rw [sum_pow_char_pow, ← Finset.sum_sub_distrib]
  apply norm_sum_lt_one
  intro i _
  rw [mul_pow, ← mul_sub, norm_mul, norm_pow]
  have hci : ‖c i‖ ≤ 1 := (horth c hcK i).trans ha1
  calc ‖c i‖ ^ p ^ e * ‖b i ^ p ^ e - dd i‖ ≤ 1 * ‖b i ^ p ^ e - dd i‖ := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hci
    _ < 1 := by rw [one_mul]; exact hdd i

theorem one_le_norm_eval_of_pow_approx (K' Kj : Subfield Q) (e : ℕ)
    (happ : ∀ a ∈ Kj, ‖a‖ ≤ 1 → ∃ c ∈ K', ‖a ^ p ^ e - c‖ < 1)
    {m : ℕ} (y : Fin m → Q) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hK : ∀ G : MvPolynomial (Fin m) Q, (∀ I, G.coeff I ∈ K') →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖)
    (G : MvPolynomial (Fin m) Q) (hG : ∀ I, G.coeff I ∈ Kj) (hle : ∀ I, ‖G.coeff I‖ ≤ 1)
    (J0 : Fin m →₀ ℕ) (hJ : ‖G.coeff J0‖ = 1) : 1 ≤ ‖eval y G‖ := by
  classical
  choose! cf hcfK hcf using fun J => happ (G.coeff J) (hG J) (hle J)
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set H : MvPolynomial (Fin m) Q := ∑ J ∈ G.support, monomial J (cf J) with hH
  have hJ0 : J0 ∈ G.support := by
    rw [mem_support_iff]; intro h; rw [h, norm_zero] at hJ; exact zero_ne_one hJ
  have hcoefH : H.coeff J0 = cf J0 := by
    simp [hH, coeff_sum, coeff_monomial, hJ0]
  have hcf1 : ‖cf J0‖ = 1 := norm_eq_one_of_norm_sub_lt_one (by rw [norm_pow, hJ, one_pow]) (hcf J0)
  have hexp : ∀ I, (expand (p ^ e) H).coeff I ∈ K' := by
    intro I
    rw [hH, map_sum, coeff_sum]
    refine K'.sum_mem fun J _ => ?_
    rw [expand_monomial, coeff_monomial]
    split_ifs
    · exact hcfK J
    · exact K'.zero_mem
  have h1 : 1 ≤ ‖eval (y ^ p ^ e) H‖ := by
    have := hK (expand (p ^ e) H) hexp ((p ^ e) • J0)
    rwa [coeff_expand_smul _ hq, hcoefH, hcf1, eval_expand] at this
  set mon : (Fin m →₀ ℕ) → Q := fun J => J.prod fun i k => y i ^ k with hmon
  have hmon1 : ∀ J, ‖mon J‖ ≤ 1 := by
    intro J
    simp only [hmon, Finsupp.prod, norm_prod, norm_pow]
    exact Finset.prod_le_one₀ (fun i _ => by positivity)
      fun i _ => pow_le_one₀ (norm_nonneg _) (hy i)
  have hmonq : ∀ J : Fin m →₀ ℕ, (J.prod fun i k => (y ^ p ^ e) i ^ k) = mon J ^ p ^ e := by
    intro J
    simp only [hmon, Finsupp.prod]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.pow_apply, ← pow_mul, ← pow_mul, mul_comm]
  have hA : eval y G ^ p ^ e = ∑ J ∈ G.support, G.coeff J ^ p ^ e * mon J ^ p ^ e := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [eval_monomial, mul_pow]
  have hB : eval (y ^ p ^ e) H = ∑ J ∈ G.support, cf J * mon J ^ p ^ e := by
    rw [hH, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [eval_monomial, hmonq]
  have hdiff : ‖eval y G ^ p ^ e - eval (y ^ p ^ e) H‖ < 1 := by
    rw [hA, hB, ← Finset.sum_sub_distrib]
    apply norm_sum_lt_one
    intro J _
    rw [← sub_mul, norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hcf J)
      (pow_le_one₀ (norm_nonneg _) (hmon1 J))
  have h2 := one_le_norm_of_norm_sub_lt_one h1 hdiff
  rw [norm_pow] at h2
  by_contra hlt
  rw [not_le] at hlt
  have := pow_lt_one₀ (norm_nonneg _) hlt hq
  linarith

end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.NormOneCriterion

end NormOfPowerApproximation

section CoeffNormBoundFirstVars

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem norm_coeff_le_norm_eval_of_mem_firstVarsField [Fact p.Prime] [CharP k p] (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s)
    {m : ℕ} (y : Fin m → E.Q) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hK : ∀ G : MvPolynomial (Fin m) E.Q, (∀ I, G.coeff I ∈ L.K') →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖) :
    ∀ G : MvPolynomial (Fin m) E.Q, (∀ I, G.coeff I ∈ L.Kj) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖ := by
  classical
  intro G hG I
  by_cases hGI : G.coeff I = 0
  · rw [hGI, norm_zero]
    exact norm_nonneg _
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨d, e, b, hb, hspan, horth⟩ := L.rad
  have hK'Kj : L.K' ≤ L.Kj := by
    rw [L.Kj_eq]
    exact le_sup_left
  have happ := NormOneCriterion.exists_norm_pow_sub_lt_one_of_orthogonal_basis L.K' L.Kj b (fun i => (hb i).2) hspan horth
  have hne : G.support.Nonempty := ⟨I, MvPolynomial.mem_support_iff.mpr hGI⟩
  obtain ⟨J0, hJ0, hmax⟩ := G.support.exists_max_image (fun J => ‖G.coeff J‖) hne
  have hM : 0 < ‖G.coeff J0‖ := norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hJ0)
  have hle : ∀ J, ‖G.coeff J‖ ≤ ‖G.coeff J0‖ := by
    intro J
    by_cases hJ : J ∈ G.support
    · exact hmax J hJ
    · rw [MvPolynomial.notMem_support_iff.mp hJ, norm_zero]
      exact hM.le
  obtain ⟨c, hcK, hc⟩ := hv _ hM
  have h1 := NormOneCriterion.one_le_norm_eval_of_pow_approx L.K' L.Kj e happ y hy hK (MvPolynomial.C c⁻¹ * G)
    (fun J => by
      rw [MvPolynomial.coeff_C_mul]
      exact L.Kj.mul_mem (hK'Kj (L.K'.inv_mem hcK)) (hG J))
    (fun J => by
      rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv, hc, inv_mul_le_iff₀ hM, mul_one]
      exact hle J) J0
    (by
      rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv, hc]
      exact inv_mul_cancel₀ hM.ne')
  rw [map_mul, MvPolynomial.eval_C, norm_mul, norm_inv, hc, le_inv_mul_iff₀ hM, mul_one] at h1
  exact (hle I).trans h1
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end CoeffNormBoundFirstVars

end CoeffNormBoundFirstVars

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

def InSpanOfImage (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) (x : E.Q) : Prop :=
  ∃ (r : ℕ) (a : Fin r → E.Q) (g : Fin r → M), (∀ i, a i ∈ L.K') ∧ x = ∑ i, a i * L.η (g i)

variable {M : IntermediateField k K}

theorem InSpanOfImage.pointEmbedding (g : M) : InSpanOfImage L M (L.η g) :=
  ⟨1, fun _ => 1, fun _ => g, fun _ => L.K'.one_mem, by simp⟩

theorem InSpanOfImage.of_mem_baseField {c : E.Q} (hc : c ∈ L.K') : InSpanOfImage L M c :=
  ⟨1, fun _ => c, fun _ => 1, fun _ => hc, by simp⟩

theorem InSpanOfImage.add {x y : E.Q} (hx : InSpanOfImage L M x) (hy : InSpanOfImage L M y) : InSpanOfImage L M (x + y) := by
  obtain ⟨r, a, g, ha, rfl⟩ := hx
  obtain ⟨r', a', g', ha', rfl⟩ := hy
  refine ⟨r + r', Fin.append a a', Fin.append g g', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact ha i
    · rw [Fin.append_right]; exact ha' i
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem InSpanOfImage.mul {x y : E.Q} (hx : InSpanOfImage L M x) (hy : InSpanOfImage L M y) : InSpanOfImage L M (x * y) := by
  obtain ⟨r, a, g, ha, rfl⟩ := hx
  obtain ⟨r', a', g', ha', rfl⟩ := hy
  let e := finProdFinEquiv (m := r) (n := r')
  refine ⟨r * r', fun i => a (e.symm i).1 * a' (e.symm i).2, fun i => g (e.symm i).1 * g' (e.symm i).2,
    fun i => L.K'.mul_mem (ha _) (ha' _), ?_⟩
  rw [Equiv.sum_comp e.symm (fun x => a x.1 * a' x.2 * L.η ((g x.1 * g' x.2 : M) : K)),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [IntermediateField.coe_mul, map_mul]; ring

theorem InSpanOfImage.baseField_mul {c x : E.Q} (hc : c ∈ L.K') (hx : InSpanOfImage L M x) : InSpanOfImage L M (c * x) :=
  (InSpanOfImage.of_mem_baseField hc).mul hx

theorem InSpanOfImage.pow {x : E.Q} (hx : InSpanOfImage L M x) (e : ℕ) : InSpanOfImage L M (x ^ e) := by
  induction e with
  | zero => simpa using (InSpanOfImage.of_mem_baseField (L := L) (M := M) L.K'.one_mem)
  | succ e ih => rw [pow_succ]; exact ih.mul hx

theorem InSpanOfImage.sum {ι : Type*} (s : Finset ι) (f : ι → E.Q) (h : ∀ i ∈ s, InSpanOfImage L M (f i)) :
    InSpanOfImage L M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InSpanOfImage.of_mem_baseField (L := L) (M := M) L.K'.zero_mem)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InSpanOfImage.prod {ι : Type*} (s : Finset ι) (f : ι → E.Q) (h : ∀ i ∈ s, InSpanOfImage L M (f i)) :
    InSpanOfImage L M (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InSpanOfImage.of_mem_baseField (L := L) (M := M) L.K'.one_mem)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InSpanOfImage.eval {s : ℕ} {y : Fin s → E.Q} (hy : ∀ l, InSpanOfImage L M (y l)) (G : MvPolynomial (Fin s) E.Q)
    (hG : ∀ I, G.coeff I ∈ L.K') : InSpanOfImage L M (MvPolynomial.eval y G) := by
  rw [MvPolynomial.eval_eq]
  exact InSpanOfImage.sum _ _ fun I _ => InSpanOfImage.baseField_mul (hG I) (InSpanOfImage.prod _ _ fun l _ => (hy l).pow _)

theorem mem_completeField_of_inSpanOfImage (Y : TaylorData L) {x : E.Q} (hx : InSpanOfImage L M x) : x ∈ L.KK := by
  obtain ⟨r, a, g, ha, rfl⟩ := hx
  exact sum_mem fun i _ => mul_mem (L.le₂ (ha i)) (Y.L_le (g i))
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
