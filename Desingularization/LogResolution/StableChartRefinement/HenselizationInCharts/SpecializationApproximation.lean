module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.EvaluationOnCoordinateRing
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

section Specialization

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

noncomputable def specializationFun (f : L) : Ω :=
  evalSeries A ((z' : Ω) * a j) (Classical.choose (exists_num_den_mem_axisRing A f)) /
    evalSeries A ((z' : Ω) * a j) (Classical.choose (Classical.choose_spec (exists_num_den_mem_axisRing A f)))

include hG hz in
theorem evalSeries_ne_zero_of_mem_axisRing {d : L} (hd : (d : Ω) ∈ A.Sg) (hd0 : (d : Ω) ≠ 0) : evalSeries A ((z' : Ω) * a j) d ≠ 0 := by
  intro h
  have := nnnorm_evalSeries_of_mem_axisRing A hG z' j hz hd
  rw [h, nnnorm_zero] at this
  exact hd0 (nnnorm_eq_zero.mp this.symm)

theorem mul_mem_axisRing {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) : ((f * g : L) : Ω) ∈ A.Sg := by
  push_cast; exact mul_mem hf hg

theorem add_mem_axisRing {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) : ((f + g : L) : Ω) ∈ A.Sg := by
  push_cast; exact add_mem hf hg

include hG hz in
theorem specializationFun_eq_div {f n d : L} (hn : (n : Ω) ∈ A.Sg) (hd : (d : Ω) ∈ A.Sg) (hd0 : (d : Ω) ≠ 0) (hfd : f * d = n) :
    specializationFun A z' j f (a := a) = evalSeries A ((z' : Ω) * a j) n / evalSeries A ((z' : Ω) * a j) d := by
  obtain ⟨hn', hd', hd0', hfd'⟩ := Classical.choose_spec (Classical.choose_spec (exists_num_den_mem_axisRing A f))
  unfold specializationFun
  set n' := Classical.choose (exists_num_den_mem_axisRing A f)
  set d' := Classical.choose (Classical.choose_spec (exists_num_den_mem_axisRing A f))
  have hkey : n * d' = n' * d := by rw [← hfd, show n' = f * d' from hfd'.symm]; ring
  have e1 := evalSeries_mul_of_mem_axisRing A hG z' j hz hn hd'
  have e2 := evalSeries_mul_of_mem_axisRing A hG z' j hz hn' hd
  rw [hkey, e2] at e1
  rw [div_eq_div_iff (evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd' hd0') (evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd hd0)]
  rw [e1]

theorem one_mem_axisRing : ((1 : L) : Ω) ∈ A.Sg := by simp

theorem evalSeries_mul_algebraMap (c : k) : evalSeries A ((z' : Ω) * a j) (algebraMap k L c) = algebraMap k Ω c := evalSeries_algebraMap A _ c

noncomputable def specializationAlgHom : L →ₐ[k] Ω where
  toFun := specializationFun A z' j (a := a)
  map_one' := by
    rw [specializationFun_eq_div A hG z' j hz (one_mem_axisRing A) (one_mem_axisRing A) (by simp) (mul_one 1)]
    exact div_self (evalSeries_ne_zero_of_mem_axisRing A hG z' j hz (one_mem_axisRing A) (by simp))
  map_mul' f g := by
    obtain ⟨n₁, d₁, hn₁, hd₁, h₁, e₁⟩ := exists_num_den_mem_axisRing A f
    obtain ⟨n₂, d₂, hn₂, hd₂, h₂, e₂⟩ := exists_num_den_mem_axisRing A g
    have h12 : ((d₁ * d₂ : L) : Ω) ≠ 0 := by push_cast; exact mul_ne_zero h₁ h₂
    rw [specializationFun_eq_div A hG z' j hz (mul_mem_axisRing A hn₁ hn₂) (mul_mem_axisRing A hd₁ hd₂) h12
        (by rw [← e₁, ← e₂]; ring), specializationFun_eq_div A hG z' j hz hn₁ hd₁ h₁ e₁, specializationFun_eq_div A hG z' j hz hn₂ hd₂ h₂ e₂,
      evalSeries_mul_of_mem_axisRing A hG z' j hz hn₁ hn₂, evalSeries_mul_of_mem_axisRing A hG z' j hz hd₁ hd₂]
    rw [div_mul_div_comm]
  map_zero' := by
    have h0 : ((0 : L) : Ω) ∈ A.Sg := by simp
    rw [specializationFun_eq_div A hG z' j hz h0 (one_mem_axisRing A) (by simp) (zero_mul 1)]
    have : (0 : L) = algebraMap k L 0 := by simp
    rw [this, evalSeries_mul_algebraMap, map_zero, zero_div]
  map_add' f g := by
    obtain ⟨n₁, d₁, hn₁, hd₁, h₁, e₁⟩ := exists_num_den_mem_axisRing A f
    obtain ⟨n₂, d₂, hn₂, hd₂, h₂, e₂⟩ := exists_num_den_mem_axisRing A g
    have h12 : ((d₁ * d₂ : L) : Ω) ≠ 0 := by push_cast; exact mul_ne_zero h₁ h₂
    have hn : ((n₁ * d₂ + n₂ * d₁ : L) : Ω) ∈ A.Sg := add_mem_axisRing A (mul_mem_axisRing A hn₁ hd₂) (mul_mem_axisRing A hn₂ hd₁)
    rw [specializationFun_eq_div A hG z' j hz hn (mul_mem_axisRing A hd₁ hd₂) h12 (by rw [← e₁, ← e₂]; ring),
      specializationFun_eq_div A hG z' j hz hn₁ hd₁ h₁ e₁, specializationFun_eq_div A hG z' j hz hn₂ hd₂ h₂ e₂,
      evalSeries_add_of_mem_axisRing A hG z' j hz (mul_mem_axisRing A hn₁ hd₂) (mul_mem_axisRing A hn₂ hd₁), evalSeries_mul_of_mem_axisRing A hG z' j hz hn₁ hd₂,
      evalSeries_mul_of_mem_axisRing A hG z' j hz hn₂ hd₁, evalSeries_mul_of_mem_axisRing A hG z' j hz hd₁ hd₂]
    have s1 := evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd₁ h₁
    have s2 := evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd₂ h₂
    field_simp
  commutes' c := by
    have hc : ((algebraMap k L c : L) : Ω) ∈ A.Sg := by
      simp
    rw [specializationFun_eq_div A hG z' j hz hc (one_mem_axisRing A) (by simp) (mul_one _), evalSeries_mul_algebraMap]
    have : (1 : L) = algebraMap k L 1 := by simp
    rw [this, evalSeries_mul_algebraMap, map_one, div_one]

theorem specializationAlgHom_apply (f : L) : specializationAlgHom A hG z' j hz f = specializationFun A z' j f (a := a) := rfl

theorem specializationAlgHom_of_mem_axisRing {f : L} (hf : (f : Ω) ∈ A.Sg) : specializationAlgHom A hG z' j hz f = evalSeries A ((z' : Ω) * a j) f := by
  rw [specializationAlgHom_apply, specializationFun_eq_div A hG z' j hz hf (one_mem_axisRing A) (by simp) (mul_one f)]
  have : (1 : L) = algebraMap k L 1 := by simp
  rw [this, evalSeries_mul_algebraMap, map_one, div_one]

theorem nnnorm_specializationAlgHom (f : L) : ‖specializationAlgHom A hG z' j hz f‖₊ = ‖(f : Ω)‖₊ := by
  obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A f
  rw [specializationAlgHom_apply, specializationFun_eq_div A hG z' j hz hn hd h0 e, nnnorm_div, nnnorm_evalSeries_of_mem_axisRing A hG z' j hz hn, nnnorm_evalSeries_of_mem_axisRing A hG z' j hz hd]
  rw [← e]; push_cast; rw [nnnorm_mul, mul_div_cancel_right₀ _ (nnnorm_ne_zero_iff.mpr h0)]

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end Specialization

section SpecializationGaussPoint

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (x : ι → Ω) (M : ℝ≥0) (hM : 0 < M)
    (h : ∀ i ∈ s, ‖x i‖₊ < M) : ‖∑ i ∈ s, x i‖₊ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans_lt
      (max_lt (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

noncomputable def truncPolynomialMap (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (p : MvPolynomial (Fin N) L) (E : ℕ) :
    MvPolynomial (Fin N) L :=
  ∑ m ∈ p.support, ∑ e ∈ Finset.range E,
    monomial (m + Finsupp.single j e) (PowerSeries.coeff e (A.τ (p.coeff m)) * z' ^ e)

theorem eval₂_truncPolynomialMap (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (p : MvPolynomial (Fin N) L) (E : ℕ)
    (a : Fin N → Ω) :
    eval₂ (L.val : L →+* Ω) a (truncPolynomialMap A z' j p E) =
      ∑ m ∈ p.support, (m.prod fun i k => a i ^ k) *
        ∑ e ∈ Finset.range E, A.coeff e (p.coeff m) * ((z' : Ω) * a j) ^ e := by
  unfold truncPolynomialMap
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval₂_monomial, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  simp only [PowerSeriesFlow.coeff, expansionCoeff, RingHom.coe_coe, map_mul, map_pow]
  simp only [mul_pow]
  show (_ : Ω) * (_ : Ω) ^ e * _ = _
  simp only [IntermediateField.coe_val]
  ring

theorem truncPolynomialMap_coeff (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (p : MvPolynomial (Fin N) L) (E : ℕ)
    (m₀ : Fin N →₀ ℕ) :
    (((truncPolynomialMap A z' j p E).coeff m₀ : L) : Ω) =
      ∑ x ∈ p.support ×ˢ Finset.range E,
        if x.1 + Finsupp.single j x.2 = m₀ then A.coeff x.2 (p.coeff x.1) * (z' : Ω) ^ x.2 else 0 := by
  classical
  unfold truncPolynomialMap
  rw [Finset.sum_product]
  simp only [coeff_sum, coeff_monomial]
  push_cast
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [PowerSeriesFlow.coeff, expansionCoeff]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem eval₂_specializationAlgHom_eq_sum (p : MvPolynomial (Fin N) L) :
    eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p = ∑ m ∈ p.support, (m.prod fun i k => a i ^ k) * specializationAlgHom A hG z' j hz (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂_monomial]; simp only [RingHom.coe_coe]; ring

include hz in
theorem nnnorm_coeff_le_nnnorm_eval₂_specializationAlgHom (p : MvPolynomial (Fin N) L) (hp : ∀ m, ((p.coeff m : L) : Ω) ∈ A.Sg) (d : Fin N →₀ ℕ) :
    ‖((p.coeff d : L) : Ω)‖₊ ≤ ‖eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p‖₊ := by
  classical
  by_cases hne : p.support.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hne
    simp [hne]
  set c : (Fin N →₀ ℕ) → ℝ≥0 := fun m => ‖((p.coeff m : L) : Ω)‖₊ with hc
  set M := p.support.sup' hne c with hM
  have hMd : ∀ d, c d ≤ M := by
    intro d
    by_cases hd : d ∈ p.support
    · exact Finset.le_sup' c hd
    · rw [MvPolynomial.notMem_support_iff] at hd; simp [hc, hd]
  obtain ⟨m₁, hm₁, hm₁M⟩ := Finset.exists_mem_eq_sup' hne c
  have hMpos : 0 < M := by
    rw [hM, hm₁M]; exact nnnorm_pos.mpr (by simpa using (MvPolynomial.mem_support_iff.mp hm₁))
  have hSne : (p.support.filter fun m => c m = M).Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm₁, hm₁M.symm⟩⟩
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image _ (fun m : Fin N →₀ ℕ => m j) hSne
  obtain ⟨hm₀s, hm₀M⟩ := Finset.mem_filter.mp hm₀
  have hlt : ∀ m ∈ p.support, m j < m₀ j → c m < M := by
    intro m hm hmj
    refine lt_of_le_of_ne (hMd m) fun heq => ?_
    exact absurd (hmin m (Finset.mem_filter.mpr ⟨hm, heq⟩)) (not_le.mpr hmj)
  have hfixz := isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz
  have hcoef : ∀ E, 1 ≤ E → M ≤ ‖(((truncPolynomialMap A z' j p E).coeff m₀ : L) : Ω)‖₊ := by
    intro E hE
    rw [truncPolynomialMap_coeff]
    have hmem : ((m₀, 0) : (Fin N →₀ ℕ) × ℕ) ∈ p.support ×ˢ Finset.range E :=
      Finset.mem_product.mpr ⟨hm₀s, Finset.mem_range.mpr hE⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Finsupp.single_zero, add_zero, if_true, pow_zero, mul_one, coeff_zero_apply]
    set R := ∑ x ∈ (p.support ×ˢ Finset.range E).erase (m₀, 0),
      (if x.1 + Finsupp.single j x.2 = m₀ then A.coeff x.2 (p.coeff x.1) * (z' : Ω) ^ x.2 else 0) with hR
    have hRlt : ‖R‖₊ < M := by
      refine nnnorm_sum_lt_of_forall_lt _ _ M hMpos fun x hx => ?_
      obtain ⟨hx0, hx1⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxs, -⟩ := Finset.mem_product.mp hx1
      split_ifs with hxe
      · have hxj : x.1 j + x.2 = m₀ j := by
          have := congrArg (fun m : Fin N →₀ ℕ => m j) hxe
          simpa using this
        have hx2 : x.2 ≠ 0 := by
          intro h0
          apply hx0
          have : x.1 = m₀ := by simpa [h0] using hxe
          ext1 <;> simp [this, h0]
        have hcm := hlt x.1 hxs (by omega)
        rw [nnnorm_mul, nnnorm_pow]
        exact (hfixz _ _).trans_lt hcm
      · simpa using hMpos
    have h1 : M ≤ max ‖((p.coeff m₀ : L) : Ω) + R‖₊ ‖R‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (((p.coeff m₀ : L) : Ω) + R) (-R)
      rw [add_neg_cancel_right, nnnorm_neg] at this
      rw [← hm₀M]; exact this
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hRlt)
  have hlim : Filter.Tendsto (fun E => eval₂ (L.val : L →+* Ω) a (truncPolynomialMap A z' j p E)) Filter.atTop
      (nhds (eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p)) := by
    simp only [eval₂_truncPolynomialMap, eval₂_specializationAlgHom_eq_sum]
    refine tendsto_finsetSum _ fun m _ => (Filter.Tendsto.const_mul _ ?_)
    rw [specializationAlgHom_of_mem_axisRing A hG z' j hz (hp m)]
    exact (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A (hp m)) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)).tendsto_sum_nat
  have hM2 : M ≤ ‖eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p‖₊ := by
    refine ge_of_tendsto ((continuous_nnnorm.tendsto _).comp hlim) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with E hE
    have h := hG.2 (truncPolynomialMap A z' j p E) m₀
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
    exact (hcoef E hE).trans h
  exact (hMd d).trans hM2

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem exists_mul_coeff_mem_axisRing (A : PowerSeriesFlow L) {N : ℕ} (p : MvPolynomial (Fin N) L) :
    ∃ h : L, (h : Ω) ∈ A.Sg ∧ (h : Ω) ≠ 0 ∧ ∀ m, ((h * p.coeff m : L) : Ω) ∈ A.Sg := by
  classical
  choose n d hn hd hd0 hnd using fun m => exists_num_den_mem_axisRing A (p.coeff m)
  refine ⟨∏ m ∈ p.support, d m, ?_, ?_, fun m => ?_⟩
  · push_cast; exact prod_mem fun m _ => hd m
  · push_cast; exact Finset.prod_ne_zero_iff.mpr fun m _ => hd0 m
  · by_cases hm : m ∈ p.support
    · rw [← Finset.mul_prod_erase _ _ hm]
      have : (d m * ∏ x ∈ p.support.erase m, d x) * p.coeff m = n m * ∏ x ∈ p.support.erase m, d x := by
        rw [← hnd m]; ring
      rw [this]; push_cast
      exact mul_mem (hn m) (prod_mem fun x _ => hd x)
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]; simp

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem isGaussPoint_specializationAlgHom : IsGaussPoint (normValuation Ω) (specializationAlgHom A hG z' j hz) a 1 := by
  refine ⟨hG.1, fun q d => ?_⟩
  obtain ⟨h, hh, hh0, hhq⟩ := exists_mul_coeff_mem_axisRing A q
  have key := nnnorm_coeff_le_nnnorm_eval₂_specializationAlgHom A hG z' j hz (MvPolynomial.C h * q) (fun m => by rw [MvPolynomial.coeff_C_mul]; exact hhq m) d
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at key
  simp only [RingHom.coe_coe] at key
  push_cast at key
  rw [nnnorm_mul, nnnorm_mul, nnnorm_specializationAlgHom] at key
  have hpos : 0 < ‖(h : Ω)‖₊ := nnnorm_pos.mpr hh0
  have := le_of_mul_le_mul_left key hpos
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  show ‖specializationAlgHom A hG z' j hz (q.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a q‖₊
  rw [nnnorm_specializationAlgHom]; exact this

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end SpecializationGaussPoint

section GroupLawPolynomial

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def lawPolynomial (c : Ω) : MvPolynomial (Fin 2) Ω := X 0 + X 1 + C c * X 0 * X 1

theorem groupLawCoeff_eq_coeff_lawPolynomial_pow (c : Ω) (e e₁ e₂ : ℕ) :
    groupLawCoeff c e e₁ e₂ = (lawPolynomial c ^ e).coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂) := rfl

theorem eq_single_zero_add_single_one (d : Fin 2 →₀ ℕ) : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i; fin_cases i <;> simp

theorem one_le_add_of_mem_support_lawPolynomial (c : Ω) {d : Fin 2 →₀ ℕ} (hd : d ∈ (lawPolynomial c).support) : 1 ≤ d 0 + d 1 := by
  by_contra h
  have h0 : d = 0 := by
    rw [eq_single_zero_add_single_one d]
    have : d 0 = 0 := by omega
    have : d 1 = 0 := by omega
    simp [*]
  rw [MvPolynomial.mem_support_iff, h0] at hd
  apply hd
  rw [← MvPolynomial.constantCoeff_eq]
  simp [lawPolynomial]

theorem le_add_of_mem_support_lawPolynomial_pow (c : Ω) (n : ℕ) {d : Fin 2 →₀ ℕ} (hd : d ∈ (lawPolynomial c ^ n).support) : n ≤ d 0 + d 1 := by
  classical
  induction n generalizing d with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ] at hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
    have h1 := ih hd₁
    have h2 := one_le_add_of_mem_support_lawPolynomial c hd₂
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

theorem groupLawCoeff_eq_zero_of_add_lt (c : Ω) {e e₁ e₂ : ℕ} (h : e₁ + e₂ < e) : groupLawCoeff c e e₁ e₂ = 0 := by
  rw [groupLawCoeff_eq_coeff_lawPolynomial_pow]
  by_contra hne
  have := le_add_of_mem_support_lawPolynomial_pow c e (MvPolynomial.mem_support_iff.mpr hne)
  simp at this
  omega

def CoeffNormLeOne (p : MvPolynomial (Fin 2) Ω) : Prop := ∀ d, ‖p.coeff d‖₊ ≤ 1

theorem coeffNormLeOne_mul {p q : MvPolynomial (Fin 2) Ω} (hp : CoeffNormLeOne p) (hq : CoeffNormLeOne q) : CoeffNormLeOne (p * q) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  refine nnnorm_sum_le_of_forall_le _ _ _ fun x _ => ?_
  rw [nnnorm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul' (hp _) (hq _)
    _ = 1 := one_mul 1

theorem coeffNormLeOne_add {p q : MvPolynomial (Fin 2) Ω} (hp : CoeffNormLeOne p) (hq : CoeffNormLeOne q) : CoeffNormLeOne (p + q) := fun d => by
  rw [MvPolynomial.coeff_add]
  exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (hp d) (hq d))

theorem coeffNormLeOne_X (i : Fin 2) : CoeffNormLeOne (X i : MvPolynomial (Fin 2) Ω) := fun d => by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

theorem coeffNormLeOne_C {c : Ω} (hc : ‖c‖₊ ≤ 1) : CoeffNormLeOne (C c : MvPolynomial (Fin 2) Ω) := fun d => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs <;> simp [hc]

theorem coeffNormLeOne_pow {p : MvPolynomial (Fin 2) Ω} (hp : CoeffNormLeOne p) (n : ℕ) : CoeffNormLeOne (p ^ n) := by
  induction n with
  | zero =>
    classical
    intro d
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact coeffNormLeOne_mul ih hp

theorem nnnorm_groupLawCoeff_le_one {c : Ω} (hc : ‖c‖₊ ≤ 1) (e e₁ e₂ : ℕ) : ‖groupLawCoeff c e e₁ e₂‖₊ ≤ 1 := by
  rw [groupLawCoeff_eq_coeff_lawPolynomial_pow]
  refine coeffNormLeOne_pow ?_ e _
  exact coeffNormLeOne_add (coeffNormLeOne_add (coeffNormLeOne_X 0) (coeffNormLeOne_X 1)) (coeffNormLeOne_mul (coeffNormLeOne_mul (coeffNormLeOne_C hc) (coeffNormLeOne_X 0)) (coeffNormLeOne_X 1))

theorem eval₂_lawPolynomial_pow (c Y X : Ω) (n : ℕ) :
    eval₂ (RingHom.id Ω) ![Y, X] (lawPolynomial c ^ n) = (Y + X + c * Y * X) ^ n := by
  simp [lawPolynomial]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end GroupLawPolynomial

section GroupLawTripleSum

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization

theorem hasSum_groupLawCoeff_mul_pow {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (c Y X : Ω) (n : ℕ) :
    HasSum (fun ee : ℕ × ℕ => groupLawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2) ((Y + X + c * Y * X) ^ n) := by
  classical
  set s := (lawPolynomial c ^ n).support.image (fun d : Fin 2 →₀ ℕ => (d 0, d 1)) with hs
  have hzero : ∀ ee ∉ s, groupLawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2 = 0 := by
    intro ee hee
    have : groupLawCoeff c n ee.1 ee.2 = 0 := by
      rw [groupLawCoeff_eq_coeff_lawPolynomial_pow]
      by_contra hne
      apply hee
      rw [hs, Finset.mem_image]
      exact ⟨_, MvPolynomial.mem_support_iff.mpr hne, by simp⟩
    simp [this]
  have heq : ∑ ee ∈ s, groupLawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2 = (Y + X + c * Y * X) ^ n := by
    rw [hs, Finset.sum_image]
    · rw [← eval₂_lawPolynomial_pow, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [groupLawCoeff_eq_coeff_lawPolynomial_pow, ← eq_single_zero_add_single_one d, Fin.prod_univ_two]
      simp [mul_assoc]
    · intro d₁ _ d₂ _ h
      simp only [Prod.mk.injEq] at h
      rw [eq_single_zero_add_single_one d₁, eq_single_zero_add_single_one d₂, h.1, h.2]
  exact heq ▸ hasSum_sum_of_ne_finset_zero hzero

theorem summable_geometric_triple {μ : ℝ≥0} (hμ : μ < 1) :
    Summable (fun x : ℕ × (ℕ × ℕ) => (μ : ℝ) ^ x.1 * ((μ : ℝ) ^ x.2.1 * (μ : ℝ) ^ x.2.2)) := by
  have hgeo : Summable (fun n : ℕ => ‖((μ : ℝ) ^ n)‖) := by
    simpa using summable_geometric_of_lt_one μ.2 (by exact_mod_cast hμ)
  have hsum2 : Summable (fun ee : ℕ × ℕ => ‖((μ : ℝ) ^ ee.1 * (μ : ℝ) ^ ee.2)‖) := by
    have := summable_mul_of_summable_norm hgeo hgeo
    refine this.norm.congr fun ee => ?_
    simp
  exact summable_mul_of_summable_norm hgeo hsum2

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_add_add_mul_le (c Y X : Ω) (hc : ‖c‖₊ ≤ 1) {ρ : ℝ≥0} (hρ : ρ < 1) (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) :
    ‖Y + X + c * Y * X‖₊ ≤ ρ := by
  refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le hY hX)
  · rw [nnnorm_mul, nnnorm_mul]
    calc ‖c‖₊ * ‖Y‖₊ * ‖X‖₊ ≤ 1 * ρ * ρ := by gcongr
      _ ≤ ρ := by rw [one_mul]; exact mul_le_of_le_one_right zero_le hρ.le

noncomputable def lawTripleTerm (A : PowerSeriesFlow L) (f : L) (c X Y : Ω) (x : ℕ × (ℕ × ℕ)) : Ω :=
  A.coeff x.1 f * (groupLawCoeff c x.1 x.2.1 x.2.2 * Y ^ x.2.1 * X ^ x.2.2)

theorem nnnorm_lawTripleTerm_le (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {c X Y : Ω} (hc : ‖c‖₊ ≤ 1) {ρ μ : ℝ≥0}
    (hμ1 : μ < 1) (hμρ : ρ ≤ μ ^ 2) (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) (x : ℕ × (ℕ × ℕ)) :
    ‖lawTripleTerm A f c X Y x‖₊ ≤ μ ^ x.1 * (μ ^ x.2.1 * μ ^ x.2.2) := by
  obtain ⟨n, e₁, e₂⟩ := x
  by_cases hn : n ≤ e₁ + e₂
  · simp only [lawTripleTerm, nnnorm_mul, nnnorm_pow]
    have h1 : ‖A.coeff n f‖₊ ≤ 1 := by simpa using coeffBounded_of_mem_axisRing A hf n
    have h2 := nnnorm_groupLawCoeff_le_one hc n e₁ e₂
    calc ‖A.coeff n f‖₊ * (‖groupLawCoeff c n e₁ e₂‖₊ * ‖Y‖₊ ^ e₁ * ‖X‖₊ ^ e₂)
        ≤ 1 * (1 * (μ ^ 2) ^ e₁ * (μ ^ 2) ^ e₂) := by
          gcongr
          exacts [hY.trans hμρ, hX.trans hμρ]
      _ = μ ^ (2 * (e₁ + e₂)) := by ring
      _ ≤ μ ^ (n + (e₁ + e₂)) := pow_le_pow_of_le_one zero_le hμ1.le (by omega)
      _ = _ := by ring
  · rw [not_le] at hn
    simp [lawTripleTerm, groupLawCoeff_eq_zero_of_add_lt c hn]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end GroupLawTripleSum

section GroupLawSeries

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem nnnorm_lawConst_le_one (A : PowerSeriesFlow L) : ‖(A.lawc : Ω)‖₊ ≤ 1 := by
  have h := A.law_le
  rw [← NNReal.coe_le_coe]
  simpa using h

theorem summable_norm_lawTripleTerm (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {X Y : Ω} {ρ : ℝ≥0} (hρ : ρ < 1)
    (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) : Summable (fun x => ‖lawTripleTerm A f (A.lawc : Ω) X Y x‖) := by
  have hμ1 : NNReal.sqrt ρ < 1 := by
    have h := NNReal.sqrt_lt_sqrt.mpr hρ
    rwa [NNReal.sqrt_one] at h
  have hμρ : ρ ≤ NNReal.sqrt ρ ^ 2 := by rw [NNReal.sq_sqrt]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) (summable_geometric_triple hμ1)
  have h := nnnorm_lawTripleTerm_le A hf (nnnorm_lawConst_le_one A) hμ1 hμρ hX hY x
  rw [← NNReal.coe_le_coe] at h
  simpa using h

theorem hasSum_lawTripleTerm_sum_snd (A : PowerSeriesFlow L) (f : L) (c X Y : Ω) (n : ℕ) :
    HasSum (fun ee : ℕ × ℕ => lawTripleTerm A f c X Y (n, ee)) (A.coeff n f * (Y + X + c * Y * X) ^ n) :=
  (hasSum_groupLawCoeff_mul_pow c Y X n).mul_left (A.coeff n f)

theorem hasSum_lawTripleTerm_sum_fst (A : PowerSeriesFlow L) (f : L) (X Y : Ω) (ee : ℕ × ℕ) :
    HasSum (fun n : ℕ => lawTripleTerm A f (A.lawc : Ω) X Y (n, ee)) (A.coeff ee.2 (coeffElem A ee.1 f) * Y ^ ee.1 * X ^ ee.2) := by
  have hz : ∀ n ∉ Finset.range (ee.1 + ee.2 + 1), lawTripleTerm A f (A.lawc : Ω) X Y (n, ee) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    unfold lawTripleTerm
    rw [groupLawCoeff_eq_zero_of_add_lt _ (show ee.1 + ee.2 < n by omega)]
    simp
  have heq : ∑ n ∈ Finset.range (ee.1 + ee.2 + 1), lawTripleTerm A f (A.lawc : Ω) X Y (n, ee) =
      A.coeff ee.2 (coeffElem A ee.1 f) * Y ^ ee.1 * X ^ ee.2 := by
    have hlaw := A.law f ee.1 ee.2
    rw [show A.coeff ee.2 (coeffElem A ee.1 f) = expansionCoeff A.τ ee.2 (PowerSeries.coeff ee.1 (A.τ f)) from rfl, hlaw,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold lawTripleTerm PowerSeriesFlow.coeff
    ring
  exact heq ▸ hasSum_sum_of_ne_finset_zero hz

theorem hasSum_evalSeries_coeffElem_mul_pow (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {X Y : Ω} {ρ : ℝ≥0} (hρ : ρ < 1)
    (hX : ‖X‖₊ ≤ ρ) (e₁ : ℕ) :
    HasSum (fun e₂ : ℕ => A.coeff (e₁, e₂).2 (coeffElem A (e₁, e₂).1 f) * Y ^ (e₁, e₂).1 * X ^ (e₁, e₂).2)
      (evalSeries A X (coeffElem A e₁ f) * Y ^ e₁) := by
  have hce : ((coeffElem A e₁ f : L) : Ω) ∈ A.Sg := A.Sg_co f e₁ hf
  have h := (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hce) (show ‖X‖₊ ≤ 1 * ρ by rw [one_mul]; exact hX) hρ).mul_right (Y ^ e₁)
  have e : (fun e₂ : ℕ => A.coeff (e₁, e₂).2 (coeffElem A (e₁, e₂).1 f) * Y ^ (e₁, e₂).1 * X ^ (e₁, e₂).2) =
      fun i => A.coeff i (coeffElem A e₁ f) * X ^ i * Y ^ e₁ := by
    funext e₂
    dsimp only
    ring
  rw [e]
  exact h

theorem hasSum_evalSeries_coeffElem_law (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {X Y : Ω} {ρ : ℝ≥0} (hρ : ρ < 1)
    (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) :
    HasSum (fun e => evalSeries A X (coeffElem A e f) * Y ^ e) (evalSeries A (Y + X + (A.lawc : Ω) * Y * X) f) := by
  set F := lawTripleTerm A f (A.lawc : Ω) X Y with hF
  have hT : HasSum F (∑' x, F x) := (summable_norm_lawTripleTerm A hf hρ hX hY).of_norm.hasSum
  have hWρ : ‖Y + X + (A.lawc : Ω) * Y * X‖₊ ≤ 1 * ρ := by
    rw [one_mul]
    exact nnnorm_add_add_mul_le _ Y X (nnnorm_lawConst_le_one A) hρ hX hY
  have h1 := HasSum.prod_fiberwise (f := F) hT (hasSum_lawTripleTerm_sum_snd A f (A.lawc : Ω) X Y)
  have hTW := h1.unique (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) hWρ hρ)
  have hT' : HasSum (F ∘ (Equiv.prodComm (ℕ × ℕ) ℕ)) (∑' x, F x) := (Equiv.hasSum_iff _).mpr hT
  have h2 := HasSum.prod_fiberwise (f := F ∘ (Equiv.prodComm (ℕ × ℕ) ℕ)) hT' (hasSum_lawTripleTerm_sum_fst A f X Y)
  have h3 := HasSum.prod_fiberwise
    (f := fun ee : ℕ × ℕ => A.coeff ee.2 (coeffElem A ee.1 f) * Y ^ ee.1 * X ^ ee.2) h2
    (hasSum_evalSeries_coeffElem_mul_pow A hf hρ hX)
  rw [← hTW]
  exact h3

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end GroupLawSeries

section SpecializationApproximation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem coeff_mul_of_toPowerSeries_eq_C (A : PowerSeriesFlow L) {f : L} (hf : A.τ f = PowerSeries.C f) (g : L) (e : ℕ) :
    A.coeff e (f * g) = f * A.coeff e g := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff, map_mul, hf, PowerSeries.coeff_C_mul]
  push_cast; rfl

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem specializationAlgHom_of_toPowerSeries_eq_C {f : L} (hf : A.τ f = PowerSeries.C f) : specializationAlgHom A hG z' j hz f = f := by
  obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A f
  rw [specializationAlgHom_apply, specializationFun_eq_div A hG z' j hz hn hd h0 e]
  have hev : evalSeries A ((z' : Ω) * a j) n = f * evalSeries A ((z' : Ω) * a j) d := by
    rw [← e]; unfold evalSeries
    simp only [coeff_mul_of_toPowerSeries_eq_C A hf, mul_assoc]
    exact tsum_mul_left
  rw [hev, mul_div_cancel_right₀ _ (evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd h0)]

include hG hz in
theorem nnnorm_evalSeries_sub_lt_of_mem_axisRing {f : L} (hf : (f : Ω) ∈ A.Sg) (hf0 : (f : Ω) ≠ 0) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) :
    ‖evalSeries A ((z' : Ω) * a j) f - f‖₊ < ‖(f : Ω)‖₊ := by
  have hr := nnnorm_param_lt_one A z' hz
  have hfpos : 0 < ‖(f : Ω)‖₊ := nnnorm_pos.mpr hf0
  have hs := hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) hr
  have h1 : HasSum (fun e => A.coeff (e + 1) f * ((z' : Ω) * a j) ^ (e + 1)) (evalSeries A ((z' : Ω) * a j) f - f) := by
    have := (hasSum_nat_add_iff' 1).mpr hs
    simpa [coeff_zero_apply] using this
  set t : ℕ → ℝ≥0 := fun e => ‖A.coeff (e + 1) f * ((z' : Ω) * a j) ^ (e + 1)‖₊ with ht
  have htz : ∀ e, t e = ‖A.coeff (e + 1) f‖₊ * ‖(z' : Ω)‖₊ ^ (e + 1) := fun e => by
    simp only [ht, nnnorm_mul, nnnorm_pow, nnnorm_mul_coord_eq hG]
  have hlt : ∀ e, t e < ‖(f : Ω)‖₊ := by
    intro e
    rw [htz]
    refine lt_of_le_of_ne (isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz f (e + 1)) fun heq => hnt ⟨f, e + 1, Nat.succ_pos e, hf0, heq⟩
  obtain ⟨E, hE⟩ := exists_pow_lt_of_lt_one (half_pos hfpos) hr
  have hsmall : ∀ e, E ≤ e → t e ≤ ‖(f : Ω)‖₊ / 2 := by
    intro e he
    rw [htz]
    calc ‖A.coeff (e + 1) f‖₊ * ‖(z' : Ω)‖₊ ^ (e + 1) ≤ 1 * ‖(z' : Ω)‖₊ ^ E :=
          mul_le_mul' (by simpa using coeffBounded_of_mem_axisRing A hf (e + 1)) (pow_le_pow_of_le_one zero_le hr.le (by omega))
      _ ≤ ‖(f : Ω)‖₊ / 2 := by rw [one_mul]; exact hE.le
  set C := max (‖(f : Ω)‖₊ / 2) ((Finset.range E).sup t)
  have hC : C < ‖(f : Ω)‖₊ := by
    refine max_lt (half_lt_self hfpos) ?_
    exact (Finset.sup_lt_iff hfpos).mpr fun e _ => hlt e
  refine lt_of_le_of_lt (nnnorm_le_of_hasSum_of_le h1 C fun e => ?_) hC
  by_cases he : e < E
  · exact le_max_of_le_right (Finset.le_sup (f := t) (Finset.mem_range.mpr he))
  · exact le_max_of_le_left (hsmall e (not_lt.mp he))

include hG hz in
theorem nnnorm_specializationAlgHom_sub_lt (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) (f : L) (hf0 : (f : Ω) ≠ 0) :
    ‖specializationAlgHom A hG z' j hz f - f‖₊ < ‖(f : Ω)‖₊ := by
  obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A f
  have hn0 : (n : Ω) ≠ 0 := by
    rw [← e]; push_cast; exact mul_ne_zero hf0 h0
  rw [specializationAlgHom_apply, specializationFun_eq_div A hG z' j hz hn hd h0 e]
  have hsd := evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd h0
  have h1 := nnnorm_evalSeries_sub_lt_of_mem_axisRing A hG z' j hz hn hn0 hnt
  have h2 := nnnorm_evalSeries_sub_lt_of_mem_axisRing A hG z' j hz hd h0 hnt
  have hfe : (f : Ω) = n / d := by rw [← e]; push_cast; field_simp
  set sn := evalSeries A ((z' : Ω) * a j) n
  set sd := evalSeries A ((z' : Ω) * a j) d
  have hnd : sn / sd - (f : Ω) = ((sn - n) * d - n * (sd - d)) / (sd * d) := by
    rw [hfe]; field_simp; ring
  have hsdn : ‖sd‖₊ = ‖(d : Ω)‖₊ := nnnorm_evalSeries_of_mem_axisRing A hG z' j hz hd
  rw [hnd, nnnorm_div, nnnorm_mul, hsdn, hfe, nnnorm_div]
  have hdpos : 0 < ‖(d : Ω)‖₊ := nnnorm_pos.mpr h0
  rw [div_lt_div_iff₀ (mul_pos hdpos hdpos) hdpos]
  have hnum : ‖(sn - n) * d - n * (sd - d)‖₊ < ‖(n : Ω)‖₊ * ‖(d : Ω)‖₊ := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [nnnorm_mul]; exact mul_lt_mul_of_pos_right h1 hdpos
    · rw [nnnorm_neg, nnnorm_mul]; exact mul_lt_mul_of_pos_left h2 (nnnorm_pos.mpr hn0)
  calc ‖(sn - n) * d - n * (sd - d)‖₊ * ‖(d : Ω)‖₊ < ‖(n : Ω)‖₊ * ‖(d : Ω)‖₊ * ‖(d : Ω)‖₊ :=
        mul_lt_mul_of_pos_right hnum hdpos
    _ = _ := by ring

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end SpecializationApproximation
