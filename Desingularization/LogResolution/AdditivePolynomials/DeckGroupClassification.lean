module

public import Desingularization.LogResolution.AdditivePolynomials.BlockNorm
public import Desingularization.LogResolution.AdditivePolynomials.BestApproximation
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame

@[expose] public section

section IsometryFixingGenerators

section OrthonormalExtension

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

theorem isOrthonormal_snoc {t : ℕ} (b : Fin t → P) (hb : IsOrthonormal K' b) (y : P) (c : Fin t → P)
    (hc : ∀ l, c l ∈ K') (hmin : ∀ c' : Fin t → P, (∀ l, c' l ∈ K') →
      ‖y - ∑ l, c l * b l‖ ≤ ‖y - ∑ l, c' l * b l‖)
    (hd0 : y - ∑ l, c l * b l ≠ 0) (lam : P) (hlamK : lam ∈ K') (hlam : ‖lam‖ = ‖y - ∑ l, c l * b l‖) :
    IsOrthonormal K' (Fin.snoc (α := fun _ => P) b (lam⁻¹ * (y - ∑ l, c l * b l))) := by
  set d := y - ∑ l, c l * b l with hd
  set bn := lam⁻¹ * d with hbn
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨fun l => ?_, fun c' hc' l => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last, hbn1]
    · rw [Fin.snoc_castSucc]; exact hb.1 i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set s := ∑ i : Fin t, c' (Fin.castSucc i) * b i
    set γ := c' (Fin.last t)
    have hγK : γ ∈ K' := hc' _
    have hγ : ‖γ‖ ≤ ‖s + γ * bn‖ := by
      by_cases hγ0 : γ = 0
      · rw [hγ0, norm_zero]; exact norm_nonneg _
      have e : s + γ * bn = (γ * lam⁻¹) * (y - ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l) := by
        have : ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l =
            ∑ l, c l * b l - lam * γ⁻¹ * s := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hbn]
        field_simp
        rw [hd]; ring
      have hmin' := hmin (fun l => c l - lam * γ⁻¹ * c' (Fin.castSucc l))
        (fun l => K'.sub_mem (hc l) (K'.mul_mem (K'.mul_mem hlamK (K'.inv_mem hγK)) (hc' _)))
      rw [e, norm_mul, norm_mul, norm_inv, hlam]
      calc ‖γ‖ = ‖γ‖ * ‖d‖⁻¹ * ‖d‖ := by field_simp [norm_ne_zero_iff.2 hd0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (by positivity)
    have hs : ‖s‖ ≤ ‖s + γ * bn‖ := by
      have : ‖s‖ = ‖(s + γ * bn) + -(γ * bn)‖ := by congr 1; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg, norm_mul, hbn1, mul_one]; exact hγ
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact hγ
    · exact (hb.2 (fun i => c' (Fin.castSucc i)) (fun i => hc' _) i).trans hs

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

def matrixRowSums {ι : Type*} {t : ℕ} (A : Fin t → Fin t → P) (hp : Fin t → ι) (v : ι → P) : Fin t → P :=
  fun i => ∑ k, A i k * v (hp k)

theorem exists_isOrthonormal_extend_inSpan (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {ι : Type*} (v : ι → P) {t : ℕ} (hp : Fin t → ι) (A : Fin t → Fin t → P)
    (hA : ∀ i k, A i k ∈ K') (horth : IsOrthonormal K' (matrixRowSums A hp v)) (y : ι) :
    ∃ (t' : ℕ) (hp' : Fin t' → ι) (A' : Fin t' → Fin t' → P), (∀ i k, A' i k ∈ K') ∧
      IsOrthonormal K' (matrixRowSums A' hp' v) ∧ (∀ l, InSpan K' (matrixRowSums A' hp' v) (matrixRowSums A hp v l)) ∧
      InSpan K' (matrixRowSums A' hp' v) (v y) := by
  set f := matrixRowSums A hp v with hf
  obtain ⟨c, hc, hmin⟩ := exists_best_approximation hK f (v y)
  by_cases hd0 : v y - ∑ l, c l * f l = 0
  · exact ⟨t, hp, A, hA, horth, fun l => inSpan_self f l, c, hc, by rw [← sub_eq_zero]; exact hd0⟩
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖v y - ∑ l, c l * f l‖ (norm_nonneg _)
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  set A' : Fin (t + 1) → Fin (t + 1) → P := Fin.snoc (α := fun _ => Fin (t + 1) → P)
    (fun i => Fin.snoc (α := fun _ => P) (A i) 0)
    (Fin.snoc (α := fun _ => P) (fun k => -(lam⁻¹ * ∑ l, c l * A l k)) lam⁻¹) with hA'
  set hp' : Fin (t + 1) → ι := Fin.snoc (α := fun _ => ι) hp y with hhp'
  have key : matrixRowSums A' hp' v = Fin.snoc (α := fun _ => P) f (lam⁻¹ * (v y - ∑ l, c l * f l)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [matrixRowSums, Fin.snoc_last, hA', hhp', Fin.sum_univ_castSucc, Fin.snoc_castSucc]
      rw [hf]; simp only [matrixRowSums]
      rw [mul_sub, Finset.mul_sum]
      have e : ∑ i, lam⁻¹ * (c i * ∑ k, A i k * v (hp k)) =
          ∑ x, (lam⁻¹ * ∑ l, c l * A l x) * v (hp x) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    · simp only [matrixRowSums, Fin.snoc_castSucc, hA', hhp', Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul,
        add_zero]
      rfl
  have hA'K : ∀ i k, A' i k ∈ K' := by
    intro i k
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [hA', Fin.snoc_last]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]; exact K'.inv_mem hlamK
      · rw [Fin.snoc_castSucc]
        exact K'.neg_mem (K'.mul_mem (K'.inv_mem hlamK) (K'.sum_mem fun l _ => K'.mul_mem (hc l) (hA l k)))
    · simp only [hA', Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]; exact K'.zero_mem
      · rw [Fin.snoc_castSucc]; exact hA i k
  refine ⟨t + 1, hp', A', hA'K, ?_, fun l => ?_, ?_⟩
  · rw [key]; exact isOrthonormal_snoc f horth (v y) c hc hmin hd0 lam hlamK hlam
  · rw [key]
    have := inSpan_self (K' := K') (Fin.snoc (α := fun _ => P) f (lam⁻¹ * (v y - ∑ l, c l * f l)))
      (Fin.castSucc l)
    rwa [Fin.snoc_castSucc] at this
  · rw [key]
    refine ⟨Fin.snoc (α := fun _ => P) c lam, fun l => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [Fin.snoc_last]; exact hlamK
      · rw [Fin.snoc_castSucc]; exact hc i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]; ring

theorem exists_isOrthonormal_inSpan (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {ι : Type*} (v : ι → P) : ∀ (r : ℕ) (h : Fin r → ι),
    ∃ (t : ℕ) (hp : Fin t → ι) (A : Fin t → Fin t → P), (∀ i k, A i k ∈ K') ∧
      IsOrthonormal K' (matrixRowSums A hp v) ∧ ∀ s, InSpan K' (matrixRowSums A hp v) (v (h s)) := by
  intro r
  induction r with
  | zero => intro h; exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩, fun s => s.elim0⟩
  | succ r ih =>
    intro h
    obtain ⟨t, hp, A, hA, ho, hsp⟩ := ih (fun i => h (Fin.castSucc i))
    obtain ⟨t', hp', A', hA', ho', hold, hy⟩ := exists_isOrthonormal_extend_inSpan hK hval v hp A hA ho (h (Fin.last r))
    exact ⟨t', hp', A', hA', ho', fun s => Fin.lastCases hy (fun i => (hsp i).trans hold) s⟩

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end OrthonormalExtension

section FiberRestriction

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeff_restrictToFiber (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFiber (j := j) f) = coeff (Finsupp.mapDomain Subtype.val I) f := rfl

lemma restrictToFiber_mul_of_varsSubset {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    restrictToFiber (j := j) (F * G) = constantCoeff F • restrictToFiber (j := j) G := by
  classical
  ext I
  rw [coeff_restrictToFiber, coeff_smul, coeff_restrictToFiber, coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.mapDomain Subtype.val I)]
  · simp
  · rintro ⟨q1, q2⟩ hq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : coeff q1 F = 0
    · simp [h1]
    exfalso
    have hq1 : q1 = 0 := by
      ext m
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hm
      have hmS := hF q1 h1 m (Finsupp.mem_support_iff.2 hm)
      have hle : q1 m ≤ (Finsupp.mapDomain Subtype.val I) m := by
        rw [← hq]; simp
      have hmem : m ∈ (Finsupp.mapDomain Subtype.val I).support :=
        Finsupp.mem_support_iff.2 (by omega)
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
      exact absurd x.2 (by simp at hmS; omega)
    subst hq1
    simp at hq
    exact hne (by rw [hq])
  · intro h; exfalso; exact h (by simp)
end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · refine Set.Finite.subset (Set.finite_empty) fun I hI => ?_
    simp [hc] at hI; linarith
  · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine (hf (ε / ‖c‖) (by positivity)).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, coeff_smul, norm_mul] at hI ⊢
    rw [div_le_iff₀ hc']; linarith

lemma isRestricted_add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := by
  intro ε hε
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  have := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  have : max ‖coeff I f‖ ‖coeff I g‖ < ε := max_lt h.1 h.2
  linarith

lemma isRestricted_sum_smul {ι : Type*} (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, c i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine Set.Finite.subset Set.finite_empty fun I hI => ?_
    simp at hI; linarith
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (isRestricted_smul _ (hf a)) ih

lemma evalTsum_sum_smul [CompleteSpace P] {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {ι : Type*}
    (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add ha (isRestricted_smul _ (hf b)) (isRestricted_sum_smul s c f hf),
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_smul ha, ih]

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (x : ι → P) (hx : ∀ i, ‖x i‖ < 1) :
    ‖∑ i ∈ s, x i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hx a) ih)
end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end FiberRestriction

section SeriesMapExpansion

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

theorem sum_smul_expansion_eq_zero_of_sum_mul_eq_zero (Y : DescentLevel p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {r : ℕ} (C : Fin r → P) (h : Fin r → Y.S.M) (hC : ∀ s, C s ∈ Y.Kj)
    (h0 : ∑ s, C s * η (h s) = 0) : ∑ s, C s • Y.Hj.ex (h s) = 0 := by
  set xc : Fin r → Y.KKj := fun s => ⟨C s, Y.Kj_le (hC s)⟩
  set xe : Fin r → Y.KKj := fun s => ⟨η (h s), hT2 (h s)⟩
  have w0 : (∑ s, xc s * xe s : Y.KKj) = 0 := Subtype.ext (by push_cast; exact h0)
  have e1 : ∑ s, Y.tayj (xc s) * Y.S.Φ (h s) = 0 := by
    have := congrArg Y.tayj w0
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hT1 (h s) (xe s) rfl]
  have e2 : ∑ s, C s • restrictToFiber (j := j) (Y.S.Φ (h s)) = 0 := by
    have := congrArg (restrictToFiber (j := j)) e1
    have hz : restrictToFiber (j := j) (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = 0 := by ext I; rfl
    rw [hz] at this
    rw [← this]
    ext I
    rw [map_sum, coeff_restrictToFiber, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← coeff_restrictToFiber, restrictToFiber_mul_of_varsSubset (hT3 (xc s) (hC s)), Y.tayj_c, map_smul]
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  have e3 : ∑ s, C s • Ψ (h s) = 0 := by
    ext I
    rw [map_sum, map_zero]
    have := congrArg (coeff (Finsupp.mapDomain e I)) e2
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, hΨ]
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, C s • Y.Hj.ex (h s)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_hull_expansion Y (h s))
  have e4 : subst cc (∑ s, C s • Y.Hj.ex (h s)) = 0 := by
    rw [subst_sum_smul hcc0]; simp_rw [hccΨ]; exact e3
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hGb ?_
  rw [← supNorm_subst_of_isPolydiscAutomorphism hcc hcc0 hGb, e4, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

theorem exists_evalTsum_expansion_eq_evalTsum_seriesMap (Y : DescentLevel p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ < 1) :
    ∃ b₀ : Fin n → P, (∀ m, ‖b₀ m‖ < 1) ∧ (∀ m : Fin j, b₀ (Fin.castLE hj m) = 0) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b₀ (Y.S.Φ h) := by
  have := completeSpace_of_descentLevel Y
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  obtain ⟨G, hG, hG1, -⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_integral_subst_inverse_of_norm_det_eq_one cc (isIntegralZeroConst_of_isPolydiscAutomorphism hcc hcc0) (norm_det_linearPartMatrix_of_isPolydiscAutomorphism hcc)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hGint : ∀ l, IsIntegralSeries (G l) := fun l I => hG.1 l I
  set z' : Fin (n - j) → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum z (G l) with hz'def
  have hz' : ∀ l, ‖z' l‖ < 1 := fun l =>
    lt_of_le_of_lt (norm_evalTsum_le_of_constantCoeff_eq_zero (hG.2 l) (hGint l) hρ0 hρ1.le hρ) hρ1
  have hccint : ∀ l, IsIntegralSeries (cc l) := fun l I => (hcc.1 l).1 I
  have hzz : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum z' (cc l)) = z := by
    funext l
    rw [hz'def, ← evalTsum_subst hG.2 hGint hz ((hcc.1 l).1.hasBoundedCoeffs),
      ← subst_X (R := P) (hasSubst_of_constantCoeff_zero hcc0) l, hG1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  have hg : Function.Injective (Subtype.val ∘ e : Fin (n - j) → Fin n) :=
    Subtype.val_injective.comp e.injective
  refine ⟨Function.extend (Subtype.val ∘ e) z' 0, fun m => ?_, fun m => ?_, fun h => ?_⟩
  · by_cases hm : ∃ x, (Subtype.val ∘ e) x = m
    · obtain ⟨x, rfl⟩ := hm; rw [hg.extend_apply]; exact hz' x
    · rw [Function.extend_apply' _ _ _ hm]; simp
  · rw [Function.extend_apply']
    · rfl
    · rintro ⟨x, hx⟩
      have h1 := (e x).2
      have h2 : ((Subtype.val ∘ e) x : ℕ) = (Fin.castLE hj m : ℕ) := by rw [hx]
      simp at h2; omega
  · rw [evalTsum_extend_zero hg, ← hzz, ← evalTsum_subst hcc0 hccint hz' (hasBoundedCoeffs_hull_expansion Y h), hccΨ]
    congr 1
    ext I
    rw [hΨ, coeff_restrictToFiber, ← Finsupp.mapDomain_comp]
    rfl

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end SeriesMapExpansion

section ExpansionCoefficients

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma exists_mem_coeffField_norm_eq (Y : DescentLevel p η t j hj κ) (r : ℝ) (hr : 0 ≤ r) : ∃ x ∈ Y.Kj, ‖x‖ = r := by
  obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
  refine ⟨x, ?_, hxr⟩
  rw [Y.Kj_eq]
  exact (le_sup_left : Y.T.K' ≤ _) (Y.T.le₁ hx)

lemma expansion_eq_sum_smul_of_eq_sum_mul (Y : DescentLevel p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {q : ℕ} (D : Fin q → P) (hp : Fin q → Y.S.M) (hD : ∀ k, D k ∈ Y.Kj) (h : Y.S.M)
    (heq : η h = ∑ k, D k * η (hp k)) : Y.Hj.ex h = ∑ k, D k • Y.Hj.ex (hp k) := by
  have := sum_smul_expansion_eq_zero_of_sum_mul_eq_zero Y hT1 hT2 hT3 (Fin.cons 1 fun k => -D k) (Fin.cons h hp) (fun s => by
      refine Fin.cases ?_ (fun k => ?_) s
      · simp only [Fin.cons_zero]; exact Y.Kj.one_mem
      · simp only [Fin.cons_succ]; exact Y.Kj.neg_mem (hD k))
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
          Finset.sum_neg_distrib]; rw [heq]; ring)
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, Finset.sum_neg_distrib] at this
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact this)

theorem norm_lt_one_of_norm_sum_mul_evalTsum_sub_lt_one (Y : DescentLevel p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hmov : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), (∀ s, c s ∈ Y.Kj) →
      ‖∑ s, c s * η (h s)‖ ≤ 1 → ‖∑ s, c s * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - η (h s))‖ < 1) :
    ∀ l, ‖z l‖ < 1 := by
  have := completeSpace_of_descentLevel Y
  intro l
  obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Y.Hj.coord l)
  have h0 : ∀ m, ‖(0 : Fin n → P) m‖ < 1 := fun m => by simp
  obtain ⟨r, y, h, hX, -⟩ := isFiniteCombination_finsupp_sum (Q := pointHom Y h0) cf
  rw [hcf] at hX
  obtain ⟨q, hp, A, hA, ho, hsp⟩ := exists_isOrthonormal_inSpan Y.Kj_sph (exists_mem_coeffField_norm_eq Y) (fun h : Y.S.M => η h) r h
  choose B hB hBeq using hsp
  set F : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P := fun i => ∑ k, A i k • Y.Hj.ex (hp k) with hF
  have hFr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i) := fun i => by
    simpa [hF] using isRestricted_sum_smul Finset.univ (A i) (fun k => Y.Hj.ex (hp k)) fun k => Y.Hj.restr _
  have hlift : ∀ s, Y.Hj.ex (h s) = ∑ i, B s i • F i := by
    intro s
    have heq : η (h s) = ∑ k, (∑ i, B s i * A i k) * η (hp k) := by
      rw [hBeq s]; simp only [matrixRowSums, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [expansion_eq_sum_smul_of_eq_sum_mul Y hT1 hT2 hT3 _ hp (fun k => Y.Kj.sum_mem fun i _ => Y.Kj.mul_mem (hB s i) (hA i k))
      (h s) heq]
    simp only [hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  set Yc : Fin q → P := fun i => ∑ s, y s * B s i with hYc
  have hXF : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ i, Yc i • F i := by
    rw [hX]; simp_rw [hlift, Finset.smul_sum, smul_smul, hYc, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hcart : ∀ i, ‖Yc i‖ ≤ 1 := by
    intro i
    have := Y.hull_matrix_compatible q hp (fun a b => ⟨A a b, hA a b⟩)
      (fun yy a => ho.2 (fun b => (yy b : P)) (fun b => (yy b).2) a) Yc i
    refine this.trans (le_of_eq ?_)
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X (E := P) l, hXF]
  have hconst : ∀ i, constantCoeff (F i) = matrixRowSums A hp (fun h : Y.S.M => η h) i := by
    intro i; simp only [hF, map_sum, matrixRowSums]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, Y.Hj.const]
  have e0 : ∑ i, Yc i * matrixRowSums A hp (fun h : Y.S.M => η h) i = 0 := by
    have := congrArg constantCoeff hXF
    rw [constantCoeff_X, map_sum] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, hconst]
  have ez : z l = ∑ i, Yc i * (Desingularization.NonarchimedeanAnalysis.evalTsum z (F i) - matrixRowSums A hp (fun h : Y.S.M => η h) i) := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X z l, hXF, evalTsum_sum_smul hz _ _ _ hFr]
    simp only [mul_sub, Finset.sum_sub_distrib, e0, sub_zero]
  have eF : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (F i) - matrixRowSums A hp (fun h : Y.S.M => η h) i =
      ∑ k, A i k * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (hp k)) - η (hp k)) := by
    intro i
    rw [hF]; simp only
    rw [evalTsum_sum_smul hz _ _ _ fun k => Y.Hj.restr _]
    simp only [matrixRowSums, mul_sub, Finset.sum_sub_distrib]
  rw [ez]
  refine norm_sum_lt_one _ _ fun i => ?_
  rw [eF, norm_mul]
  have := hmov q (A i) hp (hA i) (ho.1 i)
  calc _ ≤ 1 * ‖∑ k, A i k * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (hp k)) - η (hp k))‖ :=
        mul_le_mul_of_nonneg_right (hcart i) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact this

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end ExpansionCoefficients

section IsometryFixingGenerators

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

noncomputable def evalAlgHom (Y : DescentLevel p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    Y.S.M →ₐ[k] P :=
  haveI := completeSpace_of_descentLevel Y
  { toFun := fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hz (Y.Hj.restr x) (Y.Hj.restr y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hz (Y.Hj.restr x) (Y.Hj.restr y)
    commutes' := fun c => by
      simp only [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C z _ }

lemma evalTsum_zero_expansion (Y : DescentLevel p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin (n - j) → P) (Y.Hj.ex h) = η h := by
  rw [evalTsum_zero, Y.Hj.const]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

theorem eq_one_of_isometric_of_fixes_generators (U : FramedSeriesSetting k p η j) (L : Subfield P)
    (hAA : (U.AA : Set P) = closure (Subring.closure ((L : Set P) ∪ Set.range η) : Set P))
    (δ : U.AA ≃+* U.AA) (hiso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖)
    (hfixη : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩) (hfixL : ∀ y : U.AA, (y : P) ∈ L → δ y = y) :
    δ = 1 := by
  have hsubA : ∀ x ∈ Subring.closure ((L : Set P) ∪ Set.range η), x ∈ U.AA := fun x hx => by
    rw [← SetLike.mem_coe, hAA]; exact subset_closure hx
  let Fx : Subring P :=
    { carrier := {x | ∃ hx : x ∈ U.AA, ((δ ⟨x, hx⟩ : U.AA) : P) = x}
      mul_mem' := by
        rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
        refine ⟨U.AA.mul_mem ha hb, ?_⟩
        have := map_mul δ ⟨a, ha⟩ ⟨b, hb⟩
        rw [show (⟨a * b, U.AA.mul_mem ha hb⟩ : U.AA) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, this]
        push_cast; rw [hda, hdb]
      one_mem' := ⟨U.AA.one_mem, by
        rw [show (⟨1, U.AA.one_mem⟩ : U.AA) = 1 from rfl, map_one]; rfl⟩
      add_mem' := by
        rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
        refine ⟨U.AA.add_mem ha hb, ?_⟩
        have := map_add δ ⟨a, ha⟩ ⟨b, hb⟩
        rw [show (⟨a + b, U.AA.add_mem ha hb⟩ : U.AA) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, this]
        push_cast; rw [hda, hdb]
      zero_mem' := ⟨U.AA.zero_mem, by
        rw [show (⟨0, U.AA.zero_mem⟩ : U.AA) = 0 from rfl, map_zero]; rfl⟩
      neg_mem' := by
        rintro a ⟨ha, hda⟩
        refine ⟨U.AA.neg_mem ha, ?_⟩
        have := map_neg δ ⟨a, ha⟩
        rw [show (⟨-a, U.AA.neg_mem ha⟩ : U.AA) = -⟨a, ha⟩ from rfl, this]
        push_cast; rw [hda] }
  have hle : Subring.closure ((L : Set P) ∪ Set.range η) ≤ Fx := by
    rw [Subring.closure_le]
    rintro x (hx | ⟨g, rfl⟩)
    · have hxA := hsubA x (Subring.subset_closure (Or.inl hx))
      exact ⟨hxA, by rw [hfixL ⟨x, hxA⟩ hx]⟩
    · exact ⟨U.hL g, by rw [hfixη g]⟩
  have key : ∀ y : U.AA, δ y = y := by
    intro y
    apply Subtype.ext
    by_contra hne
    have hd : 0 < ‖(δ y : P) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hy : (y : P) ∈ closure (Subring.closure ((L : Set P) ∪ Set.range η) : Set P) := by
      rw [← hAA]; exact y.2
    obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.1 hy _ hd
    obtain ⟨hbA, hδb⟩ := hle hb
    have e1 : ‖(δ y : P) - (δ ⟨b, hbA⟩ : P)‖ = ‖(y : P) - b‖ := by
      have := hiso (y - ⟨b, hbA⟩)
      rw [map_sub] at this; push_cast at this; exact this
    have e2 : (δ y : P) - y = ((δ y : P) - (δ ⟨b, hbA⟩ : P)) + (b - y) := by rw [hδb]; ring
    have : ‖(δ y : P) - y‖ ≤ max ‖(y : P) - b‖ ‖b - (y : P)‖ := by
      rw [e2, ← e1]; exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev b, max_self] at this
    rw [dist_eq_norm] at hyb
    linarith
  ext y
  simp [key]

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end IsometryFixingGenerators

end IsometryFixingGenerators

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

theorem deckGroupActionClassifiesBlock_of_taylorProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPt : IsometriesPermuteFibersOfSeparatingBasis k p) (hTay : TaylorProperties k p .top) (hTop : WholeLevelProperties k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    DeckGroupActionClassifiesBlock k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hFr hsj Y hsF heF hkap _ hD0 hD F U hU D hDC
  have hP : IsometriesPermuteFibers Y.S hj := hPt K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  obtain ⟨hT1, hT2, hT3⟩ := hTay K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hKj, -, -⟩ := hTop K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  have hFrom := hU.some
  have hK : U.K' = Y.T.K' := hFrom.K'
  have hAA : (U.AA : Set P) = closure (Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) : Set P) :=
    hFrom.AA
  have hcomp := completeSpace_of_descentLevel Y
  have hgdelta : ∀ (δ' : U.AA ≃+* U.AA) (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsTaylorExpansionOfDeck Y U δ' δ₁ → δ' ∈ D.Γ →
      ∀ (b : Fin n → P) (hb : ∀ m, ‖b m‖ < 1), (∀ m, b (Fin.castLE hj m) = constantCoeff (δ₁ m)) →
      ∃ g : P ≃+* P, (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧
        (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) ∧ (∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)) ∧
        ∀ c : U.AA, (c : P) ∈ U.K' → g c = δ' c := by
    intro δ' δ₁ hC hδ' b hb hbc
    obtain ⟨g, hg, hgx⟩ := exists_ringEquiv_eq_evalTsum_taylorCompleted hL Y hb
    refine ⟨g, hg, map_eq_evalTsum_seriesMap Y hT1 hT2 g b hgx, hgx, fun c hc => ?_⟩
    have hcK : (c : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← hK]; exact hc)
    rw [show (c : P) = ((⟨c, hcK⟩ : Y.KKj) : P) from rfl, hgx]
    exact evalTsum_taylorCompleted_eq_of_isTaylorExpansionOfDeck Y U hK hKj hT3 δ' δ₁ hC (fun c hc => (D.base δ' hδ' c hc).1) b hbc c hc _ rfl
  have hGammaRealized : ∀ δ ∈ D.Γ, ∃ (z : Fin (n - j) → P) (b : Fin n → P) (g : P ≃+* P),
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ m, ‖b m‖ < 1) ∧ (∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) ∧
      (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧ (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) ∧
      (∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)) ∧ ∀ c : U.AA, (c : P) ∈ U.K' → g c = δ⁻¹ c := by
    intro δ hδ
    obtain ⟨δ₁, hdeck, hC, -⟩ := hDC.1 δ⁻¹ (D.Γ.inv_mem hδ)
    have hsame := hD.same δ₁ hdeck 0 (fun m => by simp)
    have e0 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ₁ m)) = fun m => constantCoeff (δ₁ m) :=
      funext fun m => Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_zero _
    rw [e0] at hsame
    have ha := hsame.1.2.1
    obtain ⟨z, hz, hzQ⟩ := exists_evalTsum_expansion_eq_of_sameBlock Y hsame
    obtain ⟨g, hg, hgη, hgx, hgK⟩ := hgdelta δ⁻¹ δ₁ hC (D.Γ.inv_mem hδ) _ (norm_extend_zero_lt_one hj ha)
      (fun m => extend_zero_castLE hj _ m)
    exact ⟨z, _, g, hz, norm_extend_zero_lt_one hj ha, hzQ, hg, hgη, hgx, hgK⟩
  have mov2 : ∀ δ ∈ D.Γ, ∀ (z : Fin (n - j) → P) (b : Fin n → P) (g : P ≃+* P),
      (∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) → (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) →
      (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) → (∀ c : U.AA, (c : P) ∈ U.K' → g c = δ⁻¹ c) →
      ResiduePointMovedBy U Y.Hj δ 0 z := by
    intro δ hδ z b g hzQ hg hgη hgK
    refine residuePointMovedBy_of_ringEquiv U Y.Hj δ z g hg (fun h => (hgη h).trans (hzQ h).symm) (fun c hc => ?_)
      (D.iso δ hδ) (D.fixes_embedding δ hδ)
    rw [hgK _ (D.base δ hδ c hc).1]
    exact congrArg Subtype.val (δ.symm_apply_apply c)
  refine ⟨fun z hz hnear => ?_, fun δ hδ => ?_, fun δ hδ h00 => ?_⟩
  · obtain ⟨b, hb, hQ⟩ := hP.2.2 (Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalAlgHom Y hz) hnear
    have hQ' : ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := hQ
    have hsame := sameBlock_of_evalTsum_eq Y hP hz hb hQ'
    obtain ⟨δ₁, ⟨hdeck, hδa⟩, -⟩ := hD.ex 0 _ hsame
    obtain ⟨δ, hδΓ, hC, -⟩ := hDC.2 δ₁ hdeck
    obtain ⟨g, hg, hgη, -, hgK⟩ := hgdelta δ δ₁ hC hδΓ b hb (fun m => by
      rw [show b (Fin.castLE hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ₁ m) from congrFun hδa m, Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_zero])
    refine ⟨δ⁻¹, D.Γ.inv_mem hδΓ, residuePointMovedBy_of_ringEquiv U Y.Hj δ⁻¹ z g hg (fun h => (hgη h).trans (hQ' h).symm)
      (fun c hc => ?_) (D.iso _ (D.Γ.inv_mem hδΓ)) (D.fixes_embedding _ (D.Γ.inv_mem hδΓ))⟩
    rw [hgK _ (D.base δ⁻¹ (D.Γ.inv_mem hδΓ) c hc).1]
    exact congrArg Subtype.val (δ.apply_symm_apply c)
  · obtain ⟨z, b, g, hz, hb, hzQ, hg, hgη, -, hgK⟩ := hGammaRealized δ hδ
    refine ⟨z, hz, ?_, mov2 δ hδ z b g hzQ hg hgη hgK⟩
    have e : (fun h : Y.S.M => Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)) = fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := funext hzQ
    rw [e]; exact distLtOne_evalTsum_seriesMap Y hb
  · obtain ⟨z, b, g, hz, hb, hzQ, hg, hgη, hgx, hgK⟩ := hGammaRealized δ hδ
    have hmz := mov2 δ hδ z b g hzQ hg hgη hgK
    have hmov : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), (∀ s, c s ∈ Y.Kj) →
        ‖∑ s, c s * η (h s)‖ ≤ 1 → ‖∑ s, c s * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - η (h s))‖ < 1 := by
      intro r c h hc hle
      have hcA : ∀ s, c s ∈ U.AA := fun s => by
        rw [← SetLike.mem_coe, hAA]
        exact subset_closure (Subring.subset_closure (Or.inl (by rw [← hKj]; exact hc s)))
      set cc : Fin r → U.AA := fun s => ⟨c s, hcA s⟩
      have hcK : ∀ s, (cc s : P) ∈ U.K' := fun s => by rw [hK, ← hKj]; exact hc s
      have m1 := hmz r cc h hcK hle
      have m2 := h00 r cc h hcK hle
      simp only [evalTsum_zero_expansion] at m1 m2
      have e : ∑ s, c s * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - η (h s)) =
          (∑ s, (cc s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - ∑ s, (δ (cc s) : P) * η (h s)) -
          (∑ s, (cc s : P) * η (h s) - ∑ s, (δ (cc s) : P) * η (h s)) := by
        simp only [cc, mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      have := IsUltrametricDist.norm_add_le_max
        (∑ s, (cc s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - ∑ s, (δ (cc s) : P) * η (h s))
        (-(∑ s, (cc s : P) * η (h s) - ∑ s, (δ (cc s) : P) * η (h s)))
      rw [norm_neg, ← sub_eq_add_neg] at this
      exact lt_of_le_of_lt this (max_lt m1 m2)
    have hzs := norm_lt_one_of_norm_sum_mul_evalTsum_sub_lt_one Y hT1 hT2 hT3 hz hmov
    obtain ⟨b₀, hb₀, hb₀0, hb₀Q⟩ := exists_evalTsum_expansion_eq_evalTsum_seriesMap Y hzs
    have hbb : b = b₀ := hP.2.1 b b₀ hb hb₀ fun h => (hzQ h).symm.trans (hb₀Q h)
    have hfixK : ∀ c : U.AA, (c : P) ∈ Y.T.K' → δ c = c := by
      intro c hc'
      have hc : (c : P) ∈ U.K' := by rw [hK]; exact hc'
      have hcKj : (c : P) ∈ Y.Kj := by rw [hKj]; exact hc'
      have hcK : (c : P) ∈ Y.KKj := Y.Kj_le hcKj
      have e1 : g c = c := by
        rw [show (c : P) = ((⟨c, hcK⟩ : Y.KKj) : P) from rfl, hgx,
          evalTsum_eq_fiberCoeff_of_varsSubset hj b (hT3 ⟨c, hcK⟩ hcKj)]
        have : (fun m => b (Fin.castLE hj m)) = 0 := funext fun m => by rw [hbb, hb₀0]; rfl
        rw [this, Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_zero, constantCoeff_fiberCoeff, Y.tayj_c]
      have e2 : δ⁻¹ c = c := Subtype.ext ((hgK c hc).symm.trans e1)
      calc δ c = δ (δ⁻¹ c) := by rw [e2]
        _ = c := by simp
    exact eq_one_of_isometric_of_fixes_generators U Y.T.K' hAA δ (D.iso δ hδ) (D.fixes_embedding δ hδ) hfixK

end Desingularization.LogResolution.AnalyticFrames
