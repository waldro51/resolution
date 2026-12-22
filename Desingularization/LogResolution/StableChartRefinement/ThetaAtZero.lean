module

public import Desingularization.LogResolution.StableChartRefinement.KaehlerDifferentialCoords
public import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Desingularization.LogResolution.StableChartRefinement.DominantConstantTerm
public import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage

@[expose] public section

section NullSeriesValue

open Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e : ℕ}

instance (priority := 50) instNonarchimedeanRing : NonarchimedeanRing Ω :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

def monomialValue (σ : Fin e → Ω) (d : Fin e →₀ ℕ) : Ω := ∏ i, σ i ^ d i

theorem monomialValue_zero (σ : Fin e → Ω) : monomialValue σ 0 = 1 := by simp [monomialValue]

theorem monomialValue_add (σ : Fin e → Ω) (d d' : Fin e →₀ ℕ) : monomialValue σ (d + d') = monomialValue σ d * monomialValue σ d' := by
  simp only [monomialValue, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

def IsNullSeriesValue (T : Subring Ω) (σ : Fin e → Ω) (y c₀ : Ω) : Prop :=
  ∃ c : (Fin e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ T) ∧ c 0 = c₀ ∧
    HasSum (fun d => c d * monomialValue σ d) y

variable {T : Subring Ω} {σ : Fin e → Ω}

theorem isNullSeriesValue_of_mem {c : Ω} (hc : c ∈ T) : IsNullSeriesValue T σ c c := by
  classical
  refine ⟨fun d => if d = 0 then c else 0, ?_, fun d => ?_, by simp, ?_⟩
  · apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton (0 : Fin e →₀ ℕ)).subset fun d hd => ?_)
    by_contra h
    exact hd (by simp [show d ≠ 0 from h])
  · show (if d = 0 then c else 0) ∈ T
    split_ifs
    · exact hc
    · exact T.zero_mem
  · have := hasSum_single (f := fun d : Fin e →₀ ℕ => (if d = 0 then c else 0) * monomialValue σ d) 0
      (fun d hd => by simp [hd])
    simpa [monomialValue_zero] using this

theorem isNullSeriesValue_add {y₁ y₂ c₁ c₂ : Ω} (h₁ : IsNullSeriesValue T σ y₁ c₁) (h₂ : IsNullSeriesValue T σ y₂ c₂) :
    IsNullSeriesValue T σ (y₁ + y₂) (c₁ + c₂) := by
  obtain ⟨a, ha, haT, ha0, has⟩ := h₁
  obtain ⟨b, hb, hbT, hb0, hbs⟩ := h₂
  refine ⟨fun d => a d + b d, by simpa using ha.add hb, fun d => T.add_mem (haT d) (hbT d),
    by simp [ha0, hb0], ?_⟩
  simpa [add_mul] using has.add hbs

theorem isNullSeriesValue_neg {y c : Ω} (h : IsNullSeriesValue T σ y c) : IsNullSeriesValue T σ (-y) (-c) := by
  obtain ⟨a, ha, haT, ha0, has⟩ := h
  refine ⟨fun d => -a d, by simpa using ha.neg, fun d => T.neg_mem (haT d), by simp [ha0], ?_⟩
  simpa [neg_mul] using has.neg

end Desingularization.LogResolution.PushedBall.DerivationExtension

end NullSeriesValue

section NullSeriesValueAlgebra

open Filter Topology Finset
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e : ℕ}
variable {T : Subring Ω} {σ : Fin e → Ω}

theorem tendsto_sum_antidiagonal_mul_zero {a b : (Fin e →₀ ℕ) → Ω} (ha : Tendsto a cofinite (𝓝 0)) (hb : Tendsto b cofinite (𝓝 0)) :
    Tendsto (fun n => ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2) cofinite (𝓝 0) := by
  have hh := tendsto_mul_cofinite_nhds_zero ha hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ∀ᶠ x : (Fin e →₀ ℕ) × (Fin e →₀ ℕ) in cofinite, ‖a x.1 * b x.2‖ < ε / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hh).eventually (gt_mem_nhds (half_pos hε))
  have hS := Filter.eventually_cofinite.1 h2
  refine Filter.eventually_cofinite.2 ((hS.image fun x => x.1 + x.2).subset fun n hn => ?_)
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hn
  by_contra hne
  have hall : ∀ kl ∈ antidiagonal n, ‖a kl.1 * b kl.2‖ ≤ ε / 2 := by
    intro kl hkl
    by_contra hbad
    push Not at hbad
    apply hne
    refine ⟨kl, ?_, mem_antidiagonal.1 hkl⟩
    simp only [Set.mem_ofPred_eq, not_lt]
    exact hbad.le
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le hall
  linarith

theorem isNullSeriesValue_mul {y₁ y₂ c₁ c₂ : Ω} (h₁ : IsNullSeriesValue T σ y₁ c₁) (h₂ : IsNullSeriesValue T σ y₂ c₂) :
    IsNullSeriesValue T σ (y₁ * y₂) (c₁ * c₂) := by
  obtain ⟨a, ha, haT, ha0, has⟩ := h₁
  obtain ⟨b, hb, hbT, hb0, hbs⟩ := h₂
  refine ⟨fun n => ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2, tendsto_sum_antidiagonal_mul_zero ha hb,
    fun n => T.sum_mem fun kl _ => T.mul_mem (haT _) (hbT _), ?_, ?_⟩
  · simp [Finsupp.antidiagonal_zero, ha0, hb0]
  · set f := fun d => a d * monomialValue σ d
    set g := fun d => b d * monomialValue σ d
    have hfg : Summable fun x : (Fin e →₀ ℕ) × (Fin e →₀ ℕ) => f x.1 * g x.2 :=
      has.summable.mul_of_nonarchimedean hbs.summable
    have hs := summable_sum_mul_antidiagonal_of_summable_mul hfg
    have ht := has.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hbs.summable hfg
    rw [has.tsum_eq, hbs.tsum_eq] at ht
    have heq : (fun n => ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) =
        fun n => (∑ kl ∈ antidiagonal n, a kl.1 * b kl.2) * monomialValue σ n := by
      funext n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [← mem_antidiagonal.1 hkl, monomialValue_add]
      simp only [f, g]; ring
    rw [heq] at hs ht
    rw [ht]
    exact hs.hasSum

theorem isNullSeriesValue_sum {ι : Type*} (s : Finset ι) (y c : ι → Ω) (h : ∀ i ∈ s, IsNullSeriesValue T σ (y i) (c i)) :
    IsNullSeriesValue T σ (∑ i ∈ s, y i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNullSeriesValue_of_mem (σ := σ) T.zero_mem
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact isNullSeriesValue_add (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem isNullSeriesValue_prod {ι : Type*} (s : Finset ι) (y c : ι → Ω) (h : ∀ i ∈ s, IsNullSeriesValue T σ (y i) (c i)) :
    IsNullSeriesValue T σ (∏ i ∈ s, y i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNullSeriesValue_of_mem (σ := σ) T.one_mem
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact isNullSeriesValue_mul (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem isNullSeriesValue_det {n : Type*} [Fintype n] [DecidableEq n] (A C : Matrix n n Ω)
    (h : ∀ i j, IsNullSeriesValue T σ (A i j) (C i j)) : IsNullSeriesValue T σ A.det C.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine isNullSeriesValue_sum _ _ _ fun π _ => ?_
  have hp := isNullSeriesValue_prod (T := T) (σ := σ) Finset.univ (fun i => A (π i) i) (fun i => C (π i) i)
    fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · rw [hs, one_smul, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul]; exact isNullSeriesValue_neg hp

theorem norm_le_norm_of_isNullSeriesValue (hGs : RestrictedPowerSeriesGaussNorm.{u}) [CompleteSpace Ω] (S : Subfield Ω) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hGO : IsGaussTupleOver (S : Set Ω) σ r) (hσ : ∀ i, ‖σ i‖ ≤ r) {y c₀ : Ω}
    (h : IsNullSeriesValue S.topologicalClosure.toSubring σ y c₀) : ‖c₀‖ ≤ ‖y‖ := by
  obtain ⟨c, hc, hcT, hc0, hs⟩ := h
  obtain ⟨d₀, hd₀, hmax⟩ := hGs Ω S e σ r hr0 hr1 hGO hσ c hc (fun d => hcT d)
  have hy : ∑' d, c d * ∏ i, σ i ^ d i = y := hs.tsum_eq
  have := hmax 0
  rw [← hd₀, hy, hc0] at this
  simpa using this

end Desingularization.LogResolution.PushedBall.DerivationExtension

end NullSeriesValueAlgebra

section ScaledParameter

open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def scaledParameter (Y : PushedValuation X) : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

noncomputable def radius (Y : PushedValuation X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊

theorem isGaussTuple_gaussVariable_append_scaledParams (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, PushedFamilies.append_one_one]
    exact this
  have h5 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_of_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  exact LogNormalizer.isGaussTuple_mono le_sup_left h5

theorem nnnorm_gaussVariable (Y : PushedValuation X) : ‖Y.u‖₊ = Y.ru := (PushedFamilies.nnnorm_gaussVariable_scaledParams_familyParams Y).1

theorem nnnorm_fourthScale_lt_gaussRadius (Y : PushedValuation X) : ‖((X.ν₄ : K) : Ω)‖₊ < Y.ru := by
  by_contra hcon
  push Not at hcon
  have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
  exact absurd (lt_of_lt_of_le Y.ru_gt (this.trans X.ν_le.2.2)) (lt_irrefl _)

theorem radius_pos (Y : PushedValuation X) : 0 < radius Y := mul_pos (inv_pos.2 Y.ru_pos) (nnnorm_pos.2 (PushedPoint.fourthScale_ne_zero X))

theorem radius_le_one (Y : PushedValuation X) : radius Y ≤ 1 := by
  unfold radius
  rw [inv_mul_le_iff₀ Y.ru_pos, mul_one]
  exact (nnnorm_fourthScale_lt_gaussRadius Y).le

theorem isGaussTuple_scaledParameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) K.val (scaledParameter Y) (fun _ => radius Y) := by
  have h1 := isGaussTuple_of_append (isGaussTuple_gaussVariable_append_scaledParams Y)
  have hu : Y.u ∈ K ⊔ adjoin k (range ![Y.u]) := apply_mem_sup_adjoin_range K ![Y.u] 0
  have h2 := PushedFamilies.ThetaPush.isGaussTuple_mul h1 (fun _ => (⟨Y.u, hu⟩ : (K ⊔ adjoin k (range ![Y.u]) : IntermediateField k Ω))⁻¹)
  have h3 := LogNormalizer.isGaussTuple_mono le_sup_left h2
  have h4 := PushedFamilies.ThetaPush.isGaussTuple_mul h3 (fun _ => (X.ν₄ : K))
  convert h4 using 1
  · funext i; simp [scaledParameter, div_eq_mul_inv]; ring
  · funext i; simp [radius, nnnorm_gaussVariable Y]

theorem norm_scaledParameter (Y : PushedValuation X) (i : Fin X.e) : ‖scaledParameter Y i‖ = radius Y := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_scaledParameter Y)).1 i

theorem norm_scaledParameter_le_one (Y : PushedValuation X) (i : Fin X.e) : ‖scaledParameter Y i‖ ≤ 1 := by
  rw [norm_scaledParameter]; exact_mod_cast radius_le_one Y

end Desingularization.LogResolution.PushedBall.DerivationExtension

end ScaledParameter

section ThetaAtZero

open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem exists_hasSum_fourthPointMap_expansion (hT : PresentedFunctionTateExpansion.{u}) (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ closure (K : Set Ω)) ∧
      c 0 = X.Θ.act K.val 0 (b : K) ∧ ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) b) := by
  have hf := X.h₄.hf b (PushedPoint.liftToFinerChart X b) rfl
  rw [PushedPoint.maximalIdealMvPolynomial_eq_map] at hf
  obtain ⟨c, hc1, hc2⟩ := hT (centerSubring X.C₄) (groundIn X.Θ.gr (centerSubring X.C₄)) (PushedPoint.maximalIdeal X.C₄) Ω X.e
    (fun π => X.T₄ π b) (MvPolynomial.C (PushedPoint.liftToFinerChart X b)) hf
  obtain ⟨-, ht, hs⟩ := hc2 _ (PushedPoint.isAdmissible_restrictPoint X.C₄)
  refine ⟨c (restrictPoint K.val (centerSubring X.C₄)), ht, fun d => ?_, ?_, fun σ hσ => hs σ hσ⟩
  · exact PushedFamilies.apply_mem_of_isClosed_subfield (hc1 d) K.toSubfield.topologicalClosure
      (Subfield.isClosed_topologicalClosure _) _ (PushedPoint.isAdmissible_restrictPoint X.C₄)
      (fun z => Subfield.le_topologicalClosure _ (z : K).2)
  · have h0 := hs 0 (fun i => by simp)
    have h1 := PushedPoint.hasSum_eval_zero (c (restrictPoint K.val (centerSubring X.C₄)))
    rw [h1.unique h0]
    exact RingHom.congr_fun (PushedPoint.fourthPointMap_evalPoint_zero X) b

noncomputable abbrev thetaAtZero (X : ChartTower p K a FF ℓA) : K →ₐ[k] Ω := X.Θ.act K.val 0

theorem thetaAtZero_mem_closure (hT : PresentedFunctionTateExpansion.{u}) (X : ChartTower p K a FF ℓA) (f : K) : thetaAtZero X f ∈ closure (K : Set Ω) := by
  obtain ⟨κ0, B, hB, hR⟩ := X.C₃.aff
  obtain ⟨g, hg, h, hh, hfgh⟩ := (hB.2.2 f).1 f.2
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hR]; exact ⟨z, hz, 1, B.one_mem, by simp, by simp⟩
  have hBK : ∀ z ∈ B, z ∈ K := fun z hz => (hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, by simp⟩
  have key : ∀ z (hz : z ∈ B), thetaAtZero X ⟨z, hBK z hz⟩ ∈ closure (K : Set Ω) := by
    intro z hz
    obtain ⟨c, -, hc, hc0, -⟩ := exists_hasSum_fourthPointMap_expansion hT X ⟨⟨z, hBK z hz⟩, hBR z hz⟩
    rw [← hc0]; exact hc 0
  have e : f = (⟨g, hBK g hg⟩ : K) / ⟨h, hBK h hh⟩ := Subtype.ext hfgh
  rw [e, map_div₀]
  exact K.toSubfield.topologicalClosure.div_mem (key g hg) (key h hh)

theorem norm_embedding_eq_of_isMonomial {X : ChartTower p K a FF ℓA} (Y : PushedValuation X) (b : centerSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω))
    (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f‖ = ‖((b : K) : Ω)‖ := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  obtain ⟨y, hy, hTu⟩ := X.h₄.unit b ⟨b, hb4⟩ rfl hb
  have hadm := PushedPoint.isAdmissible_evalPoint X.C₄ (norm_scaledParameter_le_one Y)
  rw [Y.Q_eq b f hf, show (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) = scaledParameter Y from rfl,
    hTu _ hadm, norm_mul]
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h1
  have hy1 : ‖y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (scaledParameter Y))‖ = 1 := by
    have h2 := PushedPoint.norm_eq_of_norm_sub_lt (a := y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (scaledParameter Y))) (b := (1 : Ω))
      (by rwa [norm_one])
    rwa [norm_one] at h2
  rw [hy1, mul_one]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end Desingularization.LogResolution.PushedBall.DerivationExtension

end ThetaAtZero
