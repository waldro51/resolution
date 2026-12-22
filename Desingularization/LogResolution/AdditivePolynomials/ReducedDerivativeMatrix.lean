module

public import Desingularization.LogResolution.AdditivePolynomials.ConstantsSubring
public import Desingularization.CompleteValuedFields.RingOfIntegersResidue

@[expose] public section

section DerivativeMatrix

section ConstantsProjection

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma exists_pow_char_pow_eq_of_isPerfectWithFullValueGroup {P₀ : Subfield P} (h : IsPerfectWithFullValueGroup p P₀) : ∀ e : ℕ, ∀ z ∈ P₀, ∃ w ∈ P₀, w ^ p ^ e = z := by
  intro e
  induction e with
  | zero => intro z hz; exact ⟨z, hz, by simp⟩
  | succ e ih =>
    intro z hz
    obtain ⟨w, hw, rfl⟩ := ih z hz
    obtain ⟨v, hv, rfl⟩ := h.1 w hw
    exact ⟨v, hv, by rw [← pow_mul, pow_succ', mul_comm]⟩

lemma mem_adjoinRangeClosure_of_mem_perfectSubfield {z : P} (hz : z ∈ U.P₀) : z ∈ U.AA := U.aff.2.2.1 (U.le₁ hz)

lemma coeff_flow_eq_zero_of_mem_perfectSubfield (z : U.AA) (hz : (z : P) ∈ U.P₀) (n : ℕ) (hn : 0 < n) : PowerSeries.coeff n (B.ψ z) = 0 := by
  obtain ⟨w, hw, hwz⟩ := exists_pow_char_pow_eq_of_isPerfectWithFullValueGroup U.scal n _ hz
  have : z = (⟨w, mem_adjoinRangeClosure_of_mem_perfectSubfield hw⟩ : U.AA) ^ p ^ n := Subtype.ext (by simp [hwz])
  rw [this, map_pow]
  exact coeff_pow_char_pow_eq_zero _ n n hn (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

noncomputable def constantsProjection (N : ℕ) (y : U.AA) : U.AA :=
  ∑ n ∈ Finset.range (p ^ N), hasseDerivative B n y * (-B.b) ^ n

lemma coe_constantsProjection (N : ℕ) (y : U.AA) :
    (constantsProjection B N y : P) = ∑ n ∈ Finset.range (p ^ N), PowerSeries.coeff n (B.ψ y) * (-(B.b : P)) ^ n := by
  simp [constantsProjection]

lemma isConstantUpTo_constantsProjection (N : ℕ) (y : U.AA) : IsConstantUpTo B N (constantsProjection B N y) := by
  classical
  intro r hr0 hrq
  set a : ℕ → P := fun k => PowerSeries.coeff k (B.ψ y)
  set β : Polynomial P := -(Polynomial.C (B.b : P) + Polynomial.X)
  set cβ : ℕ → ℕ → P := fun n i => (β ^ n).coeff i
  have hpsib : B.ψ (-B.b) = ((β : Polynomial P) : PowerSeries P) := by
    rw [map_neg, B.b_mov]; simp [β]
  have hterm : ∀ n, PowerSeries.coeff r (B.ψ (hasseDerivative B n y * (-B.b) ^ n)) =
      ∑ l ∈ Finset.range (r + 1), ((n + l).choose n : P) * a (n + l) * cβ n (r - ((n + l) - n)) := by
    intro n
    rw [map_mul, map_pow, hpsib, ← Polynomial.coe_pow, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_flow_hasseDerivative, Polynomial.coeff_coe, Nat.add_sub_cancel_left, add_comm l n,
      Nat.choose_symm_add]
  have hre : ∀ n ∈ Finset.range (p ^ N), ∀ f : ℕ → P, ∑ l ∈ Finset.range (r + 1), f (n + l) =
      ∑ k ∈ Finset.range ((p ^ N) + r), if n ≤ k ∧ k - n ≤ r then f k else 0 := by
    intro n hn f
    rw [← Finset.sum_filter]
    have : (Finset.range ((p ^ N) + r)).filter (fun k => n ≤ k ∧ k - n ≤ r) =
        (Finset.range (r + 1)).map (addLeftEmbedding n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
      have := Finset.mem_range.1 hn
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨k - n, by omega, by omega⟩
      · rintro ⟨l, hl, rfl⟩; omega
    rw [this, Finset.sum_map]; rfl
  have hT : ∀ k, ∑ n ∈ (Finset.range (p ^ N)).filter (· ≤ k),
      ((k.choose n : ℕ) : P) * (Polynomial.X ^ (k - n) * β ^ n).coeff r = 0 := by
    intro k
    have h := congrArg (fun F : Polynomial P => F.coeff r) (sum_filter_range_choose_mul_X_pow_mul_neg_add_pow p N (B.b : P) k)
    simp only [Polynomial.finsetSum_coeff, mul_assoc, Polynomial.coeff_C_mul] at h
    rw [h, mul_comm, Polynomial.coeff_C_mul_X_pow]
    rw [if_neg]
    intro he
    rcases Nat.eq_zero_or_pos (k / (p ^ N)) with h0 | h0
    · rw [h0, mul_zero] at he; omega
    · have : (p ^ N) ≤ (p ^ N) * (k / (p ^ N)) := Nat.le_mul_of_pos_right (p ^ N) h0
      omega
  rw [constantsProjection, map_sum, map_sum, Finset.sum_congr rfl fun n _ => hterm n]
  have hre' : ∑ n ∈ Finset.range (p ^ N), ∑ l ∈ Finset.range (r + 1),
      ((n + l).choose n : P) * a (n + l) * cβ n (r - ((n + l) - n)) =
      ∑ n ∈ Finset.range (p ^ N), ∑ k ∈ Finset.range (p ^ N + r),
        if n ≤ k ∧ k - n ≤ r then ((k.choose n : ℕ) : P) * a k * cβ n (r - (k - n)) else 0 :=
    Finset.sum_congr rfl fun n hn => hre n hn (fun k => ((k.choose n : ℕ) : P) * a k * cβ n (r - (k - n)))
  rw [hre', Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := hT k
  rw [Finset.sum_filter] at hk
  refine Eq.trans ?_ ((congrArg (a k * ·) hk).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h1 : n ≤ k
  · by_cases h2 : k - n ≤ r
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; simp only [cβ]; ring
    · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]

lemma constantsProjection_mem_constantsSubring (N : ℕ) (y : U.AA) : (constantsProjection B N y : P) ∈ constantsSubring B N := (coe_mem_constantsSubring_iff B).2 (isConstantUpTo_constantsProjection B N y)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end ConstantsProjection

section ConstantsApproximation

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

lemma exists_common_bound_lt_one {ι : Type*} [Finite ι] (f : ι → ℝ) (h : ∀ i, f i < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, f i ≤ c := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨max 0 (f i₀), le_max_left _ _, max_lt one_pos (h i₀),
      fun i => (hi₀ i (Finset.mem_univ _)).trans (le_max_right _ _)⟩
  · exact ⟨0, le_rfl, one_pos, fun i => absurd ⟨i⟩ hne⟩

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma mem_adjoinRangeClosure_of_mem_coeffField {z : P} (hz : z ∈ U.K') : z ∈ U.AA := U.aff.2.2.1 hz

def ofSubfield (g : U.K') : U.AA := ⟨g, mem_adjoinRangeClosure_of_mem_coeffField g.2⟩

lemma norm_coeff_flow_ofSubfield_lt_one (g : U.K') (hg : ‖(g : P)‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff n (B.ψ (ofSubfield g))‖ < 1 := by
  by_cases h0 : (ofSubfield g : U.AA) = 0
  · rw [h0, coeff_flow_zero, norm_zero]; exact one_pos
  · exact lt_of_lt_of_le ((B.base (ofSubfield g) g.2 n hn).2 h0) hg

lemma norm_constantsProjection_ofSubfield_sub_lt_one (N : ℕ) (g : U.K') (hg : ‖(g : P)‖ ≤ 1) : ‖(constantsProjection B N (ofSubfield g) : P) - g‖ < 1 := by
  have hq : p ^ N = (p ^ N - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm
  rw [coe_constantsProjection, hq, Finset.sum_range_succ', B.zero, pow_zero, mul_one]
  rw [show ((ofSubfield g : U.AA) : P) = (g : P) from rfl, add_sub_cancel_right]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun n _ => ?_
  rw [norm_mul, norm_pow, norm_neg]
  calc ‖PowerSeries.coeff (n + 1) (B.ψ (ofSubfield g))‖ * ‖(B.b : P)‖ ^ (n + 1)
      ≤ ‖PowerSeries.coeff (n + 1) (B.ψ (ofSubfield g))‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) B.b_le) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact norm_coeff_flow_ofSubfield_lt_one B g hg _ n.succ_pos

lemma closure_baseCoords_union_pow_eq_top (e : ℕ) :
    Subring.closure (Set.range U.u ∪ Set.range fun a : U.K' => a ^ p ^ e) = ⊤ := by
  induction e with
  | zero =>
    refine eq_top_iff.2 fun a _ => Subring.subset_closure (Or.inr ⟨a, by simp⟩)
  | succ e ih =>
    refine eq_top_iff.2 (ih ▸ (Subring.closure_le.2 ?_))
    rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
    · exact Subring.subset_closure (Or.inl ⟨m, rfl⟩)
    · obtain ⟨c, hc⟩ := U.opb.1 a
      show a ^ p ^ e ∈ Subring.closure _
      rw [hc, sum_pow_char_pow]
      have hu : ∀ m, U.u m ∈ Subring.closure (Set.range U.u ∪ Set.range fun a : U.K' => a ^ p ^ (e + 1)) :=
        fun m => Subring.subset_closure (Or.inl ⟨m, rfl⟩)
      refine sum_mem fun I _ => ?_
      rw [mul_pow]
      refine mul_mem (pow_mem (prod_mem fun m _ => pow_mem (hu m) _) _) ?_
      rw [← pow_mul, ← pow_succ']
      exact Subring.subset_closure (Or.inr ⟨c I, rfl⟩)

lemma exists_ringHom_mem_constantsSubring_norm_sub_le (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) (N : ℕ) :
    ∃ ι : U.K' →+* P, (∀ g, ι g ∈ constantsSubring B N) ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ g : U.K', ‖ι g - g‖ ≤ c * ‖(g : P)‖ := by
  classical
  have hP : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete U.big.sph
  obtain ⟨T, hT1, -⟩ := hT U.K' (Fin j) U.u U.opb
  set z : Fin j → P := fun m => (constantsProjection B N (ofSubfield (U.u m)) : P) - (U.u m : P)
  have hu1 : ∀ m, ‖((U.u m : U.K') : P)‖ ≤ 1 := fun m =>
    (U.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m
  obtain ⟨c, hc0, hc1, hcz⟩ := exists_common_bound_lt_one (fun m => ‖z m‖)
    fun m => norm_constantsProjection_ofSubfield_sub_lt_one B N (U.u m) (hu1 m)
  obtain ⟨-, h2⟩ := hUU U.K' (Fin j) U.u U.opb P U.K'.subtype (fun x => le_rfl)
  obtain ⟨ι, hιu, hιn, hιs⟩ := h2 hP T hT1 z c hc0 hc1 hcz
  have hzA : ∀ m, z m ∈ U.AA := fun m => sub_mem (constantsProjection B N _).2 (mem_adjoinRangeClosure_of_mem_coeffField (U.u m).2)
  have hA : ∀ g, ι g ∈ U.AA := fun g => U.aff.2.1.mem_of_tendsto (hιs g)
    (Filter.Eventually.of_forall fun s => sum_mem fun I _ =>
      mul_mem (mem_adjoinRangeClosure_of_mem_coeffField (MvPowerSeries.coeff I (T g)).2) (prod_mem fun m _ => pow_mem (hzA m) _))
  refine ⟨ι, fun g => ?_, c, hc0, hc1, fun g => hιn g⟩
  have hle : Subring.closure (Set.range U.u ∪ Set.range fun a : U.K' => a ^ p ^ N) ≤
      (constantsSubring B N).comap ι := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
    · show ι (U.u m) ∈ constantsSubring B N
      rw [hιu m]
      have : (U.K'.subtype (U.u m) : P) + z m = constantsProjection B N (ofSubfield (U.u m)) := by simp [z]
      rw [this]; exact constantsProjection_mem_constantsSubring B N _
    · show ι (a ^ p ^ N) ∈ constantsSubring B N
      rw [map_pow]
      exact pow_mem_constantsSubring B N ⟨ι a, hA a⟩
  have := hle (by rw [closure_baseCoords_union_pow_eq_top N]; exact Subring.mem_top g)
  exact this

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end ConstantsApproximation

section InverseFrameMatrix

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def frameMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma frameMatrix_blockTriangular : (frameMatrix U).BlockTriangular OrderDual.toDual := by
  intro a l h
  exact Subtype.ext (U.tri a l h)

lemma isUnit_frameMatrix_det : IsUnit (frameMatrix U).det := by
  rw [Matrix.det_of_lowerTriangular _ (frameMatrix_blockTriangular U), isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 ?_
  exact congrArg Subtype.val h

noncomputable def frameMatrixInv : Matrix (Fin U.M) (Fin U.M) P := ((frameMatrix U)⁻¹).map Subtype.val

lemma frameMatrixInv_mem_coeffField (l m : Fin U.M) : frameMatrixInv U l m ∈ U.K' := (((frameMatrix U)⁻¹) l m).2

lemma frameMatrixInv_eq_zero_of_lt (l m : Fin U.M) (h : l < m) : frameMatrixInv U l m = 0 := by
  have : Invertible (frameMatrix U) := Matrix.invertibleOfIsUnitDet _ (isUnit_frameMatrix_det U)
  have := Matrix.blockTriangular_inv_of_blockTriangular (frameMatrix_blockTriangular U) h
  simp [frameMatrixInv, this]

lemma sum_frameMatrix_mul_frameMatrixInv (a m : Fin U.M) : ∑ l, U.A a l * frameMatrixInv U l m = if a = m then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin U.M) (Fin U.M) U.K' => ((X a m : U.K') : P))
    (Matrix.mul_nonsing_inv _ (isUnit_frameMatrix_det U))
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ l, U.A a l * frameMatrixInv U l m = ((∑ l, frameMatrix U a l * (frameMatrix U)⁻¹ l m : U.K') : P) := by simp [frameMatrixInv, frameMatrix]
    _ = _ := by rw [h]; split_ifs <;> simp

lemma sum_frameMatrixInv_mul_frameMatrix (a m : Fin U.M) : ∑ l, frameMatrixInv U a l * U.A l m = if a = m then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin U.M) (Fin U.M) U.K' => ((X a m : U.K') : P))
    (Matrix.nonsing_inv_mul _ (isUnit_frameMatrix_det U))
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ l, frameMatrixInv U a l * U.A l m = ((∑ l, (frameMatrix U)⁻¹ a l * frameMatrix U l m : U.K') : P) := by simp [frameMatrixInv, frameMatrix]
    _ = _ := by rw [h]; split_ifs <;> simp

lemma map_generators_eq_sum_frameMatrixInv_mul_frame (l : Fin U.M) : η (U.h l) = ∑ m, frameMatrixInv U l m * U.x m := by
  simp_rw [U.x_eq, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_frameMatrixInv_mul_frameMatrix]
  simp

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end InverseFrameMatrix

section DerivativeMatrix

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

def frameAffinoid (U : FramedSeriesSetting k p η j) (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma norm_frame_le_one (a : Fin U.M) : ‖U.x a‖ ≤ 1 := (U.aff.1 a).2

lemma frameAffinoid_eq_sum_frameMatrix (a : Fin U.M) : frameAffinoid U a = ∑ l, ofSubfield (frameMatrix U a l) * ⟨η (U.h l), U.hL _⟩ :=
  Subtype.ext (by simp [frameAffinoid, ofSubfield, frameMatrix, U.x_eq])

lemma coeff_flow_ofSubfield_mem_coeffField (g : U.K') (n : ℕ) : PowerSeries.coeff n (B.ψ (ofSubfield g)) ∈ U.K' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [B.zero]
    exact g.2
  · exact (B.base (ofSubfield g) g.2 n hn).1

lemma coeff_flow_ofSubfield_eq_zero_of_coe_eq_zero {g : U.K'} (hg : (g : P) = 0) (n : ℕ) : PowerSeries.coeff n (B.ψ (ofSubfield g)) = 0 := by
  have h0 : ofSubfield g = 0 := Subtype.ext hg
  rw [h0, coeff_flow_zero]

noncomputable def derivativeMatrix (n : ℕ) (a m : Fin U.M) : P :=
  ∑ l, PowerSeries.coeff n (B.ψ (ofSubfield (frameMatrix U a l))) * frameMatrixInv U l m

lemma coeff_flow_frameAffinoid (n : ℕ) (a : Fin U.M) : PowerSeries.coeff n (B.ψ (frameAffinoid U a)) = ∑ m, derivativeMatrix B n a m * U.x m := by
  rw [frameAffinoid_eq_sum_frameMatrix, map_sum, map_sum]
  simp_rw [map_mul, B.flow_embedding, PowerSeries.coeff_mul_C, map_generators_eq_sum_frameMatrixInv_mul_frame, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [derivativeMatrix, Finset.sum_mul, mul_assoc]

lemma derivativeMatrix_mem_coeffField (n : ℕ) (a m : Fin U.M) : derivativeMatrix B n a m ∈ U.K' :=
  sum_mem fun l _ => mul_mem (coeff_flow_ofSubfield_mem_coeffField B _ n) (frameMatrixInv_mem_coeffField U l m)

lemma norm_derivativeMatrix_le_one (n : ℕ) (a m : Fin U.M) : ‖derivativeMatrix B n a m‖ ≤ 1 := by
  refine (U.orth (fun m => derivativeMatrix B n a m) (fun m => derivativeMatrix_mem_coeffField B n a m) m).trans ?_
  rw [← coeff_flow_frameAffinoid]
  exact (norm_coeff_flow_le B n _).trans (norm_frame_le_one a)

lemma derivativeMatrix_eq_zero_of_lt (n : ℕ) (a m : Fin U.M) (h : a < m) : derivativeMatrix B n a m = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge a l with hal | hla
  · rw [coeff_flow_ofSubfield_eq_zero_of_coe_eq_zero B (U.tri a l hal), zero_mul]
  · rw [frameMatrixInv_eq_zero_of_lt U l m (lt_of_le_of_lt hla h), mul_zero]

lemma derivativeMatrix_zero (a m : Fin U.M) : derivativeMatrix B 0 a m = if a = m then 1 else 0 := by
  rw [← sum_frameMatrix_mul_frameMatrixInv]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [B.zero]
  rfl

lemma derivativeMatrix_self_eq_zero (n : ℕ) (hn : 0 < n) (a : Fin U.M) : derivativeMatrix B n a a = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_trichotomy a l with hal | rfl | hla
  · rw [coeff_flow_ofSubfield_eq_zero_of_coe_eq_zero B (U.tri a l hal), zero_mul]
  · rw [coeff_flow_eq_zero_of_mem_perfectSubfield B _ (U.diag a).1 n hn, zero_mul]
  · rw [frameMatrixInv_eq_zero_of_lt U l a hla, mul_zero]

noncomputable def derivativeMatrixSubfield (n : ℕ) (a m : Fin U.M) : U.K' := ⟨derivativeMatrix B n a m, derivativeMatrix_mem_coeffField B n a m⟩

lemma hasseDerivative_frameAffinoid (n : ℕ) (a : Fin U.M) : hasseDerivative B n (frameAffinoid U a) = ∑ m, ofSubfield (derivativeMatrixSubfield B n a m) * frameAffinoid U m :=
  Subtype.ext (by rw [coe_hasseDerivative, coeff_flow_frameAffinoid]; simp [ofSubfield, derivativeMatrixSubfield, frameAffinoid])

lemma norm_sum_derivativeMatrix_mul_sub_choose_lt_one (i j' : ℕ) (a r : Fin U.M) :
    ‖∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r - ((i + j').choose i : P) * derivativeMatrix B (i + j') a r‖ < 1 := by
  set Err : P := ∑ m, ∑ t ∈ Finset.range i, PowerSeries.coeff (t + 1) (B.ψ (ofSubfield (derivativeMatrixSubfield B j' a m))) *
    PowerSeries.coeff (i - (t + 1)) (B.ψ (frameAffinoid U m))
  have hErr : ‖Err‖ < 1 := by
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun m _ => norm_sum_lt_of_forall_lt _ _ one_pos fun t _ => ?_
    rw [norm_mul]
    calc _ ≤ ‖PowerSeries.coeff (t + 1) (B.ψ (ofSubfield (derivativeMatrixSubfield B j' a m)))‖ * 1 :=
          mul_le_mul_of_nonneg_left ((norm_coeff_flow_le B _ _).trans (norm_frame_le_one m)) (norm_nonneg _)
      _ < 1 := by
          rw [mul_one]
          exact norm_coeff_flow_ofSubfield_lt_one B _ (norm_derivativeMatrix_le_one B j' a m) _ t.succ_pos
  have E1 : PowerSeries.coeff i (B.ψ (hasseDerivative B j' (frameAffinoid U a))) =
      ((i + j').choose i : P) * ∑ r, derivativeMatrix B (i + j') a r * U.x r := by
    rw [coeff_flow_hasseDerivative, coeff_flow_frameAffinoid]
  have E2 : PowerSeries.coeff i (B.ψ (hasseDerivative B j' (frameAffinoid U a))) =
      Err + ∑ r, (∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r) * U.x r := by
    rw [hasseDerivative_frameAffinoid, map_sum, map_sum]
    simp_rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [B.zero, Nat.sub_zero, coeff_flow_frameAffinoid, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [ofSubfield, derivativeMatrixSubfield]
    ring
  have key : ∑ r, (∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r - ((i + j').choose i : P) * derivativeMatrix B (i + j') a r) *
      U.x r = -Err := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← E1, E2]
    ring
  refine lt_of_le_of_lt (U.orth (fun r => ∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r -
    ((i + j').choose i : P) * derivativeMatrix B (i + j') a r) (fun r => ?_) r) ?_
  · exact sub_mem (sum_mem fun m _ => mul_mem (derivativeMatrix_mem_coeffField B _ _ _) (derivativeMatrix_mem_coeffField B _ _ _))
      (mul_mem (natCast_mem _ _) (derivativeMatrix_mem_coeffField B _ _ _))
  · rw [key, norm_neg]
    exact hErr

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end DerivativeMatrix

end DerivativeMatrix

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma residue_eq_zero_iff_norm_lt_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') a = 0 ↔ ‖((a : K') : P)‖ < 1 := by
  have h1 : ‖((a : K') : P)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2
  constructor
  · intro h
    exact lt_of_le_of_ne h1 fun he => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).2 he h
  · intro h
    by_contra hne
    exact (ne_of_lt h) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 hne)

lemma residue_eq_residue_iff_norm_sub_lt_one (a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') :
    IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') a = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') b ↔ ‖((a : K') : P) - ((b : K') : P)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]; rfl

noncomputable def integersToField (K' : Subfield P) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K' →+* P := K'.subtype.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K').subtype

@[simp] lemma integersToField_apply (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : integersToField K' a = ((a : K') : P) := rfl

lemma norm_integersToField_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : ‖integersToField K' a‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

def toIntegers (g : K') (h : ‖(g : P)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K' := ⟨g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

noncomputable def derivativeMatrixIntegers (n : ℕ) (a m : Fin U.M) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' := toIntegers (derivativeMatrixSubfield B n a m) (norm_derivativeMatrix_le_one B n a m)

@[simp] lemma coe_derivativeMatrixIntegers (n : ℕ) (a m : Fin U.M) : ((derivativeMatrixIntegers B n a m : U.K') : P) = derivativeMatrix B n a m := rfl

@[simp] lemma integersToField_derivativeMatrixIntegers (n : ℕ) (a m : Fin U.M) : integersToField U.K' (derivativeMatrixIntegers B n a m) = derivativeMatrix B n a m := rfl

noncomputable def derivativeMatrixSeries : Matrix (Fin U.M) (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :=
  Matrix.of fun a m => PowerSeries.mk fun n => derivativeMatrixIntegers B n a m

noncomputable def reducedDerivativeMatrix : Matrix (Fin U.M) (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
  (derivativeMatrixSeries B).map (PowerSeries.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')))

lemma coeff_reducedDerivativeMatrix (n : ℕ) (a m : Fin U.M) :
    PowerSeries.coeff n (reducedDerivativeMatrix B a m) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K') (derivativeMatrixIntegers B n a m) := by
  simp [reducedDerivativeMatrix, derivativeMatrixSeries]

lemma derivativeMatrixIntegers_zero (a m : Fin U.M) : derivativeMatrixIntegers B 0 a m = if a = m then 1 else 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivativeMatrix B 0 a m = _
  rw [derivativeMatrix_zero]; split_ifs <;> rfl

lemma derivativeMatrixIntegers_diag_eq_zero_of_pos (n : ℕ) (hn : 0 < n) (a : Fin U.M) : derivativeMatrixIntegers B n a a = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivativeMatrix B n a a = 0
  exact derivativeMatrix_self_eq_zero B n hn a

lemma derivativeMatrixIntegers_eq_zero_of_lt (n : ℕ) (a m : Fin U.M) (h : a < m) : derivativeMatrixIntegers B n a m = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivativeMatrix B n a m = 0
  exact derivativeMatrix_eq_zero_of_lt B n a m h

lemma reducedDerivativeMatrix_isLowerUnitriangular : WoundFrames.IsLowerUnitriangular (reducedDerivativeMatrix B) := by
  refine ⟨fun a => ?_, fun a l h => ?_⟩
  · ext n
    rw [coeff_reducedDerivativeMatrix, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [derivativeMatrixIntegers_zero, if_pos rfl, map_one, if_pos rfl]
    · rw [derivativeMatrixIntegers_diag_eq_zero_of_pos B n hn, map_zero, if_neg hn.ne']
  · ext n
    rw [coeff_reducedDerivativeMatrix, derivativeMatrixIntegers_eq_zero_of_lt B n a l h, map_zero, map_zero]

lemma reducedDerivativeMatrix_coeff_zero : (reducedDerivativeMatrix B).map (PowerSeries.coeff 0) = 1 := by
  ext a m
  rw [Matrix.map_apply, coeff_reducedDerivativeMatrix, derivativeMatrixIntegers_zero, Matrix.one_apply]
  split_ifs <;> simp

lemma reducedDerivativeMatrix_coeff_mul_coeff (i j' : ℕ) : (reducedDerivativeMatrix B).map (PowerSeries.coeff i) * (reducedDerivativeMatrix B).map (PowerSeries.coeff j') =
    ((i + j').choose i : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') • (reducedDerivativeMatrix B).map (PowerSeries.coeff (i + j')) := by
  ext a r
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, coeff_reducedDerivativeMatrix, smul_eq_mul]
  have h := norm_sum_derivativeMatrix_mul_sub_choose_lt_one B j' i a r
  rw [add_comm j' i, ← Nat.choose_symm_add] at h
  simp_rw [← map_mul, ← map_sum, ← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')), ← map_mul]
  rw [residue_eq_residue_iff_norm_sub_lt_one]
  simpa [derivativeMatrixIntegers, toIntegers, derivativeMatrixSubfield] using h

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
