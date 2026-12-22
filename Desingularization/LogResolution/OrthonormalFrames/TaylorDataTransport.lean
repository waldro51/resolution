module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Desingularization.LogResolution.AdditivePolynomials.BlockNormTensorNorm
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
public import Desingularization.LogResolution.OrthonormalFrames.QuotientRelationFlatness

@[expose] public section

section SupNormTransfer

section OrthogonalWithConstant

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] (K₁ : Subfield F)

def IsOrthogonalWithConstant (α : ℝ) {m : ℕ} (e : Fin m → F) : Prop :=
  ∀ a : Fin m → F, (∀ i, a i ∈ K₁) → ∀ i, α * (‖e i‖ * ‖a i‖) ≤ ‖∑ i, e i * a i‖

def spanSet {m : ℕ} (e : Fin m → F) : Set F :=
  {w | ∃ a : Fin m → F, (∀ i, a i ∈ K₁) ∧ w = ∑ i, e i * a i}

variable [CompleteSpace F]

lemma isClosed_spanSet (hK : IsClosed (K₁ : Set F)) {α : ℝ} (hα : 0 < α) {m : ℕ} {e : Fin m → F}
    (he : IsOrthogonalWithConstant K₁ α e) : IsClosed (spanSet K₁ e) := by
  refine IsSeqClosed.isClosed fun {u z} hu hz => ?_
  choose a ha hua using hu
  have hc : ∀ i, CauchySeq fun n => e i * a n i := by
    intro i
    have hcu := hz.cauchySeq
    rw [Metric.cauchySeq_iff'] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu (α * ε) (mul_pos hα hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := he (fun i => a n i - a N i) (fun i => K₁.sub_mem (ha n i) (ha N i)) i
    have h2 : ∑ i, e i * (a n i - a N i) = u n - u N := by
      rw [hua n, hua N, ← Finset.sum_sub_distrib]; simp [mul_sub]
    rw [h2] at h1
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    have h3 := hN n hn
    rw [dist_eq_norm] at h3
    exact lt_of_mul_lt_mul_left (h1.trans_lt h3) hα.le
  choose y hy using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨fun i => y i / e i, fun i => ?_, ?_⟩
  · by_cases hei : e i = 0
    · simp [hei, K₁.zero_mem]
    · have : Filter.Tendsto (fun n => a n i) Filter.atTop (nhds (y i / e i)) :=
        ((hy i).div_const (e i)).congr fun n => mul_div_cancel_left₀ _ hei
      exact hK.mem_of_tendsto this (Filter.Eventually.of_forall fun n => ha n i)
  · have hsum : Filter.Tendsto u Filter.atTop (nhds (∑ i, y i)) :=
      (tendsto_finsetSum Finset.univ fun i _ => hy i).congr fun n => (hua n).symm
    rw [tendsto_nhds_unique hz hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hei : e i = 0
    · have h0 : Filter.Tendsto (fun n => e i * a n i) Filter.atTop (nhds 0) := by simp [hei]
      simp [hei, tendsto_nhds_unique (hy i) h0]
    · exact (mul_div_cancel₀ _ hei).symm

lemma exists_mem_spanSet_almost_nearest (hK : IsClosed (K₁ : Set F)) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {m : ℕ} {e : Fin m → F}
    (he : IsOrthogonalWithConstant K₁ β e) (c : F) (hc : c ∉ spanSet K₁ e) :
    ∃ w ∈ spanSet K₁ e, ∀ w' ∈ spanSet K₁ e, β * ‖c - w‖ ≤ ‖c - w'‖ := by
  have hcl := isClosed_spanSet K₁ hK hβ he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl c hc
  set S := (fun w => ‖c - w‖) '' spanSet K₁ e
  have hne : S.Nonempty := ⟨_, 0, ⟨fun _ => 0, fun _ => K₁.zero_mem, by simp⟩, rfl⟩
  have hlb : ∀ b ∈ S, ε ≤ b := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra h
    rw [not_le] at h
    exact hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h) hw
  have hD : ε ≤ sInf S := le_csInf hne hlb
  have hbdd : BddBelow S := ⟨ε, hlb⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S / β by
    rw [lt_div_iff₀ hβ]; nlinarith)
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have : sInf S ≤ ‖c - w'‖ := csInf_le hbdd ⟨w', hw', rfl⟩
  rw [lt_div_iff₀ hβ] at hlt
  simp only at hlt
  nlinarith

theorem exists_decomposition_isOrthogonalWithConstant (hK : IsClosed (K₁ : Set F)) : ∀ (r : ℕ) (c : Fin r → F) (α : ℝ), 0 < α → α < 1 →
    ∃ (m : ℕ) (e : Fin m → F) (A : Fin m → Fin r → F), (∀ i s, A i s ∈ K₁) ∧
      (∀ s, c s = ∑ i, e i * A i s) ∧ IsOrthogonalWithConstant K₁ α e := by
  intro r
  induction r with
  | zero =>
    intro c α _ _
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun s => Fin.elim0 s,
      fun a _ i => Fin.elim0 i⟩
  | succ r ih =>
    intro c α hα hα1
    set β := (1 + α) / 2 with hβdef
    have hβ0 : 0 < β := by linarith
    have hβ1 : β < 1 := by linarith
    have hαβ : α ≤ β * β := by nlinarith [sq_nonneg (1 - α)]
    have hαβ' : α ≤ β := by linarith
    obtain ⟨m, e, A, hA, hc, he⟩ := ih (fun s => c (Fin.castSucc s)) β hβ0 hβ1
    by_cases hin : c (Fin.last r) ∈ spanSet K₁ e
    · obtain ⟨b, hb, hbc⟩ := hin
      refine ⟨m, e, fun i => Fin.snoc (α := fun _ => F) (A i) (b i), fun i s => ?_, fun s => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun s => ?_) s
        · simp [hb]
        · simp [hA]
      · refine Fin.lastCases ?_ (fun s => ?_) s
        · simp [hbc]
        · simp [hc]
      · intro a ha i
        have := he a ha i
        have h0 : 0 ≤ ‖e i‖ * ‖a i‖ := by positivity
        nlinarith
    · obtain ⟨w, ⟨b, hb, rfl⟩, hfar⟩ := exists_mem_spanSet_almost_nearest K₁ hK hβ0 hβ1 he _ hin
      set d := c (Fin.last r) - ∑ i, e i * b i with hd
      refine ⟨m + 1, Fin.snoc (α := fun _ => F) e d,
        Fin.snoc (α := fun _ => Fin (r + 1) → F) (fun i => Fin.snoc (α := fun _ => F) (A i) (b i))
          (Fin.snoc (α := fun _ => F) (fun _ => 0) 1), fun i s => ?_, fun s => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun s => ?_) s
          · simp [K₁.one_mem]
          · simp [K₁.zero_mem]
        · refine Fin.lastCases ?_ (fun s => ?_) s
          · simp [hb]
          · simp [hA]
      · rw [Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun s => ?_) s
        · simp [hd]
        · simp [hc]
      · intro a ha i
        set a' : Fin m → F := fun i => a (Fin.castSucc i)
        set bb := a (Fin.last m)
        set w' := ∑ i, e i * a' i with hw'
        have hT : ∑ i, Fin.snoc (α := fun _ => F) e d i * a i = w' + d * bb := by
          rw [Fin.sum_univ_castSucc]; simp [a', bb, hw']
        rw [hT]
        have c1 : β * (‖d‖ * ‖bb‖) ≤ ‖w' + d * bb‖ := by
          by_cases hb0 : bb = 0
          · simp [hb0]
          · have hmem : (∑ i, e i * (b i - a' i / bb)) ∈ spanSet K₁ e :=
              ⟨_, fun i => K₁.sub_mem (hb i) (K₁.div_mem (ha _) (ha _)), rfl⟩
            have hf := hfar _ hmem
            have heq : w' + d * bb = bb * (c (Fin.last r) - ∑ i, e i * (b i - a' i / bb)) := by
              simp only [mul_sub, Finset.sum_sub_distrib, hd, hw']
              have hs : bb * ∑ x, e x * (a' x / bb) = ∑ i, e i * a' i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
              rw [hs]; ring
            rw [heq, norm_mul]
            have := mul_le_mul_of_nonneg_left hf (norm_nonneg bb)
            nlinarith [norm_nonneg bb]
        have c2 : β * ‖w'‖ ≤ ‖w' + d * bb‖ := by
          have h := IsUltrametricDist.norm_add_le_max (w' + d * bb) (-(d * bb))
          rw [add_neg_cancel_right, norm_neg, norm_mul] at h
          rcases le_max_iff.1 h with h | h
          · nlinarith [norm_nonneg (w' + d * bb)]
          · nlinarith [norm_nonneg w']
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
          have : 0 ≤ ‖d‖ * ‖bb‖ := by positivity
          nlinarith
        · simp only [Fin.snoc_castSucc]
          have h3 := he a' (fun i => ha _) i
          have : 0 ≤ ‖e i‖ * ‖a' i‖ := by positivity
          nlinarith

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end OrthogonalWithConstant

section SupNormTransfer

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open UniformSpace

theorem isUltrametricDist_completion (H : Type u) [NormedField H] [IsUltrametricDist H] :
    IsUltrametricDist (Completion H) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (continuous_fst.add continuous_snd).norm (continuous_fst.norm.max continuous_snd.norm)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma norm_sum_mul_le {K₀ : Type u} [NormedField K₀] (ψ : K₀ →+* F) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) {r : ℕ}
    (u : Fin r → F) (z : Fin r → K₀) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hu : ∀ s, ‖u s‖ ≤ δ)
    (hz : ∀ s, ‖z s‖ ≤ B) : ‖∑ s, u s * ψ (z s)‖ ≤ δ * B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hδ hB) fun s _ => by
    rw [norm_mul, hψ]; exact mul_le_mul (hu s) (hz s) (norm_nonneg _) hδ

lemma sum_mul_eq_sum_mul_sum {K₀ : Type u} [NormedField K₀] (ψ : K₀ →+* F) {r m : ℕ} (c : Fin r → F) (e : Fin m → F)
    (A : Fin m → Fin r → F) (hcA : ∀ s, c s = ∑ i, e i * A i s) (z : Fin r → K₀) :
    ∑ s, c s * ψ (z s) = ∑ i, e i * ∑ s, A i s * ψ (z s) := by
  simp_rw [hcA, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

lemma le_of_forall_lt_one_mul_le {N ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ α : ℝ, 0 < α → α < 1 → α * N ≤ ρ) : N ≤ ρ := by
  by_contra hN; push Not at hN
  have hN0 : 0 < N := lt_of_le_of_lt hρ hN
  have h1 := h ((ρ + N) / (2 * N)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have : (ρ + N) / (2 * N) * N = (ρ + N) / 2 := by field_simp
  rw [this] at h1; linarith

lemma forall_norm_sum_le_of_bounded_transfer {K₀ : Type u} [NormedField K₀] (ψ : K₀ →+* F) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) {ι : Type} {r : ℕ}
    (x x' : ι → Fin r → K₀) (C : ℝ) (hC : ∀ I s, ‖x I s‖ ≤ C ∧ ‖x' I s‖ ≤ C)
    (hyp : ∀ (c : Fin r → K₀) (ρ : ℝ), (∀ I, ‖∑ s, c s * x I s‖ ≤ ρ) → ∀ I, ‖∑ s, c s * x' I s‖ ≤ ρ)
    (c : Fin r → F) (ρ : ℝ) (hc : ∀ I, ‖∑ s, c s * ψ (x I s)‖ ≤ ρ) :
    ∀ I, ‖∑ s, c s * ψ (x' I s)‖ ≤ ρ := by
  set K₁ := ψ.fieldRange.topologicalClosure
  have hK : IsClosed (K₁ : Set F) := Subfield.isClosed_topologicalClosure _
  set B := |C|
  have hB : 0 ≤ B := abs_nonneg C
  have hx : ∀ I s, ‖x I s‖ ≤ B := fun I s => (hC I s).1.trans (le_abs_self C)
  have hx' : ∀ I s, ‖x' I s‖ ≤ B := fun I s => (hC I s).2.trans (le_abs_self C)
  have hmem : ∀ y, ψ y ∈ K₁ := fun y => Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hA : ∀ d : Fin r → F, (∀ s, d s ∈ K₁) → ∀ ρ : ℝ, (∀ I, ‖∑ s, d s * ψ (x I s)‖ ≤ ρ) →
      ∀ I, ‖∑ s, d s * ψ (x' I s)‖ ≤ ρ := by
    intro d hd ρ hρ I0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / 2 / (B + 1)
    have hδ : 0 < δ := by positivity
    have hδB : δ * B ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have happ : ∀ s, ∃ y, dist (d s) (ψ y) < δ := fun s => by
      obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.1 (hd s) δ hδ
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hb
      exact ⟨y, hdb⟩
    choose c0 hc0 using happ
    have hn : ∀ s, ‖ψ (c0 s) - d s‖ ≤ δ := fun s => by rw [← dist_eq_norm, dist_comm]; exact (hc0 s).le
    have hn' : ∀ s, ‖d s - ψ (c0 s)‖ ≤ δ := fun s => by rw [← dist_eq_norm]; exact (hc0 s).le
    have hsplit : ∀ (z : Fin r → K₀) (u u' : Fin r → F), ∑ s, u s * ψ (z s) =
        ∑ s, u' s * ψ (z s) + ∑ s, (u s - u' s) * ψ (z s) := fun z u u' => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    have hnorm : ∀ z : Fin r → K₀, ‖∑ s, c0 s * z s‖ = ‖∑ s, ψ (c0 s) * ψ (z s)‖ := fun z => by
      rw [← hψ]; simp [map_sum, map_mul]
    have h1 : ∀ I, ‖∑ s, c0 s * x I s‖ ≤ ρ + ε / 2 := fun I => by
      rw [hnorm, hsplit (x I) _ d]
      refine (norm_add_le _ _).trans (add_le_add (hρ I) ?_)
      exact (norm_sum_mul_le ψ hψ _ _ hδ.le hB hn (hx I)).trans hδB
    have h2 := hyp c0 (ρ + ε / 2) h1 I0
    rw [hnorm] at h2
    rw [hsplit (x' I0) _ (fun s => ψ (c0 s))]
    refine (norm_add_le _ _).trans ?_
    have := (norm_sum_mul_le ψ hψ _ _ hδ.le hB hn' (hx' I0)).trans hδB
    linarith
  intro I0
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hc I0)
  refine le_of_forall_lt_one_mul_le hρ fun α hα hα1 => ?_
  obtain ⟨m, e, A, hAK, hcA, he⟩ := exists_decomposition_isOrthogonalWithConstant K₁ hK r c α hα hα1
  have hyK : ∀ (z : Fin r → K₀) i, ∑ s, A i s * ψ (z s) ∈ K₁ := fun z i =>
    K₁.sum_mem fun s _ => K₁.mul_mem (hAK i s) (hmem _)
  have hbd : ∀ i, ‖e i‖ * ‖∑ s, A i s * ψ (x' I0 s)‖ ≤ ρ / α := by
    intro i
    by_cases hei : e i = 0
    · simp [hei]; positivity
    · have hpos : 0 < α * ‖e i‖ := mul_pos hα (norm_pos_iff.2 hei)
      have hy : ∀ I, ‖∑ s, A i s * ψ (x I s)‖ ≤ ρ / (α * ‖e i‖) := fun I => by
        rw [le_div_iff₀ hpos]
        have := he _ (fun i => hyK (x I) i) i
        rw [← sum_mul_eq_sum_mul_sum ψ c e A hcA] at this
        nlinarith [hc I]
      have := hA (A i) (hAK i) _ hy I0
      rw [le_div_iff₀ hα]
      rw [le_div_iff₀ hpos] at this
      nlinarith
  rw [sum_mul_eq_sum_mul_sum ψ c e A hcA, mul_comm, ← le_div_iff₀ hα]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; exact hbd i

end

theorem supNormEquivTransferOfBounded : SupNormEquivTransferOfBounded.{u} := by
  intro K₀ H _ _ _ φ ι r x x' C hφ hC hyp c ρ
  have := isUltrametricDist_completion H
  set ψ : K₀ →+* Completion H := (Completion.coeRingHom : H →+* Completion H).comp φ
  have hψ : ∀ y, ‖ψ y‖ = ‖y‖ := fun y => by
    show ‖((φ y : H) : Completion H)‖ = _
    rw [Completion.norm_coe, hφ]
  have hn : ∀ z : ι → Fin r → K₀, ∀ I, ‖∑ s, c s * φ (z I s)‖ = ‖∑ s, (c s : Completion H) * ψ (z I s)‖ :=
    fun z I => by
      have e : Completion.coeRingHom (∑ s, c s * φ (z I s)) = ∑ s, (c s : Completion H) * ψ (z I s) := by
        rw [map_sum]; simp only [map_mul]; rfl
      rw [← Completion.norm_coe]; exact congrArg norm e
  simp_rw [hn]
  exact ⟨forall_norm_sum_le_of_bounded_transfer ψ hψ x x' C hC (fun c ρ h => (hyp c ρ).1 h) _ ρ,
    forall_norm_sum_le_of_bounded_transfer ψ hψ x' x C (fun I s => (hC I s).symm) (fun c ρ h => (hyp c ρ).2 h) _ ρ⟩

end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end SupNormTransfer

end SupNormTransfer

section SeriesMapFiberCoefficient

section EvalFlagTaylor

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

def basePoint {Q : Type u} [Zero Q] {n j : ℕ} (a : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0

lemma norm_basePoint_lt_one {Q : Type u} [NormedField Q] {n j : ℕ} {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin n) :
    ‖basePoint (n := n) a m‖ < 1 := by
  unfold basePoint
  split_ifs
  · exact ha _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

lemma hasBoundedCoeffs_map_flagTaylor (x : L.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) :=
  ⟨‖(x : E.Q)‖, fun I => by rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I⟩

noncomputable def evalFlagTaylorAt : L.KKj →+* E'.Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum (basePoint (n := n) a) (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul (norm_basePoint_lt_one ha) (hasBoundedCoeffs_map_flagTaylor Y E' x) (hasBoundedCoeffs_map_flagTaylor Y E' y)
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_basePoint_lt_one ha) (hasBoundedCoeffs_map_flagTaylor Y E' x) (hasBoundedCoeffs_map_flagTaylor Y E' y)

lemma norm_evalFlagTaylorAt (x : L.KKj) : ‖evalFlagTaylorAt Y E' ha x‖ = ‖(x : E.Q)‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (norm_basePoint_lt_one (n := n) ha)
  have hf : ∀ I, ‖coeff I (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))‖ ≤ ‖(x : E.Q)‖ := fun I => by
    rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I
  have h := RestrictTaylor.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ hf
  have hc : constantCoeff (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) = E'.i (x : E.Q) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
  rw [hc] at h
  have hxpos : 0 < ‖(x : E.Q)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
  have hlt : ‖evalFlagTaylorAt Y E' ha x - E'.i (x : E.Q)‖ < ‖E'.i (x : E.Q)‖ := by
    rw [E'.iso]; exact h.trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, E'.iso] at this
  exact this

noncomputable def baseToAllBounded : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O where
  toFun g := ⟨baseToAll hj g.1, (L.O_eq _).2 (hasBoundedCoeffs_baseToAll hj g.2)⟩
  map_one' := Subtype.ext (baseToAll_one hj)
  map_mul' f g := Subtype.ext (baseToAll_mul hj f.1 g.1)
  map_zero' := Subtype.ext (baseToAll_zero hj)
  map_add' f g := Subtype.ext (baseToAll_add hj f.1 g.1)

noncomputable def evalFlagTaylorBaseToAll : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* E'.Q :=
  (evalFlagTaylorAt Y E' ha).comp ((L.ξ.codRestrict L.KKj L.O_le).comp baseToAllBounded)

lemma norm_evalFlagTaylorBaseToAll (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : ‖evalFlagTaylorBaseToAll Y E' ha g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
  unfold evalFlagTaylorBaseToAll
  rw [RingHom.comp_apply, norm_evalFlagTaylorAt]
  show ‖L.ξ (baseToAllBounded g)‖ = _
  rw [L.ξ_iso]
  exact supNorm_baseToAll hj g.2

lemma taylorPoint_eq_evalFlagTaylorBaseToAll (f : L.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g) :
    Y.taylorPoint E' a f = evalFlagTaylorBaseToAll Y E' ha ⟨g, hg⟩ := by
  have hfe : f = baseToAllBounded (L := L) ⟨g, hg⟩ := Subtype.ext hf
  subst hfe
  rfl

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end EvalFlagTaylor

section TensorNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

lemma exists_common_denominator {F : Type u} [Field F] (R : Subring F) {r : ℕ} (c : Fin r → F)
    (hc : ∀ s, c s ∈ Subfield.closure (R : Set F)) : ∃ d ∈ R, d ≠ 0 ∧ ∀ s, d * c s ∈ R := by
  classical
  have h1 : ∀ s, ∃ d ∈ R, d ≠ 0 ∧ d * c s ∈ R := by
    intro s
    obtain ⟨x, hx, y, hy, hxy⟩ := Subfield.mem_closure_iff.1 (hc s)
    rw [Subring.closure_eq] at hx hy
    by_cases hy0 : y = 0
    · refine ⟨1, R.one_mem, one_ne_zero, ?_⟩
      rw [← hxy, hy0, div_zero, mul_zero]; exact R.zero_mem
    · refine ⟨y, hy, hy0, ?_⟩
      rw [← hxy, mul_div_cancel₀ _ hy0]; exact hx
  choose d hd hd0 hdc using h1
  refine ⟨∏ s, d s, R.prod_mem fun s _ => hd s, Finset.prod_ne_zero_iff.2 fun s _ => hd0 s, fun s => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), mul_assoc]
  exact R.mul_mem (R.prod_mem fun t _ => hd t) (hdc s)

lemma supNorm_le_iff_forall_norm_coeff_le {σ : Type} {E : Type u} [NormedField E] {F : MvPowerSeries σ E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (ρ : ℝ) :
    Desingularization.NonarchimedeanAnalysis.supNorm F ≤ ρ ↔ ∀ K, ‖coeff K F‖ ≤ ρ :=
  ⟨fun h K => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF K).trans h, fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((norm_nonneg _).trans (h 0)) h⟩

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma supNorm_comp_eq {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  refine le_antisymm (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hδ hF) ?_
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) = F := by
    rw [comp_comp_of_hasBoundedCoeffs hσ hδ hF]; simp only [h2]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F
  calc Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F)) := by rw [e]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) := Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hσ (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hδ hF)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  (S : TangentModelData p ι t j) (hj : j ≤ n)

lemma fiberCoeff_liftCombination {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (liftCombination S hj c h) I = ∑ s, c s * fiberCoeff hj (S.Φ (h s)) I := by
  unfold liftCombination
  rw [← fiberCoeffLinearMap_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [fiberCoeffLinearMap_apply, fiberCoeff_baseToAll_mul]

lemma tensorNorm_le_iff {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) (ρ : ℝ) :
    tensorNorm S hj c h ≤ ρ ↔ ∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s * fiberCoeff hj (S.Φ (h s)) I) ≤ ρ := by
  have hE := hasBoundedCoeffs_liftCombination (S := S) (hj := hj) hc h
  rw [tensorNorm_eq_supNorm_liftCombination, supNorm_le_iff_forall_norm_coeff_le hE]
  simp_rw [← fiberCoeff_liftCombination S hj c h]
  constructor
  · intro H I
    rw [supNorm_le_iff_forall_norm_coeff_le (hasBoundedCoeffs_fiberCoeff hj hE I)]
    intro J; rw [coeff_fiberCoeff]; exact H _
  · intro H K
    rw [coeff_eq_coeff_fiberCoeff hj]
    exact (supNorm_le_iff_forall_norm_coeff_le (hasBoundedCoeffs_fiberCoeff hj hE _) ρ).1 (H _) _

lemma forall_supNorm_sum_fiberCoeff_comp_le_iff {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s)) (h : Fin r → S.M) (ρ : ℝ) :
    (∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g s * fiberCoeff hj (S.Φ (h s)) I) ≤ ρ) ↔
      ∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g s * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (fiberCoeff hj (S.Φ (h s)) I)) ≤ ρ := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  set g' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (g s)
  have hg' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g' s) := fun s => Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hσ (hg s)
  have hgg : ∀ s, g s = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g' s) := fun s => by
    simp only [g']; rw [comp_comp_of_hasBoundedCoeffs hδ.1 hσ (hg s)]; simp only [h1]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
  have hV : ∀ s I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj (S.Φ (h s)) I) := fun s I => hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap S _) I
  have hsum : ∀ I, ∑ s, g s * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (fiberCoeff hj (S.Φ (h s)) I) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (∑ s, g' s * fiberCoeff hj (S.Φ (h s)) I) := fun I => by
    rw [comp_sum_of_hasBoundedCoeffs hδ.1 _ _ fun s => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg' s) (hV s I)]
    exact Finset.sum_congr rfl fun s _ => by rw [comp_mul_of_hasBoundedCoeffs hδ.1 (hg' s) (hV s I), ← hgg]
  have hbd : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, g' s * fiberCoeff hj (S.Φ (h s)) I) := fun I =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg' s) (hV s I)
  simp_rw [hsum, supNorm_comp_eq hδ.1 (hbd _)]
  have hw : tensorNorm S hj g h = tensorNorm S hj g' h := by
    have := hδ.2.2 r g' h hg'
    rw [← this]; congr 1; funext s; exact hgg s
  rw [← tensorNorm_le_iff S hj hg h, ← tensorNorm_le_iff S hj hg' h, hw]

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end TensorNorm

section SeriesMapFiberCoefficient

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

noncomputable def seriesMapFiberCoeff (S : TangentModelData p ι t j) (hj : j ≤ n) {r : ℕ} (h₀ : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (s : Fin r) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ⟨fiberCoeff hj (S.Φ (h₀ s)) I, hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap S _) I⟩

noncomputable def seriesMapFiberCoeffComp (S : TangentModelData p ι t j) (hj : j ≤ n) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {r : ℕ}
    (h₀ : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (s : Fin r) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (seriesMapFiberCoeff S hj h₀ I s).1, Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hδ (seriesMapFiberCoeff S hj h₀ I s).2⟩

lemma norm_sum_mul_evalFlagTaylorBaseToAll_mul_norm {r : ℕ} (c : Fin r → E'.Q) (d : E'.Q) (g W : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (hg : ∀ s, evalFlagTaylorBaseToAll Y E' ha (g s) = d * c s) :
    ‖∑ s, c s * evalFlagTaylorBaseToAll Y E' ha (W s)‖ * ‖d‖ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, (g s).1 * (W s).1) := by
  rw [mul_comm, ← norm_mul, Finset.mul_sum]
  have e : ∑ s, d * (c s * evalFlagTaylorBaseToAll Y E' ha (W s)) = evalFlagTaylorBaseToAll Y E' ha (∑ s, g s * W s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hg]; ring
  rw [e, norm_evalFlagTaylorBaseToAll]
  congr 1
  simp

lemma norm_sum_fiberCoeffBounded_le_iff_fiberCoeffComp (hL : SupNormEquivTransferOfBounded.{u}) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S₀ hj δ) {r : ℕ} (h₀ : Fin r → S₀.M)
    (c : Fin r → E'.Q) (ρ : ℝ) :
    (∀ I, ‖∑ s, c s * evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeff S₀ hj h₀ I s)‖ ≤ ρ) ↔
      ∀ I, ‖∑ s, c s * evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeffComp S₀ hj hδ.1 h₀ I s)‖ ≤ ρ := by
  set R := (evalFlagTaylorBaseToAll Y E' ha).range
  set K₀ := Subfield.closure (R : Set E'.Q)
  have hmem : ∀ g, evalFlagTaylorBaseToAll Y E' ha g ∈ K₀ := fun g => Subfield.subset_closure ⟨g, rfl⟩
  set C : ℝ := ∑ s, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ (h₀ s))
  have hVC : ∀ I s, Desingularization.NonarchimedeanAnalysis.supNorm (seriesMapFiberCoeff S₀ hj h₀ I s).1 ≤ C := fun I s =>
    (supNorm_fiberCoeff_le hj (hasBoundedCoeffs_seriesMap S₀ _) I).trans
      (Finset.single_le_sum (f := fun s => Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ (h₀ s))) (fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ s))
  refine hL K₀ E'.Q K₀.subtype (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) r (fun I s => ⟨_, hmem (seriesMapFiberCoeff S₀ hj h₀ I s)⟩)
    (fun I s => ⟨_, hmem (seriesMapFiberCoeffComp S₀ hj hδ.1 h₀ I s)⟩) C (fun y => rfl) (fun I s => ⟨?_, ?_⟩) ?_ c ρ
  · show ‖evalFlagTaylorBaseToAll Y E' ha _‖ ≤ C
    rw [norm_evalFlagTaylorBaseToAll]; exact hVC I s
  · show ‖evalFlagTaylorBaseToAll Y E' ha _‖ ≤ C
    rw [norm_evalFlagTaylorBaseToAll]; exact (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hδ.1 (seriesMapFiberCoeff S₀ hj h₀ I s).2).trans (hVC I s)
  intro c0 ρ0
  obtain ⟨d, hdR, hd0, hdc⟩ := exists_common_denominator R (fun s => (c0 s : E'.Q)) (fun s => (c0 s).2)
  choose g hg using fun s => (hdc s)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hn : ∀ W : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (hW : ∀ s, evalFlagTaylorBaseToAll Y E' ha (W s) ∈ K₀) →
      (‖∑ s, c0 s * (⟨_, hW s⟩ : K₀)‖ ≤ ρ0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, (g s).1 * (W s).1) ≤ ρ0 * ‖d‖) := by
    intro W hW
    rw [← norm_sum_mul_evalFlagTaylorBaseToAll_mul_norm Y E' ha (fun s => (c0 s : E'.Q)) d g W hg, mul_le_mul_iff_left₀ hdpos]
    have : ((∑ s, c0 s * (⟨_, hW s⟩ : K₀) : K₀) : E'.Q) = ∑ s, (c0 s : E'.Q) * evalFlagTaylorBaseToAll Y E' ha (W s) := by
      simp
    rw [← this]; rfl
  simp_rw [hn]
  have hg' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s).1 := fun s => (g s).2
  exact forall_supNorm_sum_fiberCoeff_comp_le_iff S₀ hj hδ hg' h₀ (ρ0 * ‖d‖)

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end SeriesMapFiberCoefficient

end SeriesMapFiberCoefficient

section BlockOnFibers

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def HasSameBlockOnFibers (k : Type u) [Field k] (p : ℕ) : Prop := ForallInductionState k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckTransformProperties S hj → ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    SameBlock S'' hj a a'

def HasBlockNormConstantOnFibers (k : Type u) [Field k] (p : ℕ) : Prop := ForallInductionState k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckTransformProperties S hj → ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    ∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → S''.M), blockNorm S'' hj a c h = blockNorm S'' hj a' c h

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem sameBlockOnFibers_of_blockNormConstantOnFibers (hTL : FiberSystems.TowerProperties.{u} p) (hB : HasBlockNormConstantOnFibers k p) : HasSameBlockOnFibers k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha'
    heq
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨r, hr⟩ := hst.tow
  have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q ⟨E.big.ac, E.big.sph, E.big.onto⟩ r Y.w (Y.tow r hr)).1
  exact ⟨quotientRel_flat_of_evalTsum_tower_eq Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 (fun m => hq.1 m) a a' ha ha' heq,
    hB K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha' heq⟩

theorem taylorDataTransportsState_of_sameBlockOnFibers [Fact p.Prime] (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataConjugate k p) (hTL : FiberSystems.TowerProperties.{u} p)
    (hU : FiberSystems.IsometryExtends.{u}) (hinv : HasSameBlockOnFibers k p) : TaylorDataTransportsState k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hdeck E L Y
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hEM : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q hEM r Y.w (Y.tow r hr)).1
  obtain ⟨g, hg, hgη⟩ := hLC K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y
  have hsE : ∀ (E' : BigIsometricExtension k E.Q) (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' →
      ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) ↔
        QuotientRel S'' hj κ a a') := by
    intro E' S'' hBC'' a a' ha ha'
    have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
    obtain ⟨g', hg', hg'i⟩ := exists_isIsometric_algEquiv_extension hU ⟨E'.big.ac, E'.big.sph, E'.big.onto⟩ E'.i E'.iso g hg
    refine evalTsum_tower_eq_iff_quotientRel hConj hBC hTL v G ι n t s e' j hj S κ w β hv hF hP hsm hst E L Y E'.Q E'.big E'.i E'.iso g' hg'
      (fun h => by rw [hg'i, hgη]) (E'.i.comp L.η) (fun h => rfl) S'' hBC''.1 ?_ a a' ha ha'
    intro hκ
    cases κ
    · exact absurd rfl hκ
    · exact hinv K P v G ι n t s e' j hj S .inv w β hv hF hsj hP hJ hsm hH3 hst rfl (hdeck rfl) E L Y E' S'' hBC''
    · exact quotientRel_flat_of_evalTsum_tower_eq Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 fun m => (hq.1 m)
  refine ⟨state_hasNormDetectingFibers hConj hBC hLC v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y,
    ⟨hq, ⟨r, Y.tow r hr⟩, Y.fac, fun a a' ha ha' => ?_, hsE⟩⟩
  let E0 : BigIsometricExtension k E.Q := { Q := E.Q, big := E.big, i := AlgHom.id k E.Q, iso := fun _ => rfl }
  have h0 := hsE E0 Y.S ⟨rfl, fun h h' hh => by
    obtain rfl : h' = h := Subtype.ext hh
    ext I; simp [E0]⟩ a a' ha ha'
  simpa [E0] using h0

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end BlockOnFibers

section BlockNormConstantOnFibers

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

theorem blockNormConstantOnFibers_of_blockNormEqCoeffNorm {k : Type u} [Field k] {p : ℕ} (hBK : BlockNormEqCoeffNorm k p) (hDP : SameFiberPointsDifferByDeckTransformation k p) (hL : SupNormEquivTransferOfBounded.{u}) :
    HasBlockNormConstantOnFibers k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' S'' hBC'' a a'
    ha ha' heq r c h
  have : CompleteSpace P := RestrictTaylor.completeSpace_of_sphericallyComplete hP.sph
  have : CompleteSpace E'.Q := RestrictTaylor.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨δ, hδ, hxa⟩ :=
    hDP K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' a a' ha ha' heq
  have hM : ∀ s, (h s : K) ∈ S.M := fun s => by
    rw [← Y.M_eq, ← hBC''.1]
    exact (h s).2
  set h₀ : Fin r → S.M := fun s => ⟨h s, hM s⟩
  set f : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O := fun I s => baseToAllBounded (L := L) (seriesMapFiberCoeff S hj h₀ I s)
  set f' : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O := fun I s => baseToAllBounded (L := L) (seriesMapFiberCoeffComp S hj hδ.1 h₀ I s)
  have hf : ∀ I s, (f I s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (fiberCoeff hj (S.Φ (h₀ s)) I) := fun I s => rfl
  have hA := hBK K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y E' S'' hBC'' a ha r c h h₀ f
    (fun s => rfl) hf
  have hA' := hBK K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y E' S'' hBC'' a' ha' r c h h₀ f
    (fun s => rfl) hf
  have hx : ∀ I s, Y.taylorPoint E' a (f I s) = evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeff S hj h₀ I s) := fun I s =>
    taylorPoint_eq_evalFlagTaylorBaseToAll Y E' ha _ _ (seriesMapFiberCoeff S hj h₀ I s).2 rfl
  have hx' : ∀ I s, Y.taylorPoint E' a' (f I s) = evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeffComp S hj hδ.1 h₀ I s) := fun I s => by
    rw [hxa (seriesMapFiberCoeff S hj h₀ I s).1 (f I s) (f' I s) (seriesMapFiberCoeff S hj h₀ I s).2 rfl rfl]
    exact taylorPoint_eq_evalFlagTaylorBaseToAll Y E' ha _ _ (seriesMapFiberCoeffComp S hj hδ.1 h₀ I s).2 rfl
  have key := norm_sum_fiberCoeffBounded_le_iff_fiberCoeffComp Y E' ha hL hδ h₀ c
  have hle : ∀ ρ, 0 ≤ ρ → (blockNorm S'' hj a c h ≤ ρ ↔ blockNorm S'' hj a' c h ≤ ρ) := fun ρ hρ => by
    rw [hA ρ hρ, hA' ρ hρ]
    simp_rw [hx, hx']
    exact key ρ
  exact le_antisymm ((hle _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl) ((hle _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl)

end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end BlockNormConstantOnFibers

section TaylorDataTransport

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem supNormEquivTransferOfBounded : SupNormEquivTransferOfBounded.{u} := Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.supNormEquivTransferOfBounded

theorem taylorDataTransportsState {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataConjugate k p) (hTL : FiberSystems.TowerProperties.{u} p)
    (hU : FiberSystems.IsometryExtends.{u}) (hBK : BlockNormEqCoeffNorm k p) (hDP : SameFiberPointsDifferByDeckTransformation k p) : TaylorDataTransportsState k p :=
  BlockNormsOnFibers.taylorDataTransportsState_of_sameBlockOnFibers hConj hBC hLC hTL hU
    (BlockNormsOnFibers.sameBlockOnFibers_of_blockNormConstantOnFibers hTL (BlockNormsOnFibers.blockNormConstantOnFibers_of_blockNormEqCoeffNorm hBK hDP supNormEquivTransferOfBounded))

end Desingularization.LogResolution.DeckTransformations

end TaylorDataTransport
