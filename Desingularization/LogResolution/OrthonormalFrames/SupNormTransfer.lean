import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.Field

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
