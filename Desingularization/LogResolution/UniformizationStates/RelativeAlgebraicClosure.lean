module

public import Desingularization.LogResolution.UniformizationStates.ClosedApproxSpectrum
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

section DenseRangeConnectedness

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C L M N' : Type u} [NormedField C] [NormedField L] [NormedField M] [NormedField N']
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N']
  [NormedAlgebra C L] [NormedAlgebra C M] [NormedAlgebra C N']

omit [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N'] in
theorem exists_apply_sub_tensorMapLeft_le_of_denseRange (f : L →ₐ[C] M) (hd : DenseRange f) (t : M ⊗[C] N') {ε : ℝ} (hε : 0 < ε) :
    ∃ t', ∀ y ∈ tensorSpectrum C M N', y (t - tensorMapLeft f t') ≤ ε := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y hy => by simp [apply_zero_of_mem_tensorSpectrum hy, hε.le]⟩
  | tmul m n =>
    obtain ⟨l, hl⟩ : ∃ l, ‖m - f l‖ < ε / (‖n‖ + 1) := by
      have hpos : 0 < ε / (‖n‖ + 1) := div_pos hε (by positivity)
      obtain ⟨l, hl⟩ := hd.exists_dist_lt m hpos
      exact ⟨l, by rw [← dist_eq_norm]; exact hl⟩
    refine ⟨l ⊗ₜ n, fun y hy => ?_⟩
    rw [show m ⊗ₜ[C] n - tensorMapLeft f (l ⊗ₜ n) = (m - f l) ⊗ₜ n by simp [tensorMapLeft, TensorProduct.sub_tmul],
      apply_tmul_of_mem_tensorSpectrum hy]
    have h1 : ‖m - f l‖ * ‖n‖ ≤ ε / (‖n‖ + 1) * ‖n‖ :=
      mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)
    have h2 : ε / (‖n‖ + 1) * ‖n‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg n]
    linarith
  | add s t hs ht =>
    obtain ⟨s', hs'⟩ := hs
    obtain ⟨t', ht'⟩ := ht
    refine ⟨s' + t', fun y hy => ?_⟩
    rw [show s + t - tensorMapLeft f (s' + t') = (s - tensorMapLeft f s') + (t - tensorMapLeft f t') by rw [map_add]; abel]
    exact (apply_add_le_max_of_mem_tensorSpectrum hy _ _).trans (max_le (hs' y hy) (ht' y hy))

omit [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N'] in
theorem eq_of_comp_tensorMapLeft_eq_of_denseRange (f : L →ₐ[C] M) (hd : DenseRange f) {y₁ y₂ : M ⊗[C] N' → ℝ}
    (h₁ : y₁ ∈ tensorSpectrum C M N') (h₂ : y₂ ∈ tensorSpectrum C M N')
    (h : (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t))) : y₁ = y₂ := by
  have key : ∀ {y y' : M ⊗[C] N' → ℝ}, y ∈ tensorSpectrum C M N' → y' ∈ tensorSpectrum C M N' →
      (fun t => y (tensorMapLeft f t)) = (fun t => y' (tensorMapLeft f t)) → ∀ t, y t ≤ y' t := by
    intro y y' hy hy' hyy t
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨t', ht'⟩ := exists_apply_sub_tensorMapLeft_le_of_denseRange f hd t (half_pos hε)
    have e : y (tensorMapLeft f t') = y' (tensorMapLeft f t') := congrFun hyy t'
    have a1 : y t ≤ max (y (tensorMapLeft f t')) (y (t - tensorMapLeft f t')) := apply_le_max_sub_of_mem_tensorSpectrum hy t _
    have a2 : y' (tensorMapLeft f t') ≤ max (y' t) (y' (tensorMapLeft f t' - t)) := apply_le_max_sub_of_mem_tensorSpectrum hy' _ t
    rw [← neg_sub, apply_neg_of_mem_tensorSpectrum hy'] at a2
    have b1 := ht' y hy
    have b2 := ht' y' hy'
    have := apply_nonneg_of_mem_tensorSpectrum hy' t
    rcases le_total (y (tensorMapLeft f t')) (y (t - tensorMapLeft f t')) with h | h
    · rw [max_eq_right h] at a1; linarith
    · rw [max_eq_left h] at a1
      rcases le_total (y' t) (y' (t - tensorMapLeft f t')) with h' | h'
      · rw [max_eq_right h'] at a2; linarith
      · rw [max_eq_left h'] at a2; linarith
  funext t
  exact le_antisymm (key h₁ h₂ h t) (key h₂ h₁ h.symm t)

theorem tensorSpectrumConnected_of_denseRange (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : L →ₐ[C] M) (hf : ∀ a, ‖f a‖ = ‖a‖) (hd : DenseRange f)
    (h : TensorSpectrumConnected C L) : TensorSpectrumConnected C M := by
  intro N' _ _ _
  refine isConnected_of_isPreconnected_fibers (f := fun y : M ⊗[C] N' → ℝ => fun t => y (tensorMapLeft f t))
    (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_ (h N') ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
    · intro hx; obtain ⟨y, hy, e⟩ := exists_comp_tensorMapLeft_eq_of_mem hAm f hf hx; exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact eq_of_comp_tensorMapLeft_eq_of_denseRange f hd h₁ h₂ ((Set.mem_singleton_iff.1 e₁).trans (Set.mem_singleton_iff.1 e₂).symm)

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end DenseRangeConnectedness

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [NormedAlgebra C M]

@[instance_reducible] noncomputable def normedAlgebraIntermediateField (C₁ : IntermediateField C M) : NormedAlgebra C₁ M where
  norm_smul_le c m := by rw [Algebra.smul_def, norm_mul]; rfl

attribute [local instance] normedAlgebraIntermediateField in
@[instance_reducible] noncomputable def normedAlgebraIntermediateFieldTower (C₁ : IntermediateField C M) (E : IntermediateField C₁ M) :
    NormedAlgebra C E :=
  { norm_smul_le := fun c m => by
      show ‖((c • m : E) : M)‖ ≤ ‖c‖ * ‖(m : M)‖
      rw [IntermediateField.coe_smul]; exact norm_smul_le c (m : M) }

theorem tensorSpectrumConnected_of_le (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) {K K' : IntermediateField C M} (h : K ≤ K')
    (hK' : TensorSpectrumConnected C K') : TensorSpectrumConnected C K :=
  isConnected_tensorSpectrum_of_isometry hAm (IntermediateField.inclusion h) (fun _ => rfl) hK'

variable (C M) in
def relativeAlgebraicClosure (S : Set M) : IntermediateField C M :=
  (algebraicClosure (IntermediateField.adjoin C S) M).restrictScalars C

theorem mem_relativeAlgebraicClosure_iff {S : Set M} {x : M} : x ∈ relativeAlgebraicClosure C M S ↔ IsAlgebraic (IntermediateField.adjoin C S) x :=
  mem_algebraicClosure_iff

set_option synthInstance.maxHeartbeats 400000 in
theorem isAlgClosed_relativeAlgebraicClosure [IsAlgClosed M] (S : Set M) : IsAlgClosed (relativeAlgebraicClosure C M S) :=
  (inferInstance : IsAlgClosure (IntermediateField.adjoin C S)
    (algebraicClosure (IntermediateField.adjoin C S) M)).isAlgClosed

theorem isAlgebraic_of_subfield_le {S T : Subfield M} (h : S ≤ T) {x : M} (hx : IsAlgebraic S x) :
    IsAlgebraic T x := by
  obtain ⟨q, hq, h0⟩ := hx
  refine ⟨q.map (Subfield.inclusion h), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hq
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map] at *
    exact h0

theorem isAlgebraic_iff_isAlgebraic_toSubfield {K : IntermediateField C M} {x : M} :
    IsAlgebraic K x ↔ IsAlgebraic K.toSubfield x := Iff.rfl

variable (C) in
def topologicalClosure (L : IntermediateField C M) : IntermediateField C M :=
  L.toSubfield.topologicalClosure.toIntermediateField
    (fun x => Subfield.le_topologicalClosure _ (L.algebraMap_mem x))

theorem le_topologicalClosure (L : IntermediateField C M) : L ≤ topologicalClosure C L := fun _ hx => subset_closure hx

theorem isCompleteAlgClosedBase_topologicalClosure {p : ℕ} (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) [CompleteSpace M] [IsAlgClosed M]
    (hC : IsCompleteAlgClosedBase p C) (L : IntermediateField C M) (hL : IsAlgClosed L) : IsCompleteAlgClosedBase p (topologicalClosure C L) where
  cpl := (isClosed_closure (s := (L : Set M))).completeSpace_coe
  um := inferInstance
  ac := by
    have := hCl M L.toSubfield (topologicalClosure C L).toSubfield hL rfl
    exact this
  chr := by
    have := hC.chr
    exact charP_of_injective_algebraMap (algebraMap C (topologicalClosure C L)).injective p
  onto r hr := by
    obtain ⟨c, hc⟩ := hC.onto r hr
    exact ⟨algebraMap C (topologicalClosure C L) c, by rw [norm_algebraMap', hc]⟩

theorem tensorSpectrumConnected_topologicalClosure (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (L : IntermediateField C M) (h : TensorSpectrumConnected C L) :
    TensorSpectrumConnected C (topologicalClosure C L) := by
  refine tensorSpectrumConnected_of_denseRange hAm (IntermediateField.inclusion (le_topologicalClosure L)) (fun _ => rfl) ?_ h
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy : (y : M) ∈ closure (L : Set M) := y.2
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨IntermediateField.inclusion (le_topologicalClosure L) ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hd⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
