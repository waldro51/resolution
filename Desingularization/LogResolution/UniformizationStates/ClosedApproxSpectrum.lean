module

public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnectedTower
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

section DirectedIntersectionConnected

namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Nonempty ι]

theorem isConnected_iInter_of_directed {K : ι → Set X} (hd : Directed (· ⊇ ·) K)
    (hc : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) : IsConnected (⋂ i, K i) := by
  have hcl : IsClosed (⋂ i, K i) := isClosed_iInter fun i => (hc i).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd
    (fun i => (hconn i).nonempty) hc (fun i => (hc i).isClosed), ?_⟩
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcov ⟨a, haI, haA⟩ ⟨b, hbI, hbB⟩
  by_contra hne
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hIc : IsCompact (⋂ i, K i) := (hc i₀).of_isClosed_subset hcl (Set.iInter_subset _ i₀)
  have hP := hIc.inter_right hA
  have hQ := hIc.inter_right hB
  have hPQ : Disjoint ((⋂ i, K i) ∩ A) ((⋂ i, K i) ∩ B) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact hne ⟨p, hp.1, hp.2, hq.2⟩
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hP hQ hPQ
  have hex : ∃ i, K i ⊆ U ∪ V := by
    by_contra hno
    push Not at hno
    have hL : (⋂ i, K i ∩ (U ∪ V)ᶜ).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
        (fun i => (hc i).inter_right (hU.union hV).isClosed_compl)
        (fun i => (hc i).isClosed.inter (hU.union hV).isClosed_compl)
      · intro i j
        obtain ⟨k, hki, hkj⟩ := hd i j
        exact ⟨k, Set.inter_subset_inter_left _ hki, Set.inter_subset_inter_left _ hkj⟩
      · intro i
        obtain ⟨q, hq, hq'⟩ := Set.not_subset.1 (hno i)
        exact ⟨q, hq, hq'⟩
    obtain ⟨q, hq⟩ := hL
    rw [Set.mem_iInter] at hq
    have hqI : q ∈ ⋂ i, K i := Set.mem_iInter.2 fun i => (hq i).1
    rcases hcov hqI with h | h
    · exact (hq i₀).2 (Or.inl (hPU ⟨hqI, h⟩))
    · exact (hq i₀).2 (Or.inr (hQV ⟨hqI, h⟩))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨q, -, hqU, hqV⟩ := (hconn i).isPreconnected U V hU hV hi
    ⟨a, Set.mem_iInter.1 haI i, hPU ⟨haI, haA⟩⟩ ⟨b, Set.mem_iInter.1 hbI i, hQV ⟨hbI, hbB⟩⟩
  exact Set.disjoint_left.1 hUV hqU hqV

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end DirectedIntersectionConnected

section AdjoinFinsetTensorInclusion

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped ENNReal

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

abbrev adjoinFinset (C : Type u) [NormedField C] [NormedAlgebra C N] (s : Finset N) : IntermediateField C N :=
  IntermediateField.adjoin C (s : Set N)

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem injective_tensorProductMap_of_injective {N₂ : Type u} [NormedField N₂] [NormedAlgebra C N₂] (f : N₂ →ₐ[C] N) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id C N')) := by
  have := Module.Flat.rTensor_preserves_injective_linearMap (M := N') f.toLinearMap hf
  exact this

variable (C N') in
noncomputable def adjoinFinsetTensorInclusion (s : Finset N) : adjoinFinset C s ⊗[C] N' →ₐ[C] N ⊗[C] N' :=
  Algebra.TensorProduct.map (adjoinFinset C s).val (AlgHom.id C N')

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem adjoinFinsetTensorInclusion_injective (s : Finset N) : Function.Injective (adjoinFinsetTensorInclusion C N' s) :=
  injective_tensorProductMap_of_injective _ (adjoinFinset C s).val.injective

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_adjoinFinsetTensorInclusion_eq_of_subset {s s' : Finset N} (h : s ⊆ s') (u : adjoinFinset C s ⊗[C] N') :
    ∃ u' : adjoinFinset C s' ⊗[C] N', adjoinFinsetTensorInclusion C N' s' u' = adjoinFinsetTensorInclusion C N' s u := by
  have hle : adjoinFinset C s ≤ adjoinFinset C s' := IntermediateField.adjoin.mono _ _ _ (by exact_mod_cast h)
  refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id C N') u, ?_⟩
  have := tensorProduct_funext_of_map_add (C := C) (f := fun u => adjoinFinsetTensorInclusion C N' s' (Algebra.TensorProduct.map
      (IntermediateField.inclusion hle) (AlgHom.id C N') u)) (g := fun u => adjoinFinsetTensorInclusion C N' s u)
    (fun a b => by simp) (fun a b => by simp) (fun a b => by simp [adjoinFinsetTensorInclusion])
  exact congrFun this u

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_adjoinFinsetTensorInclusion_eq (t : N ⊗[C] N') : ∃ (s : Finset N) (u : adjoinFinset C s ⊗[C] N'), adjoinFinsetTensorInclusion C N' s u = t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, 0, map_zero _⟩
  | tmul a b =>
    exact ⟨{a}, ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ ⊗ₜ b, by simp [adjoinFinsetTensorInclusion]⟩
  | add t t' ht ht' =>
    obtain ⟨s, u, rfl⟩ := ht
    obtain ⟨s', u', rfl⟩ := ht'
    obtain ⟨v, hv⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') Finset.subset_union_left u
    obtain ⟨v', hv'⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') (Finset.subset_union_right (s₁ := s)) u'
    exact ⟨s ∪ s', v + v', by rw [map_add, hv, hv']⟩

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_adjoinFinsetTensorInclusion_eq_pair (t t' : N ⊗[C] N') :
    ∃ (s : Finset N) (u u' : adjoinFinset C s ⊗[C] N'), adjoinFinsetTensorInclusion C N' s u = t ∧ adjoinFinsetTensorInclusion C N' s u' = t' := by
  classical
  obtain ⟨s, u, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq (C := C) t
  obtain ⟨s', u', rfl⟩ := exists_adjoinFinsetTensorInclusion_eq (C := C) t'
  obtain ⟨v, hv⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') Finset.subset_union_left u
  obtain ⟨v', hv'⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') (Finset.subset_union_right (s₁ := s)) u'
  exact ⟨s ∪ s', v, v', hv, hv'⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end AdjoinFinsetTensorInclusion

section ClosedApproxSpectrum

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped ENNReal

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

open Classical in
variable (C N') in
noncomputable def extendFromAdjoinFinset (s : Finset N) (p : (adjoinFinset C s ⊗[C] N' → ℝ) × (N ⊗[C] N' → ℝ≥0∞)) :
    N ⊗[C] N' → ℝ≥0∞ :=
  fun t => if h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t then ENNReal.ofReal (p.1 h.choose) else p.2 t

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem continuous_extendFromAdjoinFinset (s : Finset N) : Continuous (extendFromAdjoinFinset C N' s) := by
  classical
  refine continuous_pi fun t => ?_
  by_cases h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t
  · simp only [extendFromAdjoinFinset, dif_pos h]
    exact ENNReal.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
  · simp only [extendFromAdjoinFinset, dif_neg h]
    exact (continuous_apply t).comp continuous_snd

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem extendFromAdjoinFinset_apply_adjoinFinsetTensorInclusion (s : Finset N) (p : (adjoinFinset C s ⊗[C] N' → ℝ) × (N ⊗[C] N' → ℝ≥0∞)) (u : adjoinFinset C s ⊗[C] N') :
    extendFromAdjoinFinset C N' s p (adjoinFinsetTensorInclusion C N' s u) = ENNReal.ofReal (p.1 u) := by
  have h : ∃ u', adjoinFinsetTensorInclusion C N' s u' = adjoinFinsetTensorInclusion C N' s u := ⟨u, rfl⟩
  simp only [extendFromAdjoinFinset, dif_pos h]
  rw [adjoinFinsetTensorInclusion_injective s h.choose_spec]

variable (C N') in
noncomputable def closedApproxSpectrum (s : Finset N) : Set (N ⊗[C] N' → ℝ≥0∞) :=
  extendFromAdjoinFinset C N' s '' (tensorSpectrum C (adjoinFinset C s) N' ×ˢ Set.univ)

theorem isConnected_closedApproxSpectrum (s : Finset N) (h : IsConnected (tensorSpectrum C (adjoinFinset C s) N')) :
    IsConnected (closedApproxSpectrum C N' s) := by
  refine (h.prod ⟨Set.univ_nonempty, ?_⟩).image _ (continuous_extendFromAdjoinFinset s).continuousOn
  rw [← Set.pi_univ]
  exact isPreconnected_univ_pi fun _ => isPreconnected_univ

theorem isCompact_closedApproxSpectrum (s : Finset N) : IsCompact (closedApproxSpectrum C N' s) :=
  (isCompact_tensorSpectrum.prod isCompact_univ).image (continuous_extendFromAdjoinFinset s)

theorem exists_mem_tensorSpectrum_of_mem_closedApproxSpectrum {s : Finset N} {z : N ⊗[C] N' → ℝ≥0∞} (hz : z ∈ closedApproxSpectrum C N' s) :
    ∃ w ∈ tensorSpectrum C (adjoinFinset C s) N', ∀ u, z (adjoinFinsetTensorInclusion C N' s u) = ENNReal.ofReal (w u) := by
  obtain ⟨⟨w, z'⟩, ⟨hw, -⟩, rfl⟩ := hz
  exact ⟨w, hw, fun u => extendFromAdjoinFinset_apply_adjoinFinsetTensorInclusion s _ u⟩

theorem ofReal_comp_mem_closedApproxSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (s : Finset N) :
    (fun t => ENNReal.ofReal (x t)) ∈ closedApproxSpectrum C N' s := by
  classical
  refine ⟨(fun u => x (adjoinFinsetTensorInclusion C N' s u), fun t => ENNReal.ofReal (x t)), ⟨comp_tensorMapLeft_mem_tensorSpectrum (adjoinFinset C s).val
    (fun a => rfl) hx, Set.mem_univ _⟩, ?_⟩
  funext t
  by_cases h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t
  · simp only [extendFromAdjoinFinset, dif_pos h]
    rw [h.choose_spec]
  · simp only [extendFromAdjoinFinset, dif_neg h]

theorem closedApproxSpectrum_subset_of_subset {s s' : Finset N} (hss : s ⊆ s') : closedApproxSpectrum C N' s' ⊆ closedApproxSpectrum C N' s := by
  classical
  intro z hz
  obtain ⟨w, hw, hzw⟩ := exists_mem_tensorSpectrum_of_mem_closedApproxSpectrum hz
  have hle : adjoinFinset C s ≤ adjoinFinset C s' := IntermediateField.adjoin.mono _ _ _ (by exact_mod_cast hss)
  let j := Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id C N')
  have hj : ∀ u, adjoinFinsetTensorInclusion C N' s' (j u) = adjoinFinsetTensorInclusion C N' s u := by
    intro u
    have := tensorProduct_funext_of_map_add (C := C) (f := fun u => adjoinFinsetTensorInclusion C N' s' (j u)) (g := fun u => adjoinFinsetTensorInclusion C N' s u)
      (fun a b => by simp) (fun a b => by simp) (fun a b => by simp [adjoinFinsetTensorInclusion, j])
    exact congrFun this u
  refine ⟨(fun u => w (j u), z), ⟨comp_tensorMapLeft_mem_tensorSpectrum (IntermediateField.inclusion hle) (fun a => rfl) hw,
    Set.mem_univ _⟩, ?_⟩
  funext t
  by_cases h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t
  · simp only [extendFromAdjoinFinset, dif_pos h]
    have := hzw (j h.choose)
    rw [hj, h.choose_spec] at this
    exact this.symm
  · simp only [extendFromAdjoinFinset, dif_neg h]

theorem isConnected_tensorSpectrum_of_adjoinFinset (h : ∀ s : Finset N, TensorSpectrumConnected C (adjoinFinset C s)) :
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C N N') := by
  intro N' _ _ _
  have hI : IsConnected (⋂ s : Finset N, closedApproxSpectrum C N' s) := by
    refine isConnected_iInter_of_directed ?_ (fun s => isCompact_closedApproxSpectrum s) (fun s => isConnected_closedApproxSpectrum s (h s N'))
    intro s s'
    classical
    exact ⟨s ∪ s', closedApproxSpectrum_subset_of_subset Finset.subset_union_left, closedApproxSpectrum_subset_of_subset Finset.subset_union_right⟩
  have hfin : ∀ z ∈ ⋂ s : Finset N, closedApproxSpectrum C N' s, ∀ t, z t ≠ ∞ := by
    intro z hz t
    obtain ⟨s, u, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq (C := C) (N' := N') t
    obtain ⟨w, -, hw⟩ := exists_mem_tensorSpectrum_of_mem_closedApproxSpectrum (Set.mem_iInter.1 hz s)
    rw [hw]; exact ENNReal.ofReal_ne_top
  have hX : tensorSpectrum C N N' = (fun z : N ⊗[C] N' → ℝ≥0∞ => fun t => (z t).toReal) ''
      ⋂ s : Finset N, closedApproxSpectrum C N' s := by
    ext x
    constructor
    · intro hx
      refine ⟨fun t => ENNReal.ofReal (x t), Set.mem_iInter.2 fun s => ofReal_comp_mem_closedApproxSpectrum hx s, ?_⟩
      funext t
      exact ENNReal.toReal_ofReal (apply_nonneg_of_mem_tensorSpectrum hx t)
    · rintro ⟨z, hz, rfl⟩
      have key : ∀ (s : Finset N), ∃ w ∈ tensorSpectrum C (adjoinFinset C s) N', ∀ u,
          (z (adjoinFinsetTensorInclusion C N' s u)).toReal = w u := by
        intro s
        obtain ⟨w, hw, hzw⟩ := exists_mem_tensorSpectrum_of_mem_closedApproxSpectrum (Set.mem_iInter.1 hz s)
        exact ⟨w, hw, fun u => by rw [hzw, ENNReal.toReal_ofReal (apply_nonneg_of_mem_tensorSpectrum hw u)]⟩
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · obtain ⟨s, u, u', rfl, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq_pair (C := C) (N' := N') a b
        obtain ⟨w, hw, hzw⟩ := key s
        simp only [← map_mul, hzw, apply_mul_of_mem_tensorSpectrum hw]
      · obtain ⟨s, u, u', rfl, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq_pair (C := C) (N' := N') a b
        obtain ⟨w, hw, hzw⟩ := key s
        simp only [← map_add, hzw]
        exact apply_add_le_max_of_mem_tensorSpectrum hw u u'
      · classical
        obtain ⟨w, hw, hzw⟩ := key {a}
        have ha : a ∈ adjoinFinset C ({a} : Finset N) := IntermediateField.subset_adjoin _ _ (by simp)
        have e : a ⊗ₜ[C] b = adjoinFinsetTensorInclusion C N' {a} (⟨a, ha⟩ ⊗ₜ b) := by simp [adjoinFinsetTensorInclusion]
        simp only [e, hzw, apply_tmul_of_mem_tensorSpectrum hw]
        rfl
  rw [hX]
  refine hI.image _ (continuousOn_pi.2 fun t => ?_)
  exact ENNReal.continuousOn_toReal.comp (continuous_apply t).continuousOn
    (fun z hz => hfin z hz t)

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end ClosedApproxSpectrum
