module

public import Desingularization.LogResolution.AdditivePolynomials.MonomialSubstitutionOrder

@[expose] public section

section CombinationSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) (L : Subring P)

def combinationSubring : Subring P where
  carrier := {x | ∃ (ι : Type) (_ : Fintype ι) (c : ι → K') (g : ι → L), x = ∑ i, (c i : P) * g i}
  zero_mem' := ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩
  one_mem' := ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨ι, _, c, g, rfl⟩ ⟨ι', _, c', g', rfl⟩
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim g g', by simp [Fintype.sum_sum_type]⟩
  neg_mem' := by
    rintro _ ⟨ι, _, c, g, rfl⟩
    exact ⟨ι, inferInstance, fun i => -c i, g, by simp [Finset.sum_neg_distrib, neg_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨ι, _, c, g, rfl⟩ ⟨ι', _, c', g', rfl⟩
    refine ⟨ι × ι', inferInstance, fun q => c q.1 * c' q.2, fun q => g q.1 * g' q.2, ?_⟩
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast; ring

lemma combinationSubring_eq_closure : combinationSubring K' L = Subring.closure ((K' : Set P) ∪ (L : Set P)) := by
  apply le_antisymm
  · rintro _ ⟨ι, _, c, g, rfl⟩
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _
      (Subring.subset_closure (Or.inl (c i).2)) (Subring.subset_closure (Or.inr (g i).2))
  · refine Subring.closure_le.2 fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨Unit, inferInstance, fun _ => ⟨x, hx⟩, fun _ => 1, by simp⟩
    · exact ⟨Unit, inferInstance, fun _ => 1, fun _ => ⟨x, hx⟩, by simp⟩

variable {K' L}
variable (d : K' →+* K')

def IsIsometricOnCombinations : Prop := ∀ (ι : Type) [Fintype ι] (c : ι → K') (g : ι → L),
  ‖∑ i, (d (c i) : P) * g i‖ = ‖∑ i, (c i : P) * g i‖

variable {d}

lemma sum_map_mul_eq_of_sum_mul_eq (hd : IsIsometricOnCombinations (L := L) d) {ι ι' : Type} [Fintype ι] [Fintype ι'] (c : ι → K') (g : ι → L)
    (c' : ι' → K') (g' : ι' → L) (h : ∑ i, (c i : P) * g i = ∑ i, (c' i : P) * g' i) :
    ∑ i, (d (c i) : P) * g i = ∑ i, (d (c' i) : P) * g' i := by
  have h0 := hd (ι ⊕ ι') (Sum.elim c (fun i => -c' i)) (Sum.elim g g')
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_neg, Subfield.coe_neg,
    neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, h, sub_self, norm_zero, norm_eq_zero] at h0
  exact sub_eq_zero.1 h0

open Classical in
noncomputable def mapCoeffsOnCombination (L : Subring P) (d : K' →+* K') (x : P) : P :=
  if h : ∃ y, ∃ (ι : Type) (_ : Fintype ι) (c : ι → K') (g : ι → L),
      x = ∑ i, (c i : P) * g i ∧ y = ∑ i, (d (c i) : P) * g i then h.choose else 0

lemma mapCoeffsOnCombination_sum_mul (hd : IsIsometricOnCombinations (L := L) d) {ι : Type} [Fintype ι] (c : ι → K') (g : ι → L) :
    mapCoeffsOnCombination L d (∑ i, (c i : P) * g i) = ∑ i, (d (c i) : P) * g i := by
  have h : ∃ y, ∃ (ι' : Type) (_ : Fintype ι') (c' : ι' → K') (g' : ι' → L),
      ∑ i, (c i : P) * g i = ∑ i, (c' i : P) * g' i ∧ y = ∑ i, (d (c' i) : P) * g' i :=
    ⟨_, ι, inferInstance, c, g, rfl, rfl⟩
  rw [mapCoeffsOnCombination, dif_pos h]
  obtain ⟨ι', _, c', g', h1, h2⟩ := h.choose_spec
  rw [h2]; exact (sum_map_mul_eq_of_sum_mul_eq hd c g c' g' h1).symm

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}
  {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d)
include hd

lemma mapCoeffsOnCombination_mem {x : P} (hx : x ∈ combinationSubring K' L) : mapCoeffsOnCombination L d x ∈ combinationSubring K' L := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  rw [mapCoeffsOnCombination_sum_mul hd]; exact ⟨ι, inferInstance, fun i => d (c i), g, rfl⟩

lemma mapCoeffsOnCombination_add {x y : P} (hx : x ∈ combinationSubring K' L) (hy : y ∈ combinationSubring K' L) :
    mapCoeffsOnCombination L d (x + y) = mapCoeffsOnCombination L d x + mapCoeffsOnCombination L d y := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  obtain ⟨ι', _, c', g', rfl⟩ := hy
  have e : ∑ i, (c i : P) * g i + ∑ i, (c' i : P) * g' i =
      ∑ i : ι ⊕ ι', ((Sum.elim c c' i : K') : P) * (Sum.elim g g' i : L) := by
    simp [Fintype.sum_sum_type]
  rw [e, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd]; simp [Fintype.sum_sum_type]

lemma mapCoeffsOnCombination_neg {x : P} (hx : x ∈ combinationSubring K' L) : mapCoeffsOnCombination L d (-x) = -mapCoeffsOnCombination L d x := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  have e : -∑ i, (c i : P) * g i = ∑ i, ((-c i : K') : P) * g i := by
    simp [Finset.sum_neg_distrib]
  rw [e, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd]; simp [Finset.sum_neg_distrib]

lemma mapCoeffsOnCombination_sub {x y : P} (hx : x ∈ combinationSubring K' L) (hy : y ∈ combinationSubring K' L) :
    mapCoeffsOnCombination L d (x - y) = mapCoeffsOnCombination L d x - mapCoeffsOnCombination L d y := by
  rw [sub_eq_add_neg, mapCoeffsOnCombination_add hd hx ((combinationSubring K' L).neg_mem hy), mapCoeffsOnCombination_neg hd hy, ← sub_eq_add_neg]

lemma mapCoeffsOnCombination_mul {x y : P} (hx : x ∈ combinationSubring K' L) (hy : y ∈ combinationSubring K' L) :
    mapCoeffsOnCombination L d (x * y) = mapCoeffsOnCombination L d x * mapCoeffsOnCombination L d y := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  obtain ⟨ι', _, c', g', rfl⟩ := hy
  have e : (∑ i, (c i : P) * g i) * ∑ i, (c' i : P) * g' i =
      ∑ q : ι × ι', ((c q.1 * c' q.2 : K') : P) * (g q.1 * g' q.2 : L) := by
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast; ring
  rw [e, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  simp only [map_mul]; push_cast; ring

lemma mapCoeffsOnCombination_coe_scalar (k : K') : mapCoeffsOnCombination L d (k : P) = d k := by
  have e : (k : P) = ∑ _i : Unit, (k : P) * ((1 : L) : P) := by simp
  rw [e, mapCoeffsOnCombination_sum_mul hd]; simp

lemma mapCoeffsOnCombination_coe_invariant (g : L) : mapCoeffsOnCombination L d (g : P) = g := by
  have e : (g : P) = ∑ _i : Unit, ((1 : K') : P) * (g : P) := by simp
  rw [e, mapCoeffsOnCombination_sum_mul hd]; simp

lemma mapCoeffsOnCombination_one : mapCoeffsOnCombination L d 1 = 1 := by simpa using mapCoeffsOnCombination_coe_scalar hd (1 : K')

lemma norm_mapCoeffsOnCombination {x : P} (hx : x ∈ combinationSubring K' L) : ‖mapCoeffsOnCombination L d x‖ = ‖x‖ := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  rw [mapCoeffsOnCombination_sum_mul hd]; exact hd ι c g

lemma mapCoeffsOnCombination_mapCoeffsOnCombination {d' : K' →+* K'} (hd' : IsIsometricOnCombinations (L := L) d') (hdd : ∀ k, d (d' k) = k) {x : P}
    (hx : x ∈ combinationSubring K' L) : mapCoeffsOnCombination L d (mapCoeffsOnCombination L d' x) = x := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  rw [mapCoeffsOnCombination_sum_mul hd', mapCoeffsOnCombination_sum_mul hd]; simp [hdd]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end CombinationSubring

section CombinationClosure

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

abbrev combinationClosure (K' : Subfield P) (L : Subring P) : Subring P := (combinationSubring K' L).topologicalClosure

def toCombinationClosure (K' : Subfield P) (L : Subring P) : combinationSubring K' L → combinationClosure K' L :=
  fun x => ⟨x.1, (combinationSubring K' L).le_topologicalClosure x.2⟩

lemma isUniformInducing_toCombinationClosure : IsUniformInducing (toCombinationClosure K' L) := by
  have h1 : IsUniformInducing (Subtype.val : combinationClosure K' L → P) := isUniformInducing_val _
  rw [← h1.of_comp_iff]
  exact isUniformInducing_val _

lemma denseRange_toCombinationClosure : DenseRange (toCombinationClosure K' L) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono (fun x (hx : x ∈ (combinationSubring K' L : Set P)) => ?_) y.2
  exact ⟨toCombinationClosure K' L ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

variable {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d)

noncomputable def combinationMap (L : Subring P) (d : K' →+* K') : combinationSubring K' L → P := fun x => mapCoeffsOnCombination L d x.1

include hd in
lemma uniformContinuous_combinationMap : UniformContinuous (combinationMap L d) := by
  refine Isometry.uniformContinuous (Isometry.of_dist_eq fun x y => ?_)
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, combinationMap, combinationMap, ← mapCoeffsOnCombination_sub hd x.2 y.2,
    norm_mapCoeffsOnCombination hd ((combinationSubring K' L).sub_mem x.2 y.2)]

variable [CompleteSpace P]

noncomputable def continuousExtension (L : Subring P) (d : K' →+* K') : combinationClosure K' L → P :=
  (isUniformInducing_toCombinationClosure.isDenseInducing denseRange_toCombinationClosure).extend (combinationMap L d)

include hd in
lemma continuousExtension_toCombinationClosure (x : combinationSubring K' L) : continuousExtension L d (toCombinationClosure K' L x) = mapCoeffsOnCombination L d x.1 :=
  uniformly_extend_of_ind isUniformInducing_toCombinationClosure denseRange_toCombinationClosure (uniformContinuous_combinationMap hd) x

include hd in
lemma continuous_continuousExtension : Continuous (continuousExtension L d) :=
  (uniformContinuous_uniformly_extend isUniformInducing_toCombinationClosure denseRange_toCombinationClosure (uniformContinuous_combinationMap hd)).continuous

include hd in
lemma continuousExtension_mem (y : combinationClosure K' L) : continuousExtension L d y ∈ combinationClosure K' L := by
  refine isClosed_property (p := fun y => continuousExtension L d y ∈ combinationClosure K' L) denseRange_toCombinationClosure ?_ (fun a => ?_) y
  · exact (Subring.isClosed_topologicalClosure _).preimage (continuous_continuousExtension hd)
  · rw [continuousExtension_toCombinationClosure hd]; exact (combinationSubring K' L).le_topologicalClosure (mapCoeffsOnCombination_mem hd a.2)

include hd in
lemma norm_continuousExtension (y : combinationClosure K' L) : ‖continuousExtension L d y‖ = ‖(y : P)‖ := by
  refine isClosed_property (p := fun y : combinationClosure K' L => ‖continuousExtension L d y‖ = ‖(y : P)‖) denseRange_toCombinationClosure ?_ (fun a => ?_) y
  · exact isClosed_eq (continuous_norm.comp (continuous_continuousExtension hd)) (continuous_norm.comp continuous_subtype_val)
  · rw [continuousExtension_toCombinationClosure hd]; exact norm_mapCoeffsOnCombination hd a.2

include hd in
lemma continuousExtension_add (y z : combinationClosure K' L) : continuousExtension L d (y + z) = continuousExtension L d y + continuousExtension L d z := by
  refine isClosed_property2 (p := fun y z : combinationClosure K' L => continuousExtension L d (y + z) = continuousExtension L d y + continuousExtension L d z)
    denseRange_toCombinationClosure ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_continuousExtension hd).comp continuous_add)
      (((continuous_continuousExtension hd).comp continuous_fst).add ((continuous_continuousExtension hd).comp continuous_snd))
  · have : toCombinationClosure K' L a + toCombinationClosure K' L b = toCombinationClosure K' L (a + b) := rfl
    rw [this, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd]; exact mapCoeffsOnCombination_add hd a.2 b.2

include hd in
lemma continuousExtension_mul (y z : combinationClosure K' L) : continuousExtension L d (y * z) = continuousExtension L d y * continuousExtension L d z := by
  refine isClosed_property2 (p := fun y z : combinationClosure K' L => continuousExtension L d (y * z) = continuousExtension L d y * continuousExtension L d z)
    denseRange_toCombinationClosure ?_ (fun a b => ?_) y z
  · exact isClosed_eq ((continuous_continuousExtension hd).comp continuous_mul)
      (((continuous_continuousExtension hd).comp continuous_fst).mul ((continuous_continuousExtension hd).comp continuous_snd))
  · have : toCombinationClosure K' L a * toCombinationClosure K' L b = toCombinationClosure K' L (a * b) := rfl
    rw [this, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd, continuousExtension_toCombinationClosure hd]; exact mapCoeffsOnCombination_mul hd a.2 b.2

include hd in
lemma continuousExtension_one : continuousExtension L d 1 = 1 := by
  have : (1 : combinationClosure K' L) = toCombinationClosure K' L 1 := rfl
  rw [this, continuousExtension_toCombinationClosure hd]; exact mapCoeffsOnCombination_one hd

noncomputable def closureExtensionHom (hd : IsIsometricOnCombinations (L := L) d) : combinationClosure K' L →+* combinationClosure K' L where
  toFun y := ⟨continuousExtension L d y, continuousExtension_mem hd y⟩
  map_one' := Subtype.ext (continuousExtension_one hd)
  map_mul' y z := Subtype.ext (continuousExtension_mul hd y z)
  map_zero' := by
    have h := continuousExtension_add hd 0 0
    rw [add_zero] at h
    exact Subtype.ext (left_eq_add.1 h)
  map_add' y z := Subtype.ext (continuousExtension_add hd y z)

lemma continuous_closureExtensionHom : Continuous (closureExtensionHom hd) :=
  Continuous.subtype_mk (continuous_continuousExtension hd) _

lemma closureExtensionHom_toCombinationClosure (x : combinationSubring K' L) : (closureExtensionHom hd (toCombinationClosure K' L x) : P) = mapCoeffsOnCombination L d x.1 := continuousExtension_toCombinationClosure hd x

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end CombinationClosure

section ClosureExtensionEquiv

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {L : Subring P}

lemma closureExtensionHom_comp {d d' : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (hd' : IsIsometricOnCombinations (L := L) d')
    (hdd : ∀ k, d (d' k) = k) : (closureExtensionHom hd).comp (closureExtensionHom hd') = RingHom.id _ := by
  ext1 y
  rw [RingHom.comp_apply, RingHom.id_apply]
  refine isClosed_property (p := fun y => closureExtensionHom hd (closureExtensionHom hd' y) = y) denseRange_toCombinationClosure ?_ (fun a => ?_) y
  · exact isClosed_eq ((continuous_closureExtensionHom hd).comp (continuous_closureExtensionHom hd')) continuous_id
  · apply Subtype.ext
    have h1 : closureExtensionHom hd' (toCombinationClosure K' L a) = toCombinationClosure K' L ⟨mapCoeffsOnCombination L d' a.1, mapCoeffsOnCombination_mem hd' a.2⟩ :=
      Subtype.ext (closureExtensionHom_toCombinationClosure hd' a)
    show (closureExtensionHom hd (closureExtensionHom hd' (toCombinationClosure K' L a)) : P) = a.1
    rw [h1, closureExtensionHom_toCombinationClosure hd]
    exact mapCoeffsOnCombination_mapCoeffsOnCombination hd hd' hdd a.2

noncomputable def closureExtensionEquiv (d : K' ≃+* K') (hd : IsIsometricOnCombinations (L := L) (d : K' →+* K'))
    (hd' : IsIsometricOnCombinations (L := L) (d.symm : K' →+* K')) : combinationClosure K' L ≃+* combinationClosure K' L :=
  RingEquiv.ofRingHom (closureExtensionHom hd) (closureExtensionHom hd') (closureExtensionHom_comp hd hd' fun k => d.apply_symm_apply k)
    (closureExtensionHom_comp hd' hd fun k => d.symm_apply_apply k)

lemma norm_closureExtensionHom {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) :
    ‖(closureExtensionHom hd y : P)‖ = ‖(y : P)‖ := norm_continuousExtension hd y

lemma closureExtensionHom_of_eq_scalar {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) (k : K') (hy : (y : P) = k) :
    (closureExtensionHom hd y : P) = d k := by
  have hm : (k : P) ∈ combinationSubring K' L := by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inl k.2)
  have hy' : y = toCombinationClosure K' L ⟨k, hm⟩ := Subtype.ext hy
  rw [hy', closureExtensionHom_toCombinationClosure hd]
  exact mapCoeffsOnCombination_coe_scalar hd k

lemma closureExtensionHom_of_eq_invariant {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) (g : L) (hy : (y : P) = g) :
    (closureExtensionHom hd y : P) = g := by
  have hm : (g : P) ∈ combinationSubring K' L := by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inr g.2)
  have hy' : y = toCombinationClosure K' L ⟨g, hm⟩ := Subtype.ext hy
  rw [hy', closureExtensionHom_toCombinationClosure hd]
  exact mapCoeffsOnCombination_coe_invariant hd g

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

theorem ringHom_ext_of_isometry (A : Subring P) (hA : (A : Set P) = closure (combinationSubring K' L : Set P)) (φ φ' : A →+* A)
    (hφ : ∀ y, ‖(φ y : P)‖ = ‖(y : P)‖) (hφ' : ∀ y, ‖(φ' y : P)‖ = ‖(y : P)‖)
    (hK : ∀ y : A, (y : P) ∈ K' → φ y = φ' y) (hL : ∀ y : A, (y : P) ∈ L → φ y = φ' y) : φ = φ' := by
  have hsub : ∀ x ∈ combinationSubring K' L, x ∈ A := fun x hx => by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure hx
  let e : combinationSubring K' L → A := fun x => ⟨x.1, hsub _ x.2⟩
  have hden : DenseRange e := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have hy : (y : P) ∈ closure (combinationSubring K' L : Set P) := by
      rw [← hA]
      exact y.2
    refine closure_mono (fun x (hx : x ∈ (combinationSubring K' L : Set P)) => ?_) hy
    exact ⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hc : ∀ ψ : A →+* A, (∀ y, ‖(ψ y : P)‖ = ‖(y : P)‖) → Continuous ψ := fun ψ hψ => by
    refine (Isometry.of_dist_eq fun x y => ?_).continuous
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := hψ (x - y)
    rw [map_sub] at h1
    simpa using h1
  ext1 y
  refine isClosed_property (p := fun y => φ y = φ' y) hden
    (isClosed_eq (hc φ hφ) (hc φ' hφ')) (fun a => ?_) y
  obtain ⟨x, hx⟩ := a
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  have hcm : ∀ i, ((c i : K') : P) ∈ A := fun i => hsub _ (by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inl (c i).2))
  have hgm : ∀ i, ((g i : L) : P) ∈ A := fun i => hsub _ (by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inr (g i).2))
  have he : e ⟨_, ⟨ι, inferInstance, c, g, rfl⟩⟩ = ∑ i, (⟨_, hcm i⟩ : A) * ⟨_, hgm i⟩ := by
    apply Subtype.ext
    simp [e]
  show φ (e _) = φ' (e _)
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, hK _ (c i).2, hL _ (g i).2]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end ClosureExtensionEquiv

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def IsSupportedBelow (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (IsSupportedBelow j I) := by unfold IsSupportedBelow; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrictBase (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

noncomputable def restrictFiber (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma restrictBase_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrictBase hj I m = I (Fin.castLE hj m) := rfl

lemma restrictFiber_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : restrictFiber I m = I m.1 := rfl

lemma mapDomain_castLE_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩
    exact h y.2

lemma mapDomain_val_apply (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩
    exact h y.2

lemma mapDomain_restrictBase_add_mapDomain_val (hj : j ≤ n) (I : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) + Finsupp.mapDomain Subtype.val (restrictFiber (j := j) I) = I := by
  ext x
  rw [Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_val_apply]
  by_cases h : (x : ℕ) < j
  · rw [dif_pos h, dif_neg (by omega), add_zero, restrictBase_apply]; rfl
  · rw [dif_neg h, dif_pos (by omega), zero_add, restrictFiber_apply]

lemma mapDomain_restrictBase (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsSupportedBelow j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrictBase_mapDomain (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m
  rw [restrictBase_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma isSupportedBelow_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsSupportedBelow j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at this
  obtain ⟨a, _, rfl⟩ := this
  exact a.2

lemma prod_X_castLE_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_X_castLE (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (baseToAll hj f) = if IsSupportedBelow j I then coeff (restrictBase hj I) f else 0 := by
  classical
  unfold baseToAll
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE_eq_monomial, coeff_monomial]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrictBase hj I)]
    · rw [if_pos (mapDomain_restrictBase hj hI)]
    · intro d hd
      rw [if_neg]
      intro h
      apply hd
      rw [← h, restrictBase_mapDomain]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    rintro rfl
    exact hI (isSupportedBelow_mapDomain_castLE hj d)

lemma coeff_mapDomain_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (baseToAll hj f) = coeff d f := by
  rw [coeff_baseToAll, if_pos (isSupportedBelow_mapDomain_castLE hj d), restrictBase_mapDomain]

noncomputable def baseInclusionAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := substAlgHom (hasSubst_X_castLE (P := P) hj)

lemma baseInclusionAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseInclusionAlgHom hj f = baseToAll hj f := by
  rw [baseInclusionAlgHom, coe_substAlgHom]; rfl

lemma baseToAll_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f * g) = baseToAll hj f * baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, map_mul, baseInclusionAlgHom_apply, baseInclusionAlgHom_apply]

lemma baseToAll_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f + g) = baseToAll hj f + baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, map_add, baseInclusionAlgHom_apply, baseInclusionAlgHom_apply]

lemma baseToAll_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f - g) = baseToAll hj f - baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, map_sub, baseInclusionAlgHom_apply, baseInclusionAlgHom_apply]

lemma baseToAll_C (hj : j ≤ n) (c : P) : baseToAll hj (C c) = C c := by
  rw [← baseInclusionAlgHom_apply]
  have : (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c := rfl
  rw [this, AlgHom.commutes]; rfl

lemma norm_coeff_baseToAll_le (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (baseToAll hj f)‖ ≤ C := by
  rw [coeff_baseToAll]
  split_ifs
  · exact hf _
  · simpa using hC

lemma hasBoundedCoeffs_baseToAll (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_baseToAll_le hj f I _ (le_max_right _ _)
    fun d => (hC d).trans (le_max_left _ _)⟩

lemma supNorm_baseToAll (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_baseToAll_le hj f I _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_mapDomain_baseToAll hj f d]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_baseToAll hj hf) _

lemma coeff_eq_coeff_mapDomain_add_mapDomain (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (fiberCoeff hj F I) = coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma fiberCoeff_baseToAll_zero (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : fiberCoeff hj (baseToAll hj f) 0 = f := by
  ext J
  rw [coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero, coeff_mapDomain_baseToAll]

lemma baseToAll_fiberCoeff_zero_of_varsSubset (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    baseToAll hj (fiberCoeff hj F 0) = F := by
  ext I
  rw [coeff_baseToAll]
  split_ifs with hI
  · rw [coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero, mapDomain_restrictBase hj hI]
  · by_contra h
    apply hI
    intro m hm
    exact hF I (Ne.symm h) m hm

lemma eq_of_baseToAll_eq (hj : j ≤ n) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : baseToAll hj f = baseToAll hj g) : f = g := by
  rw [← fiberCoeff_baseToAll_zero hj f, ← fiberCoeff_baseToAll_zero hj g, h]

lemma fiberCoeff_add (hj : j ≤ n) (F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (F + G) I = fiberCoeff hj F I + fiberCoeff hj G I := by
  ext J
  simp [coeff_eq_coeff_mapDomain_add_mapDomain]

lemma fiberCoeff_C_zero (hj : j ≤ n) (c : P) : fiberCoeff hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) 0 = C c := by
  rw [← baseToAll_C hj c, fiberCoeff_baseToAll_zero]

lemma fiberCoeff_X_castLE_zero (hj : j ≤ n) (m : Fin j) : fiberCoeff hj (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) 0 = X m := by
  have : (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (X m) := by
    unfold baseToAll
    rw [subst_X (hasSubst_X_castLE hj)]
  rw [this, fiberCoeff_baseToAll_zero]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
