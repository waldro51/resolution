module

public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower

@[expose] public section

section CoefficientMapAlgHom

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientMaps
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k P Q F : Type u} [Field k] [NormedField P] [Algebra k P] [NormedField Q] [Algebra k Q]
  [Field F] [Algebra k F] {σ : Type}

noncomputable def mapCoeffAlgHom (i : P →ₐ[k] Q) (Φ : F →ₐ[k] MvPowerSeries σ P) : F →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp Φ.toRingHom with
    commutes' := fun c => by
      show MvPowerSeries.map (i : P →+* Q) (Φ (algebraMap k F c)) = _
      rw [Φ.commutes]
      ext I
      simp [MvPowerSeries.algebraMap_apply] }

theorem mapCoeffAlgHom_apply (i : P →ₐ[k] Q) (Φ : F →ₐ[k] MvPowerSeries σ P) (h : F) :
    mapCoeffAlgHom i Φ h = MvPowerSeries.map (i : P →+* Q) (Φ h) := rfl

theorem isVirtualCoordinates_mapCoeffAlgHom (p : ℕ) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (η : F →ₐ[k] P)
    (Φ : F →ₐ[k] MvPowerSeries σ P) (h : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (i.comp η) (mapCoeffAlgHom i Φ) where
  const h' := by
    rw [mapCoeffAlgHom_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.const]; rfl
  contr h' I := by
    rw [mapCoeffAlgHom_apply, MvPowerSeries.coeff_map]
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [RingHom.coe_coe, hi, hi]; exact h.contr h' I
  gen N m c hc := by
    obtain ⟨r, hh, a, ha, he⟩ := h.gen N m c hc
    refine ⟨r, hh, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
    · simp only [AlgHom.coe_comp, Function.comp_apply, hi]; exact ha s
    · classical
      have := he I hI
      have e1 : coeff I (∑ s, i (a s) • mapCoeffAlgHom i Φ (hh s)) = i (coeff I (∑ s, a s • Φ (hh s))) := by
        simp [map_sum, mapCoeffAlgHom_apply, MvPowerSeries.coeff_map]
      rw [e1, this, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs <;> simp

theorem varsSubset_map (i : P →+* Q) (S : Set σ) (f : MvPowerSeries σ P) (h : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (MvPowerSeries.map i f) := by
  intro I hI m hm
  refine h I ?_ m hm
  intro h0
  apply hI
  rw [MvPowerSeries.coeff_map, h0, map_zero]

theorem restrictToFiber_map {n j : ℕ} (i : P →+* Q) (f : MvPowerSeries (Fin n) P) :
    restrictToFiber (j := j) (MvPowerSeries.map i f) = MvPowerSeries.map i (restrictToFiber (j := j) f) := by
  ext I
  rw [MvPowerSeries.coeff_map]
  rfl

end
end Desingularization.LogResolution.DeckTransformations.CoefficientMaps

end CoefficientMapAlgHom

section BaseChangeSpanImage

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientMaps
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {σ τ : Type}

theorem mvPowerSeries_map_smul (i : P →+* Q) (a : P) (x : MvPowerSeries τ P) :
    MvPowerSeries.map i (a • x) = i a • MvPowerSeries.map i x := by
  ext I
  simp [MvPowerSeries.coeff_map]

theorem map_mem_span_range_map {ι' : Type*} (i : P →+* Q) (f : ι' → MvPowerSeries τ P) (x : MvPowerSeries τ P)
    (hx : x ∈ Submodule.span P (Set.range f)) :
    MvPowerSeries.map i x ∈ Submodule.span Q (Set.range fun a => MvPowerSeries.map i (f a)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [mvPowerSeries_map_smul]
    exact Submodule.smul_mem _ _ hy

theorem sphericallyComplete_fieldRange (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (h : Desingularization.AbsorbingWords.SphericallyComplete P) :
    Desingularization.AbsorbingWords.SphericallyComplete i.fieldRange := by
  let e := i.rangeRestrictField
  have hd : ∀ a b, dist (e a) (e b) = dist a b := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hi (a - b)
  have hsurj : ∀ x : i.fieldRange, ∃ b, e b = x := by
    intro x
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 x.2
    exact ⟨b, Subtype.ext hb⟩
  intro S hne hpair
  let S₀ : Set (P × ℝ) := {b | (e b.1, b.2) ∈ S}
  obtain ⟨⟨x, r⟩, hx⟩ := hne
  obtain ⟨b, rfl⟩ := hsurj x
  obtain ⟨z, hz⟩ := h S₀ ⟨(b, r), hx⟩ (fun a ha c hc => by
    obtain ⟨z, hz1, hz2⟩ := hpair _ ha _ hc
    obtain ⟨z0, rfl⟩ := hsurj z
    refine ⟨z0, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz1 ⊢
      rwa [hd] at hz1
    · rw [Metric.mem_closedBall] at hz2 ⊢
      rwa [hd] at hz2)
  refine ⟨e z, ?_⟩
  simp only [Set.mem_iInter]
  intro a ha
  obtain ⟨b, hb⟩ := hsurj a.1
  have hS : (b, a.2) ∈ S₀ := by
    show (e b, a.2) ∈ S
    rw [hb]
    exact ha
  have hm := Set.mem_iInter₂.1 hz _ hS
  rw [Metric.mem_closedBall] at hm ⊢
  rw [← hb, hd]
  exact hm

end
end Desingularization.LogResolution.DeckTransformations.CoefficientMaps

end BaseChangeSpanImage
