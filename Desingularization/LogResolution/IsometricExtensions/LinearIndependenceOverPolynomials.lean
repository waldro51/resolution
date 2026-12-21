import Desingularization.LogResolution.IsometricExtensions.CoefficientReduction

section ReductionAction

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_apply_of_trivialOnGraded {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (a : P) : ‖g a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := hG a ha
  apply le_antisymm
  · calc ‖g a‖ = ‖(g a - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ max ‖g a - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖a‖ := max_eq_right h1.le
  · by_contra hlt; push Not at hlt
    have : ‖a‖ ≤ max ‖a - g a‖ ‖g a‖ := by
      calc ‖a‖ = ‖(a - g a) + g a‖ := by rw [sub_add_cancel]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h <;> linarith

lemma trivialOnGraded_one : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded (1 : P ≃ₐ[k] P) := fun a ha => by simpa using norm_pos_iff.2 ha

lemma trivialOnGraded_mul {g₁ g₂ : P ≃ₐ[k] P} (h₁ : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g₁) (h₂ : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g₂) : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded (g₁ * g₂) := by
  intro a ha
  have hb : g₂ a ≠ 0 := by rwa [Ne, map_eq_zero_iff _ g₂.injective]
  have e1 := h₁ (g₂ a) hb
  rw [norm_apply_of_trivialOnGraded h₂] at e1
  calc ‖(g₁ * g₂) a - a‖ = ‖(g₁ (g₂ a) - g₂ a) + (g₂ a - a)‖ := by
        rw [AlgEquiv.mul_apply]; ring_nf
    _ ≤ max ‖g₁ (g₂ a) - g₂ a‖ ‖g₂ a - a‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < ‖a‖ := max_lt e1 (h₂ a ha)

lemma trivialOnGraded_inv {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g⁻¹ := by
  intro a ha
  have : g⁻¹ a - a = g⁻¹ (a - g a) := by
    rw [map_sub, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [this, AlgEquiv.aut_inv, ← norm_apply_of_trivialOnGraded hG, AlgEquiv.apply_symm_apply, norm_sub_rev]
  exact hG a ha

lemma residue_apply_of_trivialOnGraded {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) {c : P} (hc : ‖c‖ ≤ 1) :
    IsLocalRing.residue (normValuationSubring P) ⟨g c, mem_normValuationSubring.2 (by rw [norm_apply_of_trivialOnGraded hG]; exact hc)⟩ =
      IsLocalRing.residue (normValuationSubring P) ⟨c, mem_normValuationSubring.2 hc⟩ := by
  rw [residue_eq_iff_norm_sub_lt_one]
  show ‖g c - c‖ < 1
  rcases eq_or_ne c 0 with rfl | h0
  · simp
  · exact lt_of_lt_of_le (hG c h0) hc

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

noncomputable def reducedSpanSubalgebra : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := {a | ∃ x ∈ spanRange Ψ, CoeffNormLeOne x ∧ reduction x = a}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x * y, mul_mem_spanRange Ψ hx hy, coeffNormLeOne_mul hxi hyi, reduction_mul hxi hyi⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, coeffNormLeOne_add hxi hyi, reduction_add hxi hyi⟩
  algebraMap_mem' c := by
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨C (c0 : P), C_mem_spanRange Ψ _, coeffNormLeOne_C (mem_normValuationSubring.1 c0.2), ?_⟩
    rw [reduction_C (mem_normValuationSubring.1 c0.2), MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]

lemma reduction_mem_reducedSpanSubalgebra {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ) (hxi : CoeffNormLeOne x) :
    reduction x ∈ reducedSpanSubalgebra Ψ := ⟨x, hx, hxi, rfl⟩

variable {Ψ}

lemma coeffNormLeOne_spanAction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ) (hxi : CoeffNormLeOne x) : CoeffNormLeOne (spanAction Ψ g x) := by
  rw [coeffNormLeOne_iff_supNorm_le_one (hasBoundedCoeffs_of_mem_spanRange Ψ hb (spanAction_mem_spanRange x)), supNorm_spanAction hb hg hx]
  exact (coeffNormLeOne_iff_supNorm_le_one (hasBoundedCoeffs_of_coeffNormLeOne hxi)).1 hxi

lemma supNorm_lt_one_of_forall_norm_coeff_lt_one (hAtt : SupNormAttained Ψ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ)
    (h : ∀ I, ‖coeff I x‖ < 1) : Desingularization.NonarchimedeanAnalysis.supNorm x < 1 := by
  obtain ⟨I, hI⟩ := hAtt x hx; rw [← hI]; exact h I

lemma reduction_spanAction_eq_of_reduction_eq (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ) (hxi : CoeffNormLeOne x) (hy : y ∈ spanRange Ψ) (hyi : CoeffNormLeOne y)
    (h : reduction x = reduction y) : reduction (spanAction Ψ g x) = reduction (spanAction Ψ g y) := by
  have hxy : x - y ∈ spanRange Ψ := Submodule.sub_mem _ hx hy
  have h1 := supNorm_lt_one_of_forall_norm_coeff_lt_one hAtt hxy ((reduction_eq_iff hxi hyi).1 h)
  rw [← supNorm_spanAction hb hg hxy, spanAction_sub hb hg hx hy] at h1
  rw [reduction_eq_iff (coeffNormLeOne_spanAction hb hg hx hxi) (coeffNormLeOne_spanAction hb hg hy hyi)]
  intro I
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_mem_spanRange Ψ hb (spanAction_mem_spanRange x))
    (hasBoundedCoeffs_of_mem_spanRange Ψ hb (spanAction_mem_spanRange y))) I) h1

open Classical in
noncomputable def reductionAction (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (g : P ≃ₐ[k] P)
    (a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  if h : ∃ x, x ∈ spanRange Ψ ∧ CoeffNormLeOne x ∧ reduction x = a then reduction (spanAction Ψ g (Classical.choose h)) else 0

lemma reductionAction_reduction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ) (hxi : CoeffNormLeOne x) :
    reductionAction Ψ g (reduction x) = reduction (spanAction Ψ g x) := by
  have h : ∃ x', x' ∈ spanRange Ψ ∧ CoeffNormLeOne x' ∧ reduction x' = reduction x := ⟨x, hx, hxi, rfl⟩
  rw [reductionAction, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  exact reduction_spanAction_eq_of_reduction_eq hb hAtt hg h1 h2 hx hxi h3

lemma reductionAction_mem_reducedSpanSubalgebra (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reducedSpanSubalgebra Ψ) : reductionAction Ψ g a ∈ reducedSpanSubalgebra Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [reductionAction_reduction hb hAtt hg hx hxi]
  exact reduction_mem_reducedSpanSubalgebra Ψ (spanAction_mem_spanRange x) (coeffNormLeOne_spanAction hb hg hx hxi)

lemma reductionAction_reductionAction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g₁ g₂ : P ≃ₐ[k] P} (h₁ : PreservesSupNorm Ψ g₁)
    (h₂ : PreservesSupNorm Ψ g₂) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reducedSpanSubalgebra Ψ) :
    reductionAction Ψ g₁ (reductionAction Ψ g₂ a) = reductionAction Ψ (g₁ * g₂) a := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [reductionAction_reduction hb hAtt h₂ hx hxi, reductionAction_reduction hb hAtt h₁ (spanAction_mem_spanRange x) (coeffNormLeOne_spanAction hb h₂ hx hxi),
    reductionAction_reduction hb hAtt (preservesSupNorm_mul h₁ h₂) hx hxi, spanAction_spanAction hb h₁ h₂ hx]

lemma reductionAction_one (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)}
    (ha : a ∈ reducedSpanSubalgebra Ψ) : reductionAction Ψ 1 a = a := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [reductionAction_reduction hb hAtt preservesSupNorm_one hx hxi, spanAction_one hb hx]

variable (Ψ) in
def supNormPreservingSubgroup : Subgroup (P ≃ₐ[k] P) where
  carrier := {g | TrivialOnGraded g ∧ PreservesSupNorm Ψ g}
  mul_mem' := fun ha hb => ⟨trivialOnGraded_mul ha.1 hb.1, preservesSupNorm_mul ha.2 hb.2⟩
  one_mem' := ⟨trivialOnGraded_one, preservesSupNorm_one⟩
  inv_mem' := fun ha => ⟨trivialOnGraded_inv ha.1, preservesSupNorm_inv ha.2⟩

noncomputable def reductionActionAlgHom (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (g : supNormPreservingSubgroup Ψ) :
    reducedSpanSubalgebra Ψ →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] reducedSpanSubalgebra Ψ where
  toFun a := ⟨reductionAction Ψ g a, reductionAction_mem_reducedSpanSubalgebra hb hAtt g.2.2 a.2⟩
  map_one' := by
    apply Subtype.ext
    show reductionAction Ψ g 1 = 1
    have h1 : (1 : MvPowerSeries (Fin m) P) = C 1 := by rw [map_one]
    rw [← reduction_one, reductionAction_reduction hb hAtt g.2.2 (h1 ▸ C_mem_spanRange Ψ 1) (h1 ▸ coeffNormLeOne_C (by simp)), h1,
      spanAction_C hb g.2.2, map_one, map_one, reduction_one]
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨x, hx, hxi, hxa⟩ := a.2
    obtain ⟨y, hy, hyi, hyb⟩ := b.2
    show reductionAction Ψ g ((a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) * b) = reductionAction Ψ g a * reductionAction Ψ g b
    rw [← hxa, ← hyb, ← reduction_mul hxi hyi, reductionAction_reduction hb hAtt g.2.2 (mul_mem_spanRange Ψ hx hy)
      (coeffNormLeOne_mul hxi hyi), reductionAction_reduction hb hAtt g.2.2 hx hxi, reductionAction_reduction hb hAtt g.2.2 hy hyi,
      spanAction_mul hb g.2.2 hx hy, reduction_mul (coeffNormLeOne_spanAction hb g.2.2 hx hxi) (coeffNormLeOne_spanAction hb g.2.2 hy hyi)]
  map_zero' := by
    apply Subtype.ext
    show reductionAction Ψ g 0 = 0
    have h0 : (0 : MvPowerSeries (Fin m) P) ∈ spanRange Ψ := Submodule.zero_mem _
    have h0i : CoeffNormLeOne (0 : MvPowerSeries (Fin m) P) := fun I => by simp
    rw [← reduction_zero, reductionAction_reduction hb hAtt g.2.2 h0 h0i]
    have : spanAction Ψ (g : P ≃ₐ[k] P) 0 = 0 := by
      have := spanAction_smul hb g.2.2 0 h0; simpa using this
    rw [this]
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨x, hx, hxi, hxa⟩ := a.2
    obtain ⟨y, hy, hyi, hyb⟩ := b.2
    show reductionAction Ψ g ((a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) + b) = reductionAction Ψ g a + reductionAction Ψ g b
    rw [← hxa, ← hyb, ← reduction_add hxi hyi, reductionAction_reduction hb hAtt g.2.2 (Submodule.add_mem _ hx hy)
      (coeffNormLeOne_add hxi hyi), reductionAction_reduction hb hAtt g.2.2 hx hxi, reductionAction_reduction hb hAtt g.2.2 hy hyi,
      spanAction_add hb g.2.2 hx hy, reduction_add (coeffNormLeOne_spanAction hb g.2.2 hx hxi) (coeffNormLeOne_spanAction hb g.2.2 hy hyi)]
  commutes' c := by
    apply Subtype.ext
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_normValuationSubring.1 c0.2
    have e : (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedSpanSubalgebra Ψ) (IsLocalRing.residue (normValuationSubring P) c0) :
        MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reduction (C (c0 : P)) := by
      rw [reduction_C hc]; rfl
    show reductionAction Ψ g (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedSpanSubalgebra Ψ) (IsLocalRing.residue (normValuationSubring P) c0)) = _
    rw [e, reductionAction_reduction hb hAtt g.2.2 (C_mem_spanRange Ψ _) (coeffNormLeOne_C hc), spanAction_C hb g.2.2,
      reduction_C (by rw [norm_apply_of_trivialOnGraded g.2.1]; exact hc), reduction_C hc, residue_apply_of_trivialOnGraded g.2.1 hc]

lemma reductionActionAlgHom_apply (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (g : supNormPreservingSubgroup Ψ) (a : reducedSpanSubalgebra Ψ) :
    ((reductionActionAlgHom hb hAtt g a : reducedSpanSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reductionAction Ψ g a := rfl

noncomputable def reductionAutHom (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) :
    supNormPreservingSubgroup Ψ →* (reducedSpanSubalgebra Ψ ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] reducedSpanSubalgebra Ψ) where
  toFun g := AlgEquiv.ofAlgHom (reductionActionAlgHom hb hAtt g) (reductionActionAlgHom hb hAtt g⁻¹)
    (AlgHom.ext fun a => Subtype.ext (by
      show reductionAction Ψ g (reductionAction Ψ (g⁻¹ : supNormPreservingSubgroup Ψ) a) = a
      rw [reductionAction_reductionAction hb hAtt g.2.2 (g⁻¹ : supNormPreservingSubgroup Ψ).2.2 a.2]
      have : ((g : P ≃ₐ[k] P) * ((g⁻¹ : supNormPreservingSubgroup Ψ) : P ≃ₐ[k] P)) = 1 := by
        rw [Subgroup.coe_inv, mul_inv_cancel]
      rw [this, reductionAction_one hb hAtt a.2]))
    (AlgHom.ext fun a => Subtype.ext (by
      show reductionAction Ψ (g⁻¹ : supNormPreservingSubgroup Ψ) (reductionAction Ψ g a) = a
      rw [reductionAction_reductionAction hb hAtt (g⁻¹ : supNormPreservingSubgroup Ψ).2.2 g.2.2 a.2]
      have : (((g⁻¹ : supNormPreservingSubgroup Ψ) : P ≃ₐ[k] P) * (g : P ≃ₐ[k] P)) = 1 := by
        rw [Subgroup.coe_inv, inv_mul_cancel]
      rw [this, reductionAction_one hb hAtt a.2]))
  map_one' := AlgEquiv.ext fun a => Subtype.ext (reductionAction_one hb hAtt a.2)
  map_mul' g₁ g₂ := AlgEquiv.ext fun a => Subtype.ext (by
    show reductionAction Ψ (g₁ * g₂ : supNormPreservingSubgroup Ψ) a = reductionAction Ψ g₁ (reductionAction Ψ g₂ a)
    rw [reductionAction_reductionAction hb hAtt g₁.2.2 g₂.2.2 a.2]; rfl)

lemma reductionAutHom_apply (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (g : supNormPreservingSubgroup Ψ) (a : reducedSpanSubalgebra Ψ) :
    ((reductionAutHom hb hAtt g a : reducedSpanSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reductionAction Ψ g a := rfl

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end ReductionAction

section LinearIndependenceOverPolynomials

open scoped Cardinal

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {κ M : Type*} [Field κ] [AddCommGroup M] [Module κ M]

lemma apply_sub_mem_span_Iio_of_mem_span_Iio_succ (a : ℕ → M) {γ : M →ₗ[κ] M}
    (htri : ∀ s, γ (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s)) (t : ℕ) {w : M}
    (hw : w ∈ Submodule.span κ (a '' Set.Iio (t + 1))) :
    γ w - w ∈ Submodule.span κ (a '' Set.Iio t) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    have hs' : s ≤ t := Nat.lt_succ_iff.1 hs
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio_iff.2 hs')) (htri s)
  | zero => simp
  | add x y _ _ h1 h2 =>
    have : γ (x + y) - (x + y) = (γ x - x) + (γ y - y) := by rw [map_add]; abel
    rw [this]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 =>
    have : γ (c • x) - c • x = c • (γ x - x) := by rw [map_smul, smul_sub]
    rw [this]; exact Submodule.smul_mem _ _ h1

lemma exists_ne_zero_forall_apply_eq_self_of_unitriangular (a : ℕ → M) (T : Set (M →ₗ[κ] M))
    (htri : ∀ γ ∈ T, ∀ s, γ (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s))
    (U : Submodule κ M) (N : ℕ) (hU : U ≤ Submodule.span κ (a '' Set.Iio N)) (hne : U ≠ ⊥)
    (hst : ∀ γ ∈ T, ∀ u ∈ U, γ u ∈ U) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ γ ∈ T, γ u = u := by
  classical
  have hex : ∃ t, ∃ u ∈ U, u ≠ 0 ∧ u ∈ Submodule.span κ (a '' Set.Iio t) := by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hne
    exact ⟨N, u, hu, hu0, hU hu⟩
  obtain ⟨u, hu, hu0, hut⟩ := Nat.find_spec hex
  refine ⟨u, hu, hu0, fun γ hγ => ?_⟩
  rcases hN : Nat.find hex with _ | t
  · rw [hN, Set.Iio, show {x : ℕ | x < 0} = ∅ by ext; simp, Set.image_empty,
      Submodule.span_empty, Submodule.mem_bot] at hut
    exact absurd hut hu0
  · rw [hN] at hut
    have h1 := apply_sub_mem_span_Iio_of_mem_span_Iio_succ a (htri γ hγ) t hut
    by_contra hne'
    have hmin := Nat.find_min hex (show t < Nat.find hex by omega)
    exact hmin ⟨γ u - u, Submodule.sub_mem _ (hst γ hγ u hu) hu, sub_ne_zero.2 hne', h1⟩

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A]

lemma eq_algebraMap_of_forall_apply_eq_self (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ)
    (hdense : ∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) {d : A} (hd : ∀ g ∈ Γ, g d = d) :
    d = algebraMap κ A (o d) := by
  refine sub_eq_zero.1 (hdense _ fun g hg => ?_)
  rw [map_sub, hd g hg, AlgEquiv.commutes, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

end

section
variable {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]

def LinearIndependentOverPolynomials {n r : ℕ} (ξ : Fin n → R) (y : Fin r → R) : Prop :=
  ∀ c : Fin r → MvPolynomial (Fin n) F, ∑ i, MvPolynomial.aeval ξ (c i) * y i = 0 → ∀ i, c i = 0

lemma algHom_apply_aeval {B : Type*} [CommRing B] [Algebra F B] (φ : R →ₐ[F] B) {ι : Type*} (x : ι → R)
    (p : MvPolynomial ι F) : φ (MvPolynomial.aeval x p) = MvPolynomial.aeval (fun i => φ (x i)) p := by
  have := congrArg (fun f => f p) (MvPolynomial.comp_aeval (R := F) x φ)
  simpa using this

lemma exists_spanning_family_of_bounded_independent {n : ℕ} (ξ : Fin n → R) (S : Set R) (D : ℕ)
    (hD : ∀ r (y : Fin r → R), (∀ i, y i ∈ S) → LinearIndependentOverPolynomials (F := F) ξ y → r ≤ D) :
    ∃ (r : ℕ) (b : Fin r → R), (∀ i, b i ∈ S) ∧ ∀ f ∈ S, ∃ q : MvPolynomial (Fin n) F, q ≠ 0 ∧
      ∃ c : Fin r → MvPolynomial (Fin n) F,
        MvPolynomial.aeval ξ q * f = ∑ i, MvPolynomial.aeval ξ (c i) * b i := by
  classical
  let Q : ℕ → Prop := fun r => ∃ y : Fin r → R, (∀ i, y i ∈ S) ∧ LinearIndependentOverPolynomials (F := F) ξ y
  have hQ0 : Q 0 := ⟨Fin.elim0, fun i => i.elim0, fun c _ i => i.elim0⟩
  set r := Nat.findGreatest Q D with hr
  obtain ⟨b, hbS, hbi⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le D) hQ0
  refine ⟨r, b, hbS, fun f hf => ?_⟩
  have hnot : ¬ LinearIndependentOverPolynomials (F := F) ξ (Fin.snoc b f : Fin (r + 1) → R) := by
    intro hind
    have hle := hD (r + 1) _ (fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hf
      · simpa using hbS j) hind
    exact Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self r) hle
      ⟨_, fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hf
        · simpa using hbS j, hind⟩
  unfold LinearIndependentOverPolynomials at hnot
  push Not at hnot
  obtain ⟨c, hc, i0, hi0⟩ := hnot
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last r) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, add_zero] at hc
    have := hbi (fun i => c (Fin.castSucc i)) hc
    refine hi0 ?_
    refine Fin.lastCases h0 (fun j => this j) i0
  refine ⟨c (Fin.last r), hlast, fun i => -c (Fin.castSucc i), ?_⟩
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right hc

lemma isAlgebraic_of_bounded_independent {n : ℕ} (ξ : Fin n → R) (hξ : AlgebraicIndependent F ξ) (D : ℕ)
    (hD : ∀ r (y : Fin r → R), LinearIndependentOverPolynomials (F := F) ξ y → r ≤ D) (f : R) :
    IsAlgebraic (Algebra.adjoin F (Set.range ξ)) f := by
  classical
  have hnot : ¬ LinearIndependentOverPolynomials (F := F) ξ (fun i : Fin (D + 1) => f ^ (i : ℕ)) := fun h =>
    by have := hD _ _ h; omega
  unfold LinearIndependentOverPolynomials at hnot
  push Not at hnot
  obtain ⟨c, hc, i0, hi0⟩ := hnot
  let cc : Fin (D + 1) → Algebra.adjoin F (Set.range ξ) := fun i =>
    ⟨MvPolynomial.aeval ξ (c i), by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨c i, rfl⟩⟩
  refine ⟨∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (cc i), ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => Polynomial.coeff q (i0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h))])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    have h2 : MvPolynomial.aeval ξ (c i0) = 0 := congrArg Subtype.val this
    exact hi0 ((injective_iff_map_eq_zero _).1 hξ _ h2)
  · rw [map_sum]
    simp only [Polynomial.aeval_monomial]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl

end

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

lemma card_eq_of_adjoin_eq_top {n n' : ℕ} (ξ : Fin n → R) (hξ : AlgebraicIndependent κ ξ)
    (hξa : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range ξ)) R) (x : Fin n' → R)
    (hx : AlgebraicIndependent κ x) (hxa : Algebra.adjoin κ (Set.range x) = ⊤) : n = n' := by
  have b1 : IsTranscendenceBasis κ ξ := hξ.isTranscendenceBasis_iff_isAlgebraic.2 hξa
  have b2 : IsTranscendenceBasis κ x := hx.isTranscendenceBasis_iff_isAlgebraic.2 (by
    constructor; intro a
    have ha : a ∈ Algebra.adjoin κ (Set.range x) := by rw [hxa]; trivial
    exact (isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range x)) ⟨a, ha⟩))
  have := b1.cardinalMk_eq b2
  simpa using this

lemma algebraicIndependent_of_adjoin_eq_top {n : ℕ} (ξ : Fin n → R) (hξ : AlgebraicIndependent κ ξ)
    (hξa : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range ξ)) R) (y : Fin n → R)
    (hy : Algebra.adjoin κ (Set.range y) = ⊤) : AlgebraicIndependent κ y := by
  have b1 : IsTranscendenceBasis κ ξ := hξ.isTranscendenceBasis_iff_isAlgebraic.2 hξa
  have htr := b1.lift_cardinalMk_eq_trdeg
  have : FaithfulSMul κ R := (faithfulSMul_iff_algebraMap_injective κ R).2 hξ.algebraMap_injective
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range y)) R := by
    constructor; intro a
    have ha : a ∈ Algebra.adjoin κ (Set.range y) := by rw [hy]; trivial
    exact (isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range y)) ⟨a, ha⟩)
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite κ y
    (by rw [← htr])).1

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end LinearIndependenceOverPolynomials
