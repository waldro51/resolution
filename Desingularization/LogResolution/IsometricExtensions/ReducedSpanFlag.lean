module

public import Desingularization.LogResolution.IsometricExtensions.LinearIndependenceOverPolynomials
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Localization.InvSubmonoid

@[expose] public section

section FractionRingHom

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

lemma exists_eq_aeval_div_aeval_of_mem_adjoin {E : Type*} [Field E] [Algebra P E] (ξE : Fin m → E) (w : E)
    (hw : w ∈ IntermediateField.adjoin P (Set.range ξE)) :
    ∃ A D : MvPolynomial (Fin m) P, MvPolynomial.aeval ξE D ≠ 0 ∧
      w = MvPolynomial.aeval ξE A / MvPolynomial.aeval ξE D := by
  obtain ⟨a, ha, d, hd, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hw
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hd
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨D, rfl⟩ := hd
  by_cases h0 : MvPolynomial.aeval ξE D = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · exact ⟨A, D, h0, rfl⟩

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end FractionRingHom

section SpanBelow

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

def spanBelow (h : ℕ → L) (l : ℕ) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P ((fun i => Ψ (h i)) '' Set.Iio l)

noncomputable def reductionSpanBelow (h : ℕ → L) (l : ℕ) : Submodule (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := {a | ∃ x ∈ spanBelow Ψ h l, CoeffNormLeOne x ∧ reduction x = a}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, coeffNormLeOne_add hxi hyi, reduction_add hxi hyi⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun I => by simp, reduction_zero⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, hxi, rfl⟩
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_normValuationSubring.1 c0.2
    exact ⟨(c0 : P) • x, Submodule.smul_mem _ _ hx, coeffNormLeOne_smul hc hxi, reduction_smul hc hxi⟩

lemma spanBelow_le_spanRange (h : ℕ → L) (l : ℕ) : spanBelow Ψ h l ≤ spanRange Ψ :=
  Submodule.span_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨h i, rfl⟩)

lemma spanBelow_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : spanBelow Ψ h l ≤ spanBelow Ψ h l' :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hl))

lemma reductionSpanBelow_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : reductionSpanBelow Ψ h l ≤ reductionSpanBelow Ψ h l' := by
  rintro _ ⟨x, hx, hxi, rfl⟩
  exact ⟨x, spanBelow_mono Ψ h hl hx, hxi, rfl⟩

lemma mem_reducedSpanSubalgebra_of_mem_reductionSpanBelow (h : ℕ → L) (l : ℕ) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reductionSpanBelow Ψ h l) :
    a ∈ reducedSpanSubalgebra Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  exact ⟨x, spanBelow_le_spanRange Ψ h l hx, hxi, rfl⟩

lemma reductionSpanBelow_zero (h : ℕ → L) : reductionSpanBelow Ψ h 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, _, rfl⟩
  have : x = 0 := by
    have e : (fun i => Ψ (h i)) '' Set.Iio 0 = ∅ := by ext; simp
    rw [spanBelow, e, Submodule.span_empty, Submodule.mem_bot] at hx
    exact hx
  rw [this, reduction_zero]
  exact Submodule.zero_mem _

lemma exists_eq_smul_add_of_mem_spanBelow_succ (h : ℕ → L) (l : ℕ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanBelow Ψ h (l + 1)) :
    ∃ β : P, ∃ x' ∈ spanBelow Ψ h l, x = β • Ψ (h l) + x' := by
  have e : (fun i => Ψ (h i)) '' Set.Iio (l + 1) =
      insert (Ψ (h l)) ((fun i => Ψ (h i)) '' Set.Iio l) := by
    ext z
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨l, Nat.lt_succ_self l, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  rw [spanBelow, e, Submodule.mem_span_insert] at hx
  obtain ⟨β, x', hx', rfl⟩ := hx
  exact ⟨β, x', hx', rfl⟩

lemma exists_reductionSpanBelow_succ_le_sup_span (h : ℕ → L) (l : ℕ) :
    ∃ a ∈ reductionSpanBelow Ψ h (l + 1), reductionSpanBelow Ψ h (l + 1) ≤ reductionSpanBelow Ψ h l ⊔ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) {a} := by
  by_cases hsub : reductionSpanBelow Ψ h (l + 1) ≤ reductionSpanBelow Ψ h l
  · exact ⟨0, Submodule.zero_mem _, hsub.trans le_sup_left⟩
  rw [SetLike.not_le_iff_exists] at hsub
  obtain ⟨_, ⟨u, hu, hui, rfl⟩, hnot⟩ := hsub
  refine ⟨reduction u, ⟨u, hu, hui, rfl⟩, ?_⟩
  obtain ⟨α, u', hu', hue⟩ := exists_eq_smul_add_of_mem_spanBelow_succ Ψ h l hu
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hue
    exact hnot ⟨u, hue ▸ hu', hui, rfl⟩
  rintro _ ⟨x, hx, hxi, rfl⟩
  obtain ⟨β, x', hx', hxe⟩ := exists_eq_smul_add_of_mem_spanBelow_succ Ψ h l hx
  by_cases hβα : ‖β‖ ≤ ‖α‖
  · have hc : ‖β / α‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hβα (norm_nonneg _)
    have hmem : x - (β / α) • u ∈ spanBelow Ψ h l := by
      have : x - (β / α) • u = x' - (β / α) • u' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hα]; abel
      rw [this]
      exact Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hu')
    have hint : CoeffNormLeOne (x - (β / α) • u) := coeffNormLeOne_sub hxi (coeffNormLeOne_smul hc hui)
    have hw : reduction (x - (β / α) • u) ∈ reductionSpanBelow Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hxi (coeffNormLeOne_smul hc hui), reduction_smul hc hui] at hw
    have : reduction x = (reduction x - IsLocalRing.residue (normValuationSubring P) ⟨β / α, mem_normValuationSubring.2 hc⟩ • reduction u) +
        IsLocalRing.residue (normValuationSubring P) ⟨β / α, mem_normValuationSubring.2 hc⟩ • reduction u := by abel
    rw [this]
    exact Submodule.add_mem_sup hw (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · exfalso
    push Not at hβα
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hβα
      exact absurd hβα (not_lt.2 (norm_nonneg _))
    have hc : ‖α / β‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hβα)).2 hβα
    have hmem : u - (α / β) • x ∈ spanBelow Ψ h l := by
      have : u - (α / β) • x = u' - (α / β) • x' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hβ]; abel
      rw [this]
      exact Submodule.sub_mem _ hu' (Submodule.smul_mem _ _ hx')
    have hint : CoeffNormLeOne (u - (α / β) • x) := coeffNormLeOne_sub hui (coeffNormLeOne_smul hc.le hxi)
    have hw : reduction (u - (α / β) • x) ∈ reductionSpanBelow Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hui (coeffNormLeOne_smul hc.le hxi), reduction_smul hc.le hxi] at hw
    have h0 : IsLocalRing.residue (normValuationSubring P) ⟨α / β, mem_normValuationSubring.2 hc.le⟩ = 0 :=
      (residue_eq_zero_iff_norm_lt_one _).2 hc
    rw [h0, zero_smul, sub_zero] at hw
    exact hnot hw

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma spanAction_zero (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) :
    spanAction Ψ g (0 : MvPowerSeries (Fin m) P) = 0 := by
  have := spanAction_smul hb hg 0 (Submodule.zero_mem (spanRange Ψ))
  simpa using this

lemma spanAction_mem_spanBelow (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (l : ℕ)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanBelow Ψ h l) : spanAction Ψ g x ∈ spanBelow Ψ h l := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨i, hi, rfl⟩ := hx0
    rw [spanAction_apply_generator hb hg]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero =>
    rw [spanAction_zero hb hg]
    exact Submodule.zero_mem _
  | add x y hx hy h1 h2 =>
    rw [spanAction_add hb hg (spanBelow_le_spanRange Ψ h l hx) (spanBelow_le_spanRange Ψ h l hy)]
    exact Submodule.add_mem _ h1 h2
  | smul c x hx h1 =>
    rw [spanAction_smul hb hg c (spanBelow_le_spanRange Ψ h l hx)]
    exact Submodule.smul_mem _ _ h1

lemma reductionAction_sub_self_mem_reductionSpanBelow (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (l : ℕ) {w : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)}
    (hw : w ∈ reductionSpanBelow Ψ h (l + 1)) : reductionAction Ψ g w - w ∈ reductionSpanBelow Ψ h l := by
  obtain ⟨x, hx, hxi, rfl⟩ := hw
  have hxs := spanBelow_le_spanRange Ψ h (l + 1) hx
  rw [reductionAction_reduction hb hAtt hg hxs hxi]
  obtain ⟨β, x', hx', hxe⟩ := exists_eq_smul_add_of_mem_spanBelow_succ Ψ h l hx
  have hxs' := spanBelow_le_spanRange Ψ h l hx'
  have hact : spanAction Ψ g x = g β • Ψ (h l) + spanAction Ψ g x' := by
    rw [hxe, spanAction_add hb hg (Submodule.smul_mem _ _ (mem_spanRange Ψ _)) hxs', spanAction_smul hb hg _
      (mem_spanRange Ψ _), spanAction_apply_generator hb hg]
  have hai := coeffNormLeOne_spanAction hb hg hxs hxi
  by_cases hβ : β = 0
  · have hxx : x = x' := by rw [hxe, hβ, zero_smul, zero_add]
    refine ⟨spanAction Ψ g x - x, ?_, coeffNormLeOne_sub hai hxi, reduction_sub hai hxi⟩
    rw [hxx]
    exact Submodule.sub_mem _ (spanAction_mem_spanBelow hb hg h l hx') hx'
  · set ε := (g β - β) / β with hε
    have hεn : ‖ε‖ < 1 := by
      rw [hε, norm_div]
      exact (div_lt_one (norm_pos_iff.2 hβ)).2 (hG β hβ)
    have heq : spanAction Ψ g x - x - ε • x = spanAction Ψ g x' - x' - ε • x' := by
      rw [hact, hxe, smul_add, smul_smul, hε, div_mul_cancel₀ _ hβ, sub_smul]; abel
    have hmem : spanAction Ψ g x - x - ε • x ∈ spanBelow Ψ h l := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (spanAction_mem_spanBelow hb hg h l hx') hx')
        (Submodule.smul_mem _ _ hx')
    have hint : CoeffNormLeOne (spanAction Ψ g x - x - ε • x) := coeffNormLeOne_sub (coeffNormLeOne_sub hai hxi) (coeffNormLeOne_smul hεn.le hxi)
    refine ⟨_, hmem, hint, ?_⟩
    rw [reduction_sub (coeffNormLeOne_sub hai hxi) (coeffNormLeOne_smul hεn.le hxi), reduction_smul hεn.le hxi,
      (residue_eq_zero_iff_norm_lt_one _).2 hεn, zero_smul, sub_zero, reduction_sub hai hxi]

lemma Iio_succ_eq_insert (l : ℕ) : Set.Iio (l + 1) = insert l (Set.Iio l) := by
  ext i
  simp [Nat.lt_succ_iff_lt_or_eq, or_comm]

lemma exists_reductionSpanBelow_eq_span_image_Iio (h : ℕ → L) :
    ∃ a : ℕ → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P), (∀ l, reductionSpanBelow Ψ h l = Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio l)) ∧
      ∀ s, a s ∈ reductionSpanBelow Ψ h (s + 1) := by
  choose a ha hle using exists_reductionSpanBelow_succ_le_sup_span Ψ h
  refine ⟨a, fun l => ?_, ha⟩
  induction l with
  | zero =>
    rw [reductionSpanBelow_zero]
    symm
    have e : a '' Set.Iio 0 = ∅ := by ext; simp
    rw [e, Submodule.span_empty]
  | succ l ih =>
    apply le_antisymm
    · refine (hle l).trans ?_
      rw [ih, Iio_succ_eq_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact reductionSpanBelow_mono Ψ h (Nat.succ_le_of_lt hs) (ha s)

lemma reductionAction_sub_self_mem_span_Iio (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (a : ℕ → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hW : ∀ l, reductionSpanBelow Ψ h l = Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio l)) (ha : ∀ s, a s ∈ reductionSpanBelow Ψ h (s + 1))
    (s : ℕ) : reductionAction Ψ g (a s) - a s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio s) := by
  rw [← hW]
  exact reductionAction_sub_self_mem_reductionSpanBelow hb hAtt hG hg h s (ha s)

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end SpanBelow

section ReductionAlgebraicIndependence

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_map_eq_of_norm_coeff_le_one {ι : Type*} (G : MvPolynomial ι P) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G0 : MvPolynomial ι (normValuationSubring P), G0.map (normValuationSubring P).subtype = G := by
  classical
  refine ⟨∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, mem_normValuationSubring.2 (hG I)⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.map_monomial]; rfl

lemma exists_max_norm_coeff {ι : Type*} {r : ℕ} (c : Fin r → MvPolynomial ι P)
    (h : ∃ i, c i ≠ 0) : ∃ i0 I0, (c i0).coeff I0 ≠ 0 ∧ ∀ i I, ‖(c i).coeff I‖ ≤ ‖(c i0).coeff I0‖ := by
  classical
  obtain ⟨i1, hi1⟩ := h
  set s := Finset.univ.sigma (fun i => (c i).support)
  have hs : s.Nonempty := by
    obtain ⟨I1, hI1⟩ := (MvPolynomial.ne_zero_iff.1 hi1)
    exact ⟨⟨i1, I1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hI1⟩⟩
  obtain ⟨⟨i0, I0⟩, hmem, hmax⟩ := Finset.exists_max_image s (fun p => ‖(c p.1).coeff p.2‖) hs
  refine ⟨i0, I0, MvPolynomial.mem_support_iff.1 (Finset.mem_sigma.1 hmem).2, fun i I => ?_⟩
  by_cases hI : (c i).coeff I = 0
  · rw [hI, norm_zero]; exact norm_nonneg _
  · exact hmax ⟨i, I⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hI⟩)

lemma algebraicIndependent_reduction_of_norm_coeff_le {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffNormLeOne (z i))
    (hc : ∀ (G : MvPolynomial ι P) I, ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval z G)‖) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (z i)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro Gb hGb
  obtain ⟨G0, rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
  obtain ⟨hint, hred⟩ := reduction_aeval hz G0
  rw [← hred] at hGb
  have hlt := (reduction_eq_zero_iff hint).1 hGb
  ext I
  obtain ⟨J, hJ⟩ := hc (G0.map (normValuationSubring P).subtype) I
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, residue_eq_zero_iff_norm_lt_one]
  rw [MvPolynomial.coeff_map] at hJ
  exact lt_of_le_of_lt hJ (hlt J)

lemma exists_norm_coeff_le_of_algebraicIndependent_reduction {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffNormLeOne (z i))
    (hind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (z i))) (G : MvPolynomial ι P) (I) :
    ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval z G)‖ := by
  classical
  by_cases hG : G = 0
  · exact ⟨0, by simp [hG]⟩
  obtain ⟨_, I0, hI0, hmax⟩ := exists_max_norm_coeff (fun _ : Fin 1 => G) ⟨0, hG⟩
  set c0 := G.coeff I0
  have hle : ∀ K, ‖(c0⁻¹ • G).coeff K‖ ≤ 1 := fun K => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax 0 K) (norm_nonneg _)
  obtain ⟨G0, hG0⟩ := exists_map_eq_of_norm_coeff_le_one _ hle
  obtain ⟨hint, hred⟩ := reduction_aeval hz G0
  have hne : G0.map (IsLocalRing.residue (normValuationSubring P)) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.coeff I0) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, residue_eq_zero_iff_norm_lt_one] at h1
    have e : ((G0.coeff I0 : normValuationSubring P) : P) = 1 := by
      have h2 := congrArg (MvPolynomial.coeff I0) hG0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hI0] at h2
      exact h2
    rw [e, norm_one] at h1; exact lt_irrefl _ h1
  have hne2 : reduction (MvPolynomial.aeval z (G0.map (normValuationSubring P).subtype)) ≠ 0 := by
    rw [hred]; exact fun h0 => hne ((injective_iff_map_eq_zero _).1 hind _ h0)
  obtain ⟨J, hJ⟩ := exists_norm_coeff_eq_one_of_reduction_ne_zero hint hne2
  refine ⟨J, ?_⟩
  rw [hG0, map_smul, MvPowerSeries.coeff_smul, norm_mul, norm_inv] at hJ
  have hc0 : 0 < ‖c0‖ := norm_pos_iff.2 hI0
  have : ‖coeff J (MvPolynomial.aeval z G)‖ = ‖c0‖ := by
    field_simp at hJ; linarith
  rw [this]; exact hmax 0 I

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, CoeffNormLeOne (f i)) :
    CoeffNormLeOne (∑ i ∈ s, f i) ∧ reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun I => by simp, by simp [reduction_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨coeffNormLeOne_add (hf a) ih.1, by rw [reduction_add (hf a) ih.1, ih.2]⟩

end

section
variable {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]

lemma linearIndependentOverPolynomials_coe_iff (A : Subalgebra F R) {n r : ℕ} (ξA : Fin n → A) (y : Fin r → A) :
    LinearIndependentOverPolynomials (F := F) (fun i => (ξA i : R)) (fun i => (y i : R)) ↔ LinearIndependentOverPolynomials (F := F) ξA y := by
  have key : ∀ c : Fin r → MvPolynomial (Fin n) F,
      A.val (∑ i, MvPolynomial.aeval ξA (c i) * y i) =
        ∑ i, MvPolynomial.aeval (fun i => (ξA i : R)) (c i) * (y i : R) := by
    intro c; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, algHom_apply_aeval]; rfl
  constructor
  · intro h c hc; apply h c; rw [← key, hc, map_zero]
  · intro h c hc; apply h c; apply Subtype.val_injective
    have := key c; rw [hc] at this; simpa using this

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end ReductionAlgebraicIndependence

section StableSubalgebra

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {κ A : Type*} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]

lemma apply_mem_span_Iio_of_mem (Γ : Subgroup (A ≃ₐ[κ] A)) (a : ℕ → A)
    (htri : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s)) (N : ℕ) (g)
    (hg : g ∈ Γ) {w : A} (hw : w ∈ Submodule.span κ (a '' Set.Iio N)) :
    g w ∈ Submodule.span κ (a '' Set.Iio N) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    have h1 := htri g hg s
    have h2 : Submodule.span κ (a '' Set.Iio s) ≤ Submodule.span κ (a '' Set.Iio N) :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hs)))
    have e : g (a s) = (g (a s) - a s) + a s := by abel
    rw [e]
    exact Submodule.add_mem _ (h2 h1) (Submodule.subset_span ⟨s, hs, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

lemma subalgebra_eq_top_of_stable (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ)
    (hden : ∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) (Ah : Subalgebra κ A)
    (hstab : ∀ g ∈ Γ, ∀ d ∈ Ah, g d ∈ Ah)
    (hfam : ∀ f : A, ∃ (a : ℕ → A) (N : ℕ),
      (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s)) ∧
        f ∈ Submodule.span κ (a '' Set.Iio N))
    (hfrac : ∀ f : A, ∃ q ∈ Ah, q ≠ 0 ∧ q * f ∈ Ah) : Ah = ⊤ := by
  classical
  rw [eq_top_iff]; intro f _
  obtain ⟨a', N', htri', hf⟩ := hfam f
  set U' := Submodule.span κ (a' '' Set.Iio N')
  let I : Submodule κ A :=
    { carrier := {d | d ∈ Ah ∧ ∀ w ∈ U', d * w ∈ Ah}
      add_mem' := fun {x y} hx hy => ⟨Ah.add_mem hx.1 hy.1, fun w hw => by
        rw [add_mul]; exact Ah.add_mem (hx.2 w hw) (hy.2 w hw)⟩
      zero_mem' := ⟨Ah.zero_mem, fun w _ => by rw [zero_mul]; exact Ah.zero_mem⟩
      smul_mem' := fun c {x} hx => ⟨Ah.smul_mem hx.1 c, fun w hw => by
        rw [smul_mul_assoc]; exact Ah.smul_mem (hx.2 w hw) c⟩ }
  choose q hqA hq0 hqf using hfrac
  set d0 := ∏ s ∈ Finset.range N', q (a' s)
  have hd0A : d0 ∈ Ah := Subalgebra.prod_mem _ fun s _ => hqA _
  have hd0 : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => hq0 _
  have hd0I : d0 ∈ I := by
    refine ⟨hd0A, fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      have hsr : s ∈ Finset.range N' := Finset.mem_range.2 hs
      show (∏ t ∈ Finset.range N', q (a' t)) * a' s ∈ Ah
      rw [← Finset.prod_erase_mul (Finset.range N') (fun t => q (a' t)) hsr, mul_assoc]
      exact Ah.mul_mem (Subalgebra.prod_mem _ fun t _ => hqA _) (hqf _)
    | zero => rw [mul_zero]; exact Ah.zero_mem
    | add x y _ _ h1 h2 => rw [mul_add]; exact Ah.add_mem h1 h2
    | smul c x _ h1 => rw [mul_smul_comm]; exact Ah.smul_mem h1 c
  have hIst : ∀ g ∈ Γ, ∀ d ∈ I, g d ∈ I := by
    intro g hg d hd
    refine ⟨hstab g hg d hd.1, fun w hw => ?_⟩
    have hw' : g⁻¹ w ∈ U' := apply_mem_span_Iio_of_mem Γ a' htri' N' g⁻¹ (Γ.inv_mem hg) hw
    have hm := hstab g hg _ (hd.2 _ hw')
    rwa [map_mul, show g (g⁻¹ w) = w from by
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]] at hm
  obtain ⟨a'', N'', htri'', hd0'⟩ := hfam d0
  set U'' := Submodule.span κ (a'' '' Set.Iio N'')
  let T : Set (A →ₗ[κ] A) := {φ | ∃ g ∈ Γ, φ = g.toLinearMap}
  obtain ⟨u, hu, hu0, hfix⟩ := exists_ne_zero_forall_apply_eq_self_of_unitriangular a'' T
    (by rintro _ ⟨g, hg, rfl⟩ s; exact htri'' g hg s) (I ⊓ U'') N'' inf_le_right
    (by rw [Submodule.ne_bot_iff]; exact ⟨d0, ⟨hd0I, hd0'⟩, hd0⟩)
    (by rintro _ ⟨g, hg, rfl⟩ x hx
        exact ⟨hIst g hg x hx.1, apply_mem_span_Iio_of_mem Γ a'' htri'' N'' g hg hx.2⟩)
  have hfix' : ∀ g ∈ Γ, g u = u := fun g hg => hfix _ ⟨g, hg, rfl⟩
  have hcu := eq_algebraMap_of_forall_apply_eq_self Γ o hden hfix'
  have hou : o u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hcu; exact hu0 hcu
  have key : ∀ c : κ, c ≠ 0 → c⁻¹ • algebraMap κ A c = 1 := fun c hc => by
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have h1I : (1 : A) ∈ I := by
    have e := key (o u) hou
    rw [← hcu] at e
    rw [← e]; exact I.smul_mem _ hu.1
  have hfin := h1I.2 f hf
  rwa [one_mul] at hfin

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end StableSubalgebra

section ReducedSpanFlag

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

variable (Ψ) in
noncomputable def constantCoeffAlgHom : reducedSpanSubalgebra Ψ →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] Desingularization.NonarchimedeanAnalysis.NormResidueField P where
  toFun a := MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by
    show MvPowerSeries.constantCoeff (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) c) = c
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.constantCoeff_C]

lemma constantCoeffAlgHom_apply (a : reducedSpanSubalgebra Ψ) :
    constantCoeffAlgHom Ψ a = MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := rfl

lemma eq_zero_of_forall_constantCoeffAlgHom_eq_zero (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {B : IntermediateField k L}
    {η : L →ₐ[k] P} (hc : ∀ h, constantCoeff (Ψ h) = η h) (hD : DenseOrbit B η Ψ) :
    ∀ f : reducedSpanSubalgebra Ψ, (∀ γ ∈ (reductionAutHom hb hAtt).range, constantCoeffAlgHom Ψ (γ f) = 0) → f = 0 := by
  intro f hf
  by_contra hne
  obtain ⟨x, hx, hxi, hxf⟩ := f.2
  have hred : reduction x ≠ 0 := by
    rw [hxf]; intro h0; exact hne (Subtype.ext h0)
  obtain ⟨I, hI⟩ := exists_norm_coeff_eq_one_of_reduction_ne_zero hxi hred
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm x = 1 := le_antisymm ((coeffNormLeOne_iff_supNorm_le_one (hasBoundedCoeffs_of_coeffNormLeOne hxi)).1 hxi)
    (hI ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_coeffNormLeOne hxi) I)
  obtain ⟨⟨r, c, hh⟩, rfl⟩ := exists_toSeries_eq Ψ hx
  obtain ⟨g, hg, hgn⟩ := hD r c hh
  let gH : supNormPreservingSubgroup Ψ := ⟨g, hg.1, hg.2.2⟩
  have h0 := hf (reductionAutHom hb hAtt gH⁻¹) ⟨gH⁻¹, rfl⟩
  have hgi : PreservesSupNorm Ψ g⁻¹ := preservesSupNorm_inv hg.2.2
  have e1 : ((reductionAutHom hb hAtt gH⁻¹ f : reducedSpanSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) =
      reduction (spanAction Ψ g⁻¹ (FiniteSumRep.toSeries Ψ ⟨r, c, hh⟩)) := by
    rw [reductionAutHom_apply, ← hxf]; exact reductionAction_reduction hb hAtt hgi hx hxi
  rw [constantCoeffAlgHom_apply, e1, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_reduction (coeffNormLeOne_spanAction hb hgi hx hxi)] at h0
  revert h0
  rw [imp_false, ← ne_eq, residue_ne_zero_iff_norm_eq_one]
  show ‖coeff 0 (spanAction Ψ g⁻¹ (FiniteSumRep.toSeries Ψ ⟨r, c, hh⟩))‖ = 1
  rw [spanAction_toSeries hb hgi, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, FiniteSumRep.twistedValue, constantCoeff_sum_smul hc]
  have e2 : ∑ s, g⁻¹ (c s) * η (hh s) = g⁻¹ (∑ s, c s * g (η (hh s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [e2, norm_apply_of_trivialOnGraded (trivialOnGraded_inv hg.1), hgn]
  exact hsup

variable (Ψ) in
lemma exists_seq_mem_spanBelow (n : ℕ) (x : Fin n → MvPowerSeries (Fin m) P) (hx : ∀ i, x i ∈ spanRange Ψ) :
    ∃ (h : ℕ → L) (N : ℕ), ∀ i, x i ∈ spanBelow Ψ h N := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, 0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h, N, hN⟩ := ih (fun i => x i.castSucc) (fun i => hx _)
    obtain ⟨⟨r, c, hh⟩, hrep⟩ := exists_toSeries_eq Ψ (hx (Fin.last n))
    let h' : ℕ → L := fun i => if i < N then h i else (if hs : i - N < r then hh ⟨i - N, hs⟩ else 0)
    have hle : spanBelow Ψ h N ≤ spanBelow Ψ h' (N + r) := by
      apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, lt_of_lt_of_le hi (Nat.le_add_right _ _), ?_⟩
      simp only [h', if_pos (show i < N from hi)]
    refine ⟨h', N + r, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => hle (hN j)) i
    rw [← hrep]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hs : (s : ℕ) < r := s.2
    refine ⟨N + s, by simp only [Set.mem_Iio]; omega, ?_⟩
    have h1 : ¬ (N + (s : ℕ) < N) := by omega
    have h2 : N + (s : ℕ) - N < r := by omega
    simp only [h', if_neg h1, dif_pos h2]
    congr 2; ext; simp

lemma mem_span_subalgebra_of_coe_mem_span {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] (A : Subalgebra κ R)
    (a0 : ℕ → R) (ha : ∀ s, a0 s ∈ A) (S : Set ℕ) (w : A)
    (hw : (w : R) ∈ Submodule.span κ (a0 '' S)) :
    w ∈ Submodule.span κ ((fun s => (⟨a0 s, ha s⟩ : A)) '' S) := by
  have hmap : (Submodule.span κ ((fun s => (⟨a0 s, ha s⟩ : A)) '' S)).map A.val.toLinearMap =
      Submodule.span κ (a0 '' S) := by
    rw [Submodule.map_span, Set.image_image]; rfl
  rw [← hmap] at hw
  obtain ⟨w', hw', he⟩ := hw
  have : w' = w := Subtype.ext he
  rwa [← this]

lemma exists_flag_reducedSpanSubalgebra (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) (h : ℕ → L) :
    ∃ a : ℕ → reducedSpanSubalgebra Ψ, (∀ γ ∈ (reductionAutHom hb hAtt).range, ∀ s,
      γ (a s) - a s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio s)) ∧
      ∀ N (w : reducedSpanSubalgebra Ψ), (w : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ reductionSpanBelow Ψ h N →
        w ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio N) := by
  obtain ⟨a0, hW, ha⟩ := exists_reductionSpanBelow_eq_span_image_Iio (Ψ := Ψ) h
  have haA : ∀ s, a0 s ∈ reducedSpanSubalgebra Ψ := fun s => mem_reducedSpanSubalgebra_of_mem_reductionSpanBelow Ψ h (s + 1) (ha s)
  refine ⟨fun s => ⟨a0 s, haA s⟩, ?_, fun N w hw => ?_⟩
  · rintro γ ⟨g, rfl⟩ s
    apply mem_span_subalgebra_of_coe_mem_span (reducedSpanSubalgebra Ψ) a0 haA
    show reductionAction Ψ g (a0 s) - a0 s ∈ _
    exact reductionAction_sub_self_mem_span_Iio hb hAtt g.2.1 g.2.2 h a0 hW ha s
  · apply mem_span_subalgebra_of_coe_mem_span (reducedSpanSubalgebra Ψ) a0 haA
    rw [← hW]; exact hw

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

end ReducedSpanFlag
