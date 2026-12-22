module

public import Desingularization.LogResolution.AdditivePolynomials.SupNormPreservation

@[expose] public section

section ExpansionCoeffCardinality

section CoordinateRepresentation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

noncomputable def applyExtendByZero (δ : S.AA ≃+* S.AA) (x : P) : P :=
  by classical exact if hx : x ∈ S.AA then (δ ⟨x, hx⟩ : P) else 0

lemma applyExtendByZero_eq (δ : S.AA ≃+* S.AA) (y : S.AA) : S.applyExtendByZero δ y = δ y := by
  rw [applyExtendByZero, dif_pos y.2]

lemma applyExtendByZero_mem_baseField {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {x : P} (hx : x ∈ S.K') : S.applyExtendByZero δ x ∈ S.K' := by
  have := S.applyExtendByZero_eq δ ⟨x, S.K'_AA x hx⟩
  simp only at this
  rw [this]; exact S.base δ hδ _ hx

lemma applyExtendByZero_one (x : P) (hx : x ∈ S.AA) : S.applyExtendByZero 1 x = x := by
  have := S.applyExtendByZero_eq 1 ⟨x, hx⟩; simpa using this

structure CoordinateRepresentation where
  r : Fin m → ℕ
  p : (l : Fin m) → Fin (r l) → P
  h : (l : Fin m) → Fin (r l) → M
  eq : ∀ l, (X l : MvPowerSeries (Fin m) P) = ∑ s, p l s • S.ex (h l s)

structure CoordinateFrame where
  r : Fin m → ℕ
  h : (l : Fin m) → Fin (r l) → M
  F : (l : Fin m) → S.Frame (h l)
  q : (l : Fin m) → Fin (F l).D → P
  q1 : ∀ l t, ‖q l t‖ ≤ 1
  eq : ∀ l, (X l : MvPowerSeries (Fin m) P) = ∑ t, q l t • S.frameRow (F l).h' (F l).A t

noncomputable def twistedCoordPolynomial (R : S.CoordinateRepresentation) (g : P ≃+* P) (l : Fin m) : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  reduction (∑ s, g.symm (R.p l s) • S.ex (R.h l s))

noncomputable def frameActionPolynomial (C : S.CoordinateFrame) (δ : S.AA ≃+* S.AA) (l : Fin m) : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  ∑ t, MvPolynomial.C (residue (C.q l t)) * reduction (∑ l', S.applyExtendByZero δ ((C.F l).A t l') • S.ex ((C.F l).h' l'))

variable [CompleteSpace P]

lemma nonempty_coordinateRepresentation : Nonempty S.CoordinateRepresentation := by
  choose r p h eq using fun l => S.exists_eq_sum_smul_expansion_of_mem_span _ (S.coord l)
  exact ⟨⟨r, p, h, eq⟩⟩

lemma nonempty_coordinateFrame {A : Subfield P} (hA : S.IsSmallSubfield A) : Nonempty S.CoordinateFrame := by
  choose r h F q q1 eq using fun l => S.exists_X_eq_sum_smul_frameRow hA l
  exact ⟨⟨r, h, F, q, q1, eq⟩⟩

lemma hasIntegralCoeffs_sum_smul_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K') (h : Fin r → M)
    (h1 : ‖∑ s, c s * η (h s)‖ ≤ 1) : HasIntegralCoeffs (∑ s, c s • S.ex (h s)) :=
  (hasIntegralCoeffs_iff_supNorm_le_one (S.hasBoundedCoeffs_sum_smul_expansion c h)).2 (by rw [S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small c hc h]; exact h1)

theorem residue_eq_residueFieldMap_eval_twistedCoordPolynomial (R : S.CoordinateRepresentation) (g : P ≃+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖) (hg : S.PreservesSupNorm (g : P →+* P))
    {z z' : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) (hz' : ∀ l, ‖z' l‖ ≤ 1)
    (hzz : ∀ h, g (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex h)) (l : Fin m) :
    residue (z' l) = residueFieldMap (g : P →+* P) hgn (MvPolynomial.eval (fun i => residue (z i)) (S.twistedCoordPolynomial R g l)) := by
  set f := ∑ s, g.symm (R.p l s) • S.ex (R.h l s)
  have hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f := S.isRestricted_sum_smul_expansion _ _
  have hf1 : HasIntegralCoeffs f := by
    refine (hasIntegralCoeffs_iff_supNorm_le_one (hasBoundedCoeffs_of_isRestricted hf)).2 ?_
    have := hg (R.r l) (fun s => g.symm (R.p l s)) (R.h l)
    simp only [RingHom.coe_coe, RingEquiv.apply_symm_apply] at this
    rw [← this, ← R.eq l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]
  have e : z' l = g (Desingularization.NonarchimedeanAnalysis.evalTsum z f) := by
    have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X z' l
    rw [R.eq l, evalTsum_sum_smul _ _ (fun s => S.restr _) hz'] at e1
    rw [← e1, evalTsum_sum_smul _ _ (fun s => S.restr _) hz, map_sum]
    simp only [map_mul, RingEquiv.apply_symm_apply, hzz]
  rw [e, twistedCoordPolynomial, ← residue_evalTsum hf hf1 hz]
  exact (residueFieldMap_residue (g : P →+* P) hgn (Desingularization.NonarchimedeanAnalysis.evalTsum z f)).symm

theorem residue_eq_eval_frameActionPolynomial {A : Subfield P} (hA : S.IsSmallSubfield A) (C : S.CoordinateFrame) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    {z w : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) (hw : ∀ l, ‖w l‖ ≤ 1) (hmov : MovesResiduePoint η S.ex S.K' δ z w)
    (l : Fin m) : residue (w l) = MvPolynomial.eval (fun i => residue (z i)) (S.frameActionPolynomial C δ l) := by
  set F := C.F l
  have het : ∀ t, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (S.frameRow F.h' F.A t)‖ ≤ 1 := fun t => by
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hw _ (hasBoundedCoeffs_of_isRestricted (S.isRestricted_frameRow _ _ t))).trans ?_
    rw [frameRow, S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ (fun l' => F.hA t l')]; exact F.orth.1 t
  have hδrow : ∀ t, ‖∑ l', S.applyExtendByZero δ (F.A t l') * η (F.h' l')‖ ≤ 1 := fun t => by
    have e : ∑ l', S.applyExtendByZero δ (F.A t l') * η (F.h' l') =
        ∑ l', (δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : P) * η (F.h' l') := by
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← S.applyExtendByZero_eq δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
    rw [e, S.sum_map_mul_eq_map_sum hδ, S.iso δ hδ]
    push_cast
    exact F.orth.1 t
  have hδi : ∀ t, HasIntegralCoeffs (∑ l', S.applyExtendByZero δ (F.A t l') • S.ex (F.h' l')) := fun t =>
    S.hasIntegralCoeffs_sum_smul_expansion hA _ (fun l' => S.applyExtendByZero_mem_baseField hδ (F.hA t l')) _ (hδrow t)
  have hrow : ∀ t, residue (Desingularization.NonarchimedeanAnalysis.evalTsum w (S.frameRow F.h' F.A t)) =
      MvPolynomial.eval (fun i => residue (z i)) (reduction (∑ l', S.applyExtendByZero δ (F.A t l') • S.ex (F.h' l'))) := fun t => by
    rw [← residue_evalTsum (S.isRestricted_sum_smul_expansion _ _) (hδi t) hz]
    have hm := hmov _ (fun l' => ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩) F.h' (fun l' => F.hA t l') (F.orth.1 t)
    have hle2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ l', S.applyExtendByZero δ (F.A t l') • S.ex (F.h' l'))‖ ≤ 1 :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz _ (S.hasBoundedCoeffs_sum_smul_expansion _ _)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδi t))
    rw [residue_eq_residue_iff (het t) hle2, frameRow, evalTsum_sum_smul _ _ (fun s => S.restr _) hw,
      evalTsum_sum_smul _ _ (fun s => S.restr _) hz]
    convert hm using 3
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← S.applyExtendByZero_eq δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
  have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X w l
  rw [C.eq l, evalTsum_sum_smul _ _ (fun t => S.isRestricted_frameRow _ _ t) hw] at e1
  rw [← e1, residue_sum _ _ fun t _ => by
    rw [norm_mul]; nlinarith [C.q1 l t, het t, norm_nonneg (C.q l t), norm_nonneg (Desingularization.NonarchimedeanAnalysis.evalTsum w (S.frameRow F.h' F.A t))]]
  rw [frameActionPolynomial, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [residue_mul (C.q1 l t) (het t), hrow t, map_mul, MvPolynomial.eval_C]

theorem eval_frameActionPolynomial_one {A : Subfield P} (hA : S.IsSmallSubfield A) (C : S.CoordinateFrame) (u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P) (l : Fin m) :
    MvPolynomial.eval u (S.frameActionPolynomial C 1 l) = u l := by
  set F := C.F l
  have hrow : ∀ t, reduction (∑ l', S.applyExtendByZero 1 (F.A t l') • S.ex (F.h' l')) = reduction (S.frameRow F.h' F.A t) := fun t => by
    rw [frameRow]; congr 1; refine Finset.sum_congr rfl fun l' _ => ?_
    rw [S.applyExtendByZero_one _ (S.K'_AA _ (F.hA t l'))]
  have hi : ∀ t, HasIntegralCoeffs (S.frameRow F.h' F.A t) := fun t =>
    S.hasIntegralCoeffs_sum_smul_expansion hA _ (fun l' => F.hA t l') _ (F.orth.1 t)
  have : S.frameActionPolynomial C 1 l = reduction (X l : MvPowerSeries (Fin m) P) := by
    rw [C.eq l, reduction_sum _ _ (fun t _ => isRestricted_smul _ (S.isRestricted_frameRow _ _ t))
      (fun t _ => hasIntegralCoeffs_smul (C.q1 l t) (hi t)), frameActionPolynomial]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [reduction_smul (C.q1 l t) (S.isRestricted_frameRow _ _ t) (hi t), hrow t]
  rw [this, reduction_X, MvPolynomial.eval_X]

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end CoordinateRepresentation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

def expansionCoeffSet : Set P := {x | ∃ (h : M) (I : Fin m →₀ ℕ), x = coeff I (S.ex h)}

lemma card_expansionCoeffSet_le : #S.expansionCoeffSet ≤ max #S.N ℵ₀ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Fin m →₀ ℕ)
  have h1 : #S.expansionCoeffSet ≤ #(M × (Fin m →₀ ℕ)) := by
    refine Cardinal.mk_le_of_surjective (f := fun p : M × (Fin m →₀ ℕ) =>
      (⟨coeff p.2 (S.ex p.1), p.1, p.2, rfl⟩ : S.expansionCoeffSet)) ?_
    rintro ⟨x, h, I, rfl⟩
    exact ⟨(h, I), rfl⟩
  have h2 : #(M × (Fin m →₀ ℕ)) ≤ #(S.N × ULift.{u} ℕ) := by
    refine Cardinal.mk_le_of_injective (f := fun p => (⟨η p.1, S.ηN _⟩, ULift.up (e p.2))) ?_
    rintro ⟨a, I⟩ ⟨b, J⟩ hab
    simp only [Prod.mk.injEq, Subtype.mk.injEq, ULift.up.injEq] at hab
    have hab1 : (a : K) = b := η.toRingHom.injective hab.1
    exact Prod.ext (Subtype.ext hab1) (he hab.2)
  refine h1.trans (h2.trans ?_)
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat,
    Cardinal.lift_aleph0]
  exact (Cardinal.mul_le_max _ _).trans
    (max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))

end ExpansionData

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_subfield_map_mem_card_le (g : P ≃+* P) (T₀ : Set P) :
    ∃ A : Subfield P, T₀ ⊆ A ∧ (∀ x ∈ A, g x ∈ A) ∧ (∀ x ∈ A, g.symm x ∈ A) ∧
      #A ≤ max #T₀ ℵ₀ := by
  let G : RingAut P := g
  set T : Set P := Set.range (fun p : ULift.{u} ℤ × T₀ => (G ^ p.1.down) p.2) with hT
  have hTT : T₀ ⊆ T := fun x hx => ⟨(ULift.up 0, ⟨x, hx⟩), by simp⟩
  have hgT : ∀ x ∈ T, g x ∈ T := by
    rintro _ ⟨⟨n, y⟩, rfl⟩
    refine ⟨(ULift.up (1 + n.down), y), ?_⟩
    simp only
    rw [zpow_one_add, RingAut.mul_apply]
  have hgT' : ∀ x ∈ T, g.symm x ∈ T := by
    rintro _ ⟨⟨n, y⟩, rfl⟩
    refine ⟨(ULift.up (-1 + n.down), y), ?_⟩
    simp only
    rw [zpow_add, zpow_neg_one, RingAut.mul_apply]; rfl
  refine ⟨Subfield.closure T, hTT.trans Subfield.subset_closure, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · have : Subfield.closure T ≤ (Subfield.closure T).comap (g : P →+* P) :=
      Subfield.closure_le.2 fun y hy => Subfield.subset_closure (hgT y hy)
    exact this hx
  · have : Subfield.closure T ≤ (Subfield.closure T).comap (g.symm : P →+* P) :=
      Subfield.closure_le.2 fun y hy => Subfield.subset_closure (hgT' y hy)
    exact this hx
  · refine (Subfield.cardinalMk_closure_le_max T).trans (max_le ?_ (le_max_right _ _))
    refine (Cardinal.mk_range_le).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_int,
      Cardinal.lift_aleph0]
    exact (Cardinal.mul_le_max _ _).trans
      (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ExpansionCoeffCardinality

section CoefficientsInSubring

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {κ : Type u} [Field κ] {m : ℕ}

def HasCoeffsIn (F : Subfield κ) (q : MvPolynomial (Fin m) κ) : Prop := ∀ I, q.coeff I ∈ F

lemma hasCoeffsIn_iff_mem_range_map (F : Subfield κ) (q : MvPolynomial (Fin m) κ) :
    HasCoeffsIn F q ↔ q ∈ Set.range (MvPolynomial.map F.subtype) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h I⟩, rfl⟩
  · intro h I
    by_cases hI : q.coeff I = 0
    · rw [hI]
      exact F.zero_mem
    · obtain ⟨c, hc⟩ :=
        h (MvPolynomial.mem_coeffs_iff.2 ⟨I, MvPolynomial.mem_support_iff.2 hI, rfl⟩)
      rw [← hc]
      exact c.2

lemma hasCoeffsIn_bind₁ {F : Subfield κ} {H : Fin m → MvPolynomial (Fin m) κ} (hH : ∀ l, HasCoeffsIn F (H l))
    {q : MvPolynomial (Fin m) κ} (hq : HasCoeffsIn F q) : HasCoeffsIn F (MvPolynomial.bind₁ H q) := by
  rw [hasCoeffsIn_iff_mem_range_map] at hq ⊢
  obtain ⟨q', rfl⟩ := hq
  choose H' hH' using fun l => (hasCoeffsIn_iff_mem_range_map F (H l)).1 (hH l)
  refine ⟨MvPolynomial.bind₁ H' q', ?_⟩
  rw [MvPolynomial.map_bind₁,
    show (fun i => MvPolynomial.map F.subtype (H' i)) = H from funext hH']

lemma hasCoeffsIn_map {F : Subfield κ} (σ : κ →+* κ) (hσ : ∀ x ∈ F, σ x ∈ F) {q : MvPolynomial (Fin m) κ}
    (hq : HasCoeffsIn F q) : HasCoeffsIn F (MvPolynomial.map σ q) := fun I => by
  rw [MvPolynomial.coeff_map]
  exact hσ _ (hq I)

lemma apply_eval_eq_eval_map (σ : κ →+* κ) (u : Fin m → κ) (q : MvPolynomial (Fin m) κ) :
    σ (MvPolynomial.eval u q) = MvPolynomial.eval (fun i => σ (u i)) (MvPolynomial.map σ q) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  rfl

lemma eval_bind₁ (H : Fin m → MvPolynomial (Fin m) κ) (u : Fin m → κ) (q : MvPolynomial (Fin m) κ) :
    MvPolynomial.eval u (MvPolynomial.bind₁ H q) = MvPolynomial.eval (fun i => MvPolynomial.eval u (H i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.bind₁_X_right]

lemma IsGeneric.map_ringEquiv_symm {F : Subfield κ} {t : Fin m → κ} (ht : IsGeneric F t) (σ : κ ≃+* κ)
    (hσ : ∀ x ∈ F, σ x ∈ F) : IsGeneric F (fun i => σ.symm (t i)) := by
  intro q hq h0
  have h1 := apply_eval_eq_eval_map (σ : κ →+* κ) (fun i => σ.symm (t i)) q
  rw [h0, map_zero] at h1
  simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h1
  replace h1 := h1.symm
  have h2 := ht _ (hasCoeffsIn_map (σ : κ →+* κ) hσ hq) h1
  exact MvPolynomial.map_injective (σ : κ →+* κ) σ.injective (by rw [h2, map_zero])

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end CoefficientsInSubring

section GenericIsometry

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

lemma exists_fin_sum_eq_finsupp_sum_of_zero {R A : Type*} [AddCommMonoid A] [Zero R] (c : M →₀ R) (F : M → R → A) :
    ∃ (r : ℕ) (e : Fin r ≃ c.support), c.sum F = ∑ s, F (e s) (c (e s)) := by
  classical
  refine ⟨c.support.card, c.support.equivFin.symm, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (c.support.equivFin.symm.sum_comp (fun x : c.support => F x (c x))).symm

noncomputable def imageMonoidHom : M →* P := ((η : K →+* P).comp (M.val : M →+* K) : M →+* P)

noncomputable def monoidAlgebraLift : MonoidAlgebra S.K' M →ₐ[S.K'] P := MonoidAlgebra.lift S.K' P M (imageMonoidHom (η := η) (M := M))

lemma monoidAlgebraLift_apply (c : MonoidAlgebra S.K' M) :
    S.monoidAlgebraLift c = c.coeff.sum fun a b => (b : P) * η a := by
  rw [monoidAlgebraLift, MonoidAlgebra.lift_apply]; rfl

lemma monoidAlgebraLift_single (h : M) (b : S.K') : S.monoidAlgebraLift (MonoidAlgebra.single h b) = (b : P) * η h := by
  rw [monoidAlgebraLift, MonoidAlgebra.lift_single]; rfl

noncomputable def monoidAlgebraLiftOf (Q : M →+* P) : MonoidAlgebra S.K' M →ₐ[S.K'] P :=
  MonoidAlgebra.lift S.K' P M (Q : M →* P)

lemma monoidAlgebraLiftOf_apply (Q : M →+* P) (c : MonoidAlgebra S.K' M) :
    S.monoidAlgebraLiftOf Q c = c.coeff.sum fun a b => (b : P) * Q a := by
  rw [monoidAlgebraLiftOf, MonoidAlgebra.lift_apply]; rfl

lemma monoidAlgebraLiftOf_single (Q : M →+* P) (h : M) (b : S.K') :
    S.monoidAlgebraLiftOf Q (MonoidAlgebra.single h b) = (b : P) * Q h := by
  rw [monoidAlgebraLiftOf, MonoidAlgebra.lift_single]; rfl

variable [CompleteSpace P]

lemma norm_monoidAlgebraLiftOf_eq_of_isGeneric {A : Subfield P} (hA : S.IsSmallSubfield A) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgen : IsGeneric (residueSubfieldOfUnitBall A) (fun l => residue (z l))) (Q : M →+* P) (hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h))
    (c : MonoidAlgebra S.K' M) : ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖ := by
  obtain ⟨r, e, h1⟩ := exists_fin_sum_eq_finsupp_sum_of_zero c.coeff (fun a (b : S.K') => (b : P) * Q a)
  have h2 : c.coeff.sum (fun a (b : S.K') => (b : P) * η a) = ∑ s, (c.coeff (e s) : P) * η (e s : M) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.coeff.support]
    exact (e.sum_comp (fun x : c.coeff.support => (c.coeff x : P) * η (x : M))).symm
  rw [monoidAlgebraLiftOf_apply, monoidAlgebraLift_apply, h1, h2]
  simp only [hQ]
  rw [← evalTsum_sum_smul (fun s => (c.coeff (e s) : P)) (fun s => S.ex (e s)) (fun s => S.restr _) hz,
    norm_evalTsum_of_isGeneric (S.isRestricted_sum_smul_expansion _ _) (fun I => ?_) hz hgen,
    S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ (fun s => (c.coeff (e s)).2)]
  rw [map_sum]
  exact A.sum_mem fun s _ => by
    rw [map_smul, smul_eq_mul]; exact A.mul_mem (hA.K'A (c.coeff (e s)).2) (hA.exA _ _)

def fractionSet : Set P := {x | ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ x = S.monoidAlgebraLift a / S.monoidAlgebraLift b}

noncomputable def fractionSubfield : Subfield P where
  carrier := S.fractionSet
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', by
      rw [map_mul, map_mul]; field_simp⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    by_cases ha : S.monoidAlgebraLift a = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [ha, zero_div, _root_.inv_zero, map_zero, zero_div]⟩
    · exact ⟨b, a, ha, by rw [inv_div]⟩

lemma div_monoidAlgebraLiftOf_eq_of_div_eq (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) {a b a' b' : MonoidAlgebra S.K' M}
    (hb : S.monoidAlgebraLift b ≠ 0) (hb' : S.monoidAlgebraLift b' ≠ 0) (h : S.monoidAlgebraLift a / S.monoidAlgebraLift b = S.monoidAlgebraLift a' / S.monoidAlgebraLift b') :
    S.monoidAlgebraLiftOf Q a / S.monoidAlgebraLiftOf Q b = S.monoidAlgebraLiftOf Q a' / S.monoidAlgebraLiftOf Q b' := by
  have hqb : S.monoidAlgebraLiftOf Q b ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb
  have hqb' : S.monoidAlgebraLiftOf Q b' ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb'
  have h1 : S.monoidAlgebraLift (a * b' - a' * b) = 0 := by
    rw [map_sub, map_mul, map_mul]
    rw [div_eq_div_iff hb hb'] at h
    rw [h, sub_self]
  have h2 : S.monoidAlgebraLiftOf Q (a * b' - a' * b) = 0 := by rw [← norm_eq_zero, hiso, h1, norm_zero]
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h2
  rw [div_eq_div_iff hqb hqb']; exact h2

noncomputable def extendFun (Q : M →+* P) (x : S.fractionSubfield) : P :=
  S.monoidAlgebraLiftOf Q (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b).choose /
    S.monoidAlgebraLiftOf Q (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b).choose_spec.choose

lemma extendFun_eq_div (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) (x : S.fractionSubfield) (a b : MonoidAlgebra S.K' M)
    (hb : S.monoidAlgebraLift b ≠ 0) (hx : (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b) : S.extendFun Q x = S.monoidAlgebraLiftOf Q a / S.monoidAlgebraLiftOf Q b := by
  have hs := (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b).choose_spec.choose_spec
  exact S.div_monoidAlgebraLiftOf_eq_of_div_eq Q hiso hs.1 hb (hs.2.symm.trans hx)

noncomputable def extendRingHom (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) : S.fractionSubfield →+* P where
  toFun := S.extendFun Q
  map_one' := by
    rw [S.extendFun_eq_div Q hiso 1 1 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]
  map_mul' x y := by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    rw [S.extendFun_eq_div Q hiso x a b hb hx, S.extendFun_eq_div Q hiso y a' b' hb' hy,
      S.extendFun_eq_div Q hiso (x * y) (a * a') (b * b') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [Subfield.coe_mul, hx, hy, map_mul, map_mul]; field_simp)]
    rw [map_mul, map_mul]; field_simp
  map_zero' := by
    rw [S.extendFun_eq_div Q hiso 0 0 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    have hqb : S.monoidAlgebraLiftOf Q b ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb
    have hqb' : S.monoidAlgebraLiftOf Q b' ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb'
    rw [S.extendFun_eq_div Q hiso x a b hb hx, S.extendFun_eq_div Q hiso y a' b' hb' hy,
      S.extendFun_eq_div Q hiso (x + y) (a * b' + a' * b) (b * b') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [Subfield.coe_add, hx, hy, map_add, map_mul, map_mul, map_mul]; field_simp)]
    rw [map_add, map_mul, map_mul, map_mul]; field_simp

lemma extendRingHom_apply (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) (x : S.fractionSubfield) (a b : MonoidAlgebra S.K' M)
    (hb : S.monoidAlgebraLift b ≠ 0) (hx : (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b) : S.extendRingHom Q hiso x = S.monoidAlgebraLiftOf Q a / S.monoidAlgebraLiftOf Q b :=
  S.extendFun_eq_div Q hiso x a b hb hx

lemma monoidAlgebraLift_mem_smallField (c : MonoidAlgebra S.K' M) : S.monoidAlgebraLift c ∈ S.N := by
  rw [monoidAlgebraLift_apply, Finsupp.sum]
  exact S.N.sum_mem fun a _ => S.N.mul_mem (S.K'_N (c.coeff a).2) (S.ηN _)

theorem exists_isometry_equiv_of_isGeneric (hU : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) {A : Subfield P} (hA : S.IsSmallSubfield A) {z : Fin m → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) (hgen : IsGeneric (residueSubfieldOfUnitBall A) (fun l => residue (z l))) :
    ∃ g₀ : P ≃+* P, (∀ x, ‖g₀ x‖ = ‖x‖) ∧ (∀ x ∈ S.K', g₀ x = x) ∧
      ∀ h : M, g₀ (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) := by
  obtain ⟨gz, -, hgz, -⟩ := S.trans z hz
  set Q : M →+* P := (gz : P →+* P).comp ((η : K →+* P).comp (M.val : M →+* K)) with hQdef
  have hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) := fun h => by rw [← hgz h]; rfl
  have hiso := S.norm_monoidAlgebraLiftOf_eq_of_isGeneric hA hz hgen Q hQ
  have hone : S.monoidAlgebraLift 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hσ : ∀ x : S.fractionSubfield, ‖S.extendRingHom Q hiso x‖ = ‖(x : P)‖ := fun x => by
    obtain ⟨a, b, hb, hx⟩ := x.2
    rw [S.extendRingHom_apply Q hiso x a b hb hx, hx, norm_div, norm_div, hiso, hiso]
  have hLN : (S.fractionSubfield : Set P) ⊆ S.N := by
    rintro _ ⟨a, b, -, rfl⟩
    exact S.N.div_mem (S.monoidAlgebraLift_mem_smallField a) (S.monoidAlgebraLift_mem_smallField b)
  have hcard : Cardinal.mk S.fractionSubfield < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    (Cardinal.mk_le_mk_of_subset hLN).trans_lt S.small.2
  obtain ⟨g, hg, hgσ⟩ := hU P ⟨S.ac, S.sphP, S.onto⟩ S.fractionSubfield (S.extendRingHom Q hiso) hσ (Or.inl ⟨S.small.1, hcard⟩)
  refine ⟨g, hg, fun x hx => ?_, fun h => ?_⟩
  · have hxL : x ∈ S.fractionSubfield := ⟨MonoidAlgebra.single 1 ⟨x, hx⟩, 1, hone, by
      rw [map_one, div_one, monoidAlgebraLift_single]; simp⟩
    have := hgσ ⟨x, hxL⟩
    rw [S.extendRingHom_apply Q hiso ⟨x, hxL⟩ (MonoidAlgebra.single 1 ⟨x, hx⟩) 1 hone
      (by rw [map_one, div_one, monoidAlgebraLift_single]; simp)] at this
    rw [this, map_one, div_one, monoidAlgebraLiftOf_single, map_one, mul_one]
  · have hxL : η h ∈ S.fractionSubfield := ⟨MonoidAlgebra.single h 1, 1, hone, by
      rw [map_one, div_one, monoidAlgebraLift_single]; simp⟩
    have := hgσ ⟨η h, hxL⟩
    rw [S.extendRingHom_apply Q hiso ⟨η h, hxL⟩ (MonoidAlgebra.single h 1) 1 hone
      (by rw [map_one, div_one, monoidAlgebraLift_single]; simp)] at this
    rw [this, map_one, div_one, monoidAlgebraLiftOf_single, ← hQ]; simp

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end GenericIsometry

section FrameActionReduction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

lemma norm_apply_of_trivialOnGraded {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (g : P ≃ₐ[k] P) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h1 := hg x hx
  have e : g x = (g x - x) + x := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le]

lemma residue_mem_residueSubfieldOfUnitBall {P : Type u} [NormedField P] [IsUltrametricDist P] {A : Subfield P} {a : P}
    (ha : a ∈ A) : residue a ∈ residueSubfieldOfUnitBall A := by
  by_cases h : ‖a‖ ≤ 1
  · exact residue_mem_residueSubfieldOfUnitBall_of_norm_le_one ha h
  · rw [residue, dif_neg h]; exact (residueSubfieldOfUnitBall A).zero_mem

section
variable {κ : Type u} [Field κ] {m : ℕ} {F : Subfield κ}

lemma hasCoeffsIn_mul {p q : MvPolynomial (Fin m) κ} (hp : HasCoeffsIn F p) (hq : HasCoeffsIn F q) : HasCoeffsIn F (p * q) := by
  rw [hasCoeffsIn_iff_mem_range_map] at hp hq ⊢
  obtain ⟨p', rfl⟩ := hp; obtain ⟨q', rfl⟩ := hq
  exact ⟨p' * q', map_mul _ _ _⟩

lemma hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) κ) (h : ∀ i ∈ s, HasCoeffsIn F (f i)) :
    HasCoeffsIn F (∑ i ∈ s, f i) := fun I => by
  rw [MvPolynomial.coeff_sum]; exact F.sum_mem fun i hi => h i hi I

lemma hasCoeffsIn_C {a : κ} (ha : a ∈ F) : HasCoeffsIn F (MvPolynomial.C a : MvPolynomial (Fin m) κ) := fun I => by
  rw [MvPolynomial.coeff_C]; split_ifs
  · exact ha
  · exact F.zero_mem

end

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

lemma isSmallSubfield_of_card_le (A : Subfield P) (hN : ∀ x ∈ S.N, x ∈ A) (hc : S.expansionCoeffSet ⊆ A) (hcard : #A ≤ max #S.N ℵ₀) :
    S.IsSmallSubfield A where
  K'A := fun x hx => hN x (S.K'_N hx)
  exA := fun h I => hc ⟨h, I, rfl⟩
  small := by
    have h1 : #(residueSubfieldOfUnitBall A) ≤ max #S.N ℵ₀ :=
      (mk_residueSubfieldOfUnitBall_le A).trans (max_le hcard (le_max_right _ _))
    exact max_lt (h1.trans_lt (max_lt S.small.2 S.small.1)) S.small.1

lemma hasCoeffsIn_reduction {A : Subfield P} {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hA : ∀ I, coeff I f ∈ A) :
    HasCoeffsIn (residueSubfieldOfUnitBall A) (reduction f) := fun I => by rw [coeff_reduction hf]; exact residue_mem_residueSubfieldOfUnitBall (hA I)

lemma hasCoeffsIn_reduction_sum_smul_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ A) (h : Fin r → M) :
    HasCoeffsIn (residueSubfieldOfUnitBall A) (reduction (∑ s, c s • S.ex (h s))) :=
  hasCoeffsIn_reduction (S.isRestricted_sum_smul_expansion c h) fun I => by
    rw [map_sum]
    exact A.sum_mem fun s _ => by rw [map_smul, smul_eq_mul]; exact A.mul_mem (hc s) (hA.exA _ _)

lemma hasCoeffsIn_frameActionPolynomial {A : Subfield P} (hA : S.IsSmallSubfield A) (C : S.CoordinateFrame) (hq : ∀ l t, C.q l t ∈ A)
    {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (l : Fin m) : HasCoeffsIn (residueSubfieldOfUnitBall A) (S.frameActionPolynomial C δ l) :=
  hasCoeffsIn_sum _ _ fun t _ => hasCoeffsIn_mul (hasCoeffsIn_C (residue_mem_residueSubfieldOfUnitBall (hq l t)))
    (S.hasCoeffsIn_reduction_sum_smul_expansion hA _ (fun l' => hA.K'A (S.applyExtendByZero_mem_baseField hδ ((C.F l).hA t l'))) _)

variable [CompleteSpace P]

lemma movesResiduePoint_zero_of_residue_eq_zero {A : Subfield P} (hA : S.IsSmallSubfield A) {δ : S.AA ≃+* S.AA} {w : Fin m → P} (hw : ∀ l, ‖w l‖ ≤ 1)
    (hmov : MovesResiduePoint η S.ex S.K' δ 0 w) (h0 : ∀ l, residue (w l) = 0) : MovesResiduePoint η S.ex S.K' δ 0 0 := by
  intro r c h hc hle
  have hm := hmov r c h hc hle
  set f := ∑ s, (c s : P) • S.ex (h s)
  have hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f := S.isRestricted_sum_smul_expansion _ _
  have hf1 : HasIntegralCoeffs f := S.hasIntegralCoeffs_sum_smul_expansion hA _ hc _ hle
  have hz0 : ∀ l, ‖(0 : Fin m → P) l‖ ≤ 1 := fun l => by simp
  have eX : ∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum w (S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.evalTsum w f :=
    (evalTsum_sum_smul _ _ (fun s => S.restr _) hw).symm
  have eY : ∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 f :=
    (evalTsum_sum_smul _ _ (fun s => S.restr _) hz0).symm
  have hX1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w f‖ ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hw f (hasBoundedCoeffs_of_isRestricted hf)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf1)
  have hY1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum 0 f‖ ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz0 f (hasBoundedCoeffs_of_isRestricted hf)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf1)
  have hXY : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w f - Desingularization.NonarchimedeanAnalysis.evalTsum 0 f‖ < 1 := by
    rw [← residue_eq_residue_iff hX1 hY1, residue_evalTsum hf hf1 hw, residue_evalTsum hf hf1 hz0]
    rw [show (fun l => residue (w l)) = fun l => residue ((0 : Fin m → P) l) from funext fun l => by
      rw [h0 l]; simp [residue_zero]]
  rw [eX] at hm
  rw [eY]
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum 0 f - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex (h s)) =
      -(Desingularization.NonarchimedeanAnalysis.evalTsum w f - Desingularization.NonarchimedeanAnalysis.evalTsum 0 f) + (Desingularization.NonarchimedeanAnalysis.evalTsum w f - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex (h s))) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hm)
  rwa [norm_neg]

lemma eval_reduction_applyExtendByZero_eq_of_fixes {δ : S.AA ≃+* S.AA} (u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) {r : ℕ} {h : Fin r → M} (F : S.Frame h)
    (t : Fin F.D) :
    MvPolynomial.eval u (reduction (∑ l', S.applyExtendByZero δ (F.A t l') • S.ex (F.h' l'))) =
      MvPolynomial.eval u (reduction (∑ l', S.applyExtendByZero 1 (F.A t l') • S.ex (F.h' l'))) := by
  have h1 := hfix _ (fun l' => ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩) F.h' (fun l' => F.hA t l') (F.orth.1 t)
  have e1 : ∑ l', S.applyExtendByZero δ (F.A t l') • S.ex (F.h' l') =
      ∑ l', (δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : P) • S.ex (F.h' l') :=
    Finset.sum_congr rfl fun l' _ => by rw [← S.applyExtendByZero_eq δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
  have e2 : ∑ l', S.applyExtendByZero 1 (F.A t l') • S.ex (F.h' l') =
      ∑ l', ((⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : S.AA) : P) • S.ex (F.h' l') :=
    Finset.sum_congr rfl fun l' _ => by rw [S.applyExtendByZero_one _ (S.K'_AA _ (F.hA t l'))]
  rw [e1, e2]; exact h1

lemma eval_frameActionPolynomial_eq_of_fixes (C : S.CoordinateFrame) {δ : S.AA ≃+* S.AA} (u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) (l : Fin m) :
    MvPolynomial.eval u (S.frameActionPolynomial C δ l) = MvPolynomial.eval u (S.frameActionPolynomial C 1 l) := by
  rw [frameActionPolynomial, frameActionPolynomial, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_mul, S.eval_reduction_applyExtendByZero_eq_of_fixes u hfix (C.F l) t]

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end FrameActionReduction

section ReductionTriviality

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

lemma mk_union_le_of_le {P : Type u} {a b : Set P} {c : Cardinal.{u}} (ha : Cardinal.mk a ≤ c)
    (hb : Cardinal.mk b ≤ c) (hc : ℵ₀ ≤ c) : Cardinal.mk (a ∪ b : Set P) ≤ c :=
  (Cardinal.mk_union_le a b).trans (Cardinal.add_le_of_le hc ha hb)

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

variable [CompleteSpace P]

theorem eq_one_of_eval_reduction_eq (hU : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {z₀ : Fin m → P}
    (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval (fun l => residue (z₀ l)) (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval (fun l => residue (z₀ l)) (reduction (∑ s, (c s : P) • S.ex (h s)))) : δ = 1 := by
  classical
  haveI : IsAlgClosed P := S.ac
  haveI : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_normResidueField
  have hc0 : ℵ₀ ≤ max (Cardinal.mk S.N) ℵ₀ := le_max_right _ _
  have hT₀ : Cardinal.mk ((S.N : Set P) ∪ S.expansionCoeffSet : Set P) ≤ max (Cardinal.mk S.N) ℵ₀ :=
    mk_union_le_of_le (le_max_left _ _) S.card_expansionCoeffSet_le hc0
  obtain ⟨A₀, hA₀T, -, -, hA₀c⟩ := exists_subfield_map_mem_card_le (RingEquiv.refl P) ((S.N : Set P) ∪ S.expansionCoeffSet)
  have hA₀ : S.IsSmallSubfield A₀ := S.isSmallSubfield_of_card_le A₀ (fun x hx => hA₀T (Or.inl hx)) (fun x hx => hA₀T (Or.inr hx))
    (hA₀c.trans (max_le hT₀ hc0))
  obtain ⟨C⟩ := S.nonempty_coordinateFrame hA₀
  obtain ⟨R⟩ := S.nonempty_coordinateRepresentation
  obtain ⟨g, hgG, hgz, hgB⟩ := S.trans z₀ hz₀
  set ge : P ≃+* P := g.toRingEquiv with hge
  have hgn : ∀ x, ‖ge x‖ = ‖x‖ := norm_apply_of_trivialOnGraded g hgG
  have hgn' : ∀ x, ‖ge.symm x‖ = ‖x‖ := fun x => by rw [← hgn, RingEquiv.apply_symm_apply]
  have hgK : S.PreservesSupNorm (ge : P →+* P) := hgB
  have hgK' := S.preservesSupNorm_symm ge hgK
  set E : Set P := (⋃ l, Set.range (R.p l)) ∪ (⋃ l, Set.range (C.q l)) with hEdef
  have hE : Cardinal.mk E ≤ max (Cardinal.mk S.N) ℵ₀ := by
    have hcount : E.Countable := (Set.countable_iUnion fun l => Set.countable_range _).union
      (Set.countable_iUnion fun l => Set.countable_range _)
    haveI := hcount.to_subtype
    exact (Cardinal.mk_le_aleph0_iff.2 inferInstance).trans hc0
  obtain ⟨A, hAT, hgA, hgA', hAc⟩ := exists_subfield_map_mem_card_le ge (((S.N : Set P) ∪ S.expansionCoeffSet) ∪ E)
  have hA : S.IsSmallSubfield A := S.isSmallSubfield_of_card_le A (fun x hx => hAT (Or.inl (Or.inl hx))) (fun x hx => hAT (Or.inl (Or.inr hx)))
    (hAc.trans (max_le (mk_union_le_of_le hT₀ hE hc0) hc0))
  have hpA : ∀ l s, R.p l s ∈ A := fun l s => hAT (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨l, s, rfl⟩)))
  have hqA : ∀ l t, C.q l t ∈ A := fun l t => hAT (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨l, t, rfl⟩)))
  set gb := residueFieldMap (ge : P →+* P) hgn with hgbdef
  set gb' := residueFieldMap (ge.symm : P →+* P) hgn' with hgb'def
  have hgbrs : ∀ x, gb (residue x) = residue (ge x) := fun x => residueFieldMap_residue (ge : P →+* P) hgn x
  have hgb'rs : ∀ x, gb' (residue x) = residue (ge.symm x) := fun x => residueFieldMap_residue (ge.symm : P →+* P) hgn' x
  have hgbb : ∀ x, gb (gb' x) = x := fun x => by
    obtain ⟨a, -, rfl⟩ := exists_norm_le_one_residue_eq x
    rw [hgb'rs, hgbrs, RingEquiv.apply_symm_apply]
  have hgb'b : ∀ x, gb' (gb x) = x := fun x => by
    obtain ⟨a, -, rfl⟩ := exists_norm_le_one_residue_eq x
    rw [hgbrs, hgb'rs, RingEquiv.symm_apply_apply]
  set gE : Desingularization.NonarchimedeanAnalysis.NormResidueField P ≃+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := RingEquiv.ofRingHom gb gb' (RingHom.ext hgbb) (RingHom.ext hgb'b)
  have hFs : ∀ x ∈ residueSubfieldOfUnitBall A, gb x ∈ residueSubfieldOfUnitBall A := by
    have : residueSubfieldOfUnitBall A ≤ (residueSubfieldOfUnitBall A).comap gb := Subfield.closure_le.2 fun x hx => by
      obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
      show gb (residue a) ∈ residueSubfieldOfUnitBall A
      rw [hgbrs]; exact residue_mem_residueSubfieldOfUnitBall (hgA a ha)
    exact fun x hx => this hx
  set G : (Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P) → Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun u l => gb (MvPolynomial.eval u (S.twistedCoordPolynomial R ge l)) with hGdef
  set G' : (Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P) → Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun u l => gb' (MvPolynomial.eval u (S.twistedCoordPolynomial R ge.symm l))
    with hG'def
  have hG : ∀ {z z' : Fin m → P}, (∀ l, ‖z l‖ ≤ 1) → (∀ l, ‖z' l‖ ≤ 1) →
      (∀ h, ge (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex h)) → (fun l => residue (z' l)) = G (fun l => residue (z l)) :=
    fun hz hz' hzz => funext fun l => S.residue_eq_residueFieldMap_eval_twistedCoordPolynomial R ge hgn hgK hz hz' hzz l
  have hG' : ∀ {z z' : Fin m → P}, (∀ l, ‖z l‖ ≤ 1) → (∀ l, ‖z' l‖ ≤ 1) →
      (∀ h, ge.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex h)) → (fun l => residue (z' l)) = G' (fun l => residue (z l)) :=
    fun hz hz' hzz => funext fun l => S.residue_eq_residueFieldMap_eval_twistedCoordPolynomial R ge.symm hgn' hgK' hz hz' hzz l
  have hGG' : ∀ u, G' (G u) = u := fun u => by
    choose z hz1 hzr using fun i => exists_norm_le_one_residue_eq (u i)
    obtain ⟨z', hz'1, hzz'⟩ := S.exists_point_map_evalTsum_eq ge hgn hgK hz1
    obtain ⟨z'', hz''1, hzz''⟩ := S.exists_point_map_evalTsum_eq ge.symm hgn' hgK' hz'1
    have heq : z'' = z := S.eq_of_evalTsum_expansion_eq hz''1 hz1 fun h => by
      rw [← hzz'' h, ← hzz' h, RingEquiv.symm_apply_apply]
    have hu : u = fun l => residue (z l) := funext fun l => (hzr l).symm
    rw [hu, ← hG hz1 hz'1 hzz', ← hG' hz'1 hz''1 hzz'', heq]
  have hG'G : ∀ u, G (G' u) = u := fun u => by
    choose z hz1 hzr using fun i => exists_norm_le_one_residue_eq (u i)
    obtain ⟨z', hz'1, hzz'⟩ := S.exists_point_map_evalTsum_eq ge.symm hgn' hgK' hz1
    obtain ⟨z'', hz''1, hzz''⟩ := S.exists_point_map_evalTsum_eq ge hgn hgK hz'1
    have heq : z'' = z := S.eq_of_evalTsum_expansion_eq hz''1 hz1 fun h => by
      rw [← hzz'' h, ← hzz' h, RingEquiv.apply_symm_apply]
    have hu : u = fun l => residue (z l) := funext fun l => (hzr l).symm
    rw [hu, ← hG' hz1 hz'1 hzz', ← hG hz'1 hz''1 hzz'', heq]
  set H : Fin m → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun l => MvPolynomial.map gb (S.twistedCoordPolynomial R ge l) with hHdef
  have hHF : ∀ l, HasCoeffsIn (residueSubfieldOfUnitBall A) (H l) := fun l =>
    hasCoeffsIn_map gb hFs (S.hasCoeffsIn_reduction_sum_smul_expansion hA _ (fun s => hgA' _ (hpA l s)) _)
  have hGH : ∀ u l, G u l = MvPolynomial.eval (fun i => gb (u i)) (H l) := fun u l =>
    apply_eval_eq_eval_map gb u _
  obtain ⟨t, ht⟩ := exists_isGeneric (residueSubfieldOfUnitBall A) hA.small m
  choose z'' hz''1 hz''r using fun i => exists_norm_le_one_residue_eq (gb' (t i))
  have hgen'' : IsGeneric (residueSubfieldOfUnitBall A) (fun i => residue (z'' i)) := by
    have h1 := ht.map_ringEquiv_symm gE hFs
    have h2 : (fun i => residue (z'' i)) = fun i => gE.symm (t i) := funext fun i => hz''r i
    rw [h2]; exact h1
  obtain ⟨z, hz1, hzz⟩ := S.exists_point_map_evalTsum_eq ge hgn hgK hz''1
  have hzr : (fun l => residue (z l)) = fun l => MvPolynomial.eval t (H l) := by
    rw [hG hz''1 hz1 hzz]; funext l; rw [hGH]
    rw [show (fun i => gb (residue (z'' i))) = t from funext fun i => by rw [hz''r, hgbb]]
  have hgen : IsGeneric (residueSubfieldOfUnitBall A) (fun l => residue (z l)) := by
    intro q hq h0
    rw [hzr] at h0
    have h1 : MvPolynomial.bind₁ H q = 0 := ht _ (hasCoeffsIn_bind₁ hHF hq) (by rw [eval_bind₁]; exact h0)
    apply MvPolynomial.funext; intro v
    have hv : v = fun l => MvPolynomial.eval (fun i => gb (G' v i)) (H l) := by
      funext l; rw [← hGH, hG'G]
    rw [hv, map_zero, ← eval_bind₁, h1, map_zero]
  obtain ⟨g₀, hg₀n, hg₀K, hg₀z⟩ := S.exists_isometry_equiv_of_isGeneric hU hA hz1 hgen
  obtain ⟨g₁, hg₁n, hg₁K, hg₁z⟩ := S.exists_isometry_equiv_of_isGeneric hU hA hz''1 hgen''
  have hB₀ : S.PreservesSupNorm (g₀ : P →+* P) := fun r c h => S.supNorm_sum_map_smul_expansion_eq hA g₀ hg₀n hg₀K c h
  have hB₁ : S.PreservesSupNorm (g₁ : P →+* P) := fun r c h => S.supNorm_sum_map_smul_expansion_eq hA g₁ hg₁n hg₁K c h
  obtain ⟨hA1, -⟩ := S.movesResiduePoint_and_distLtOne_at_image g₀ hg₀n hg₀K hB₀ hz1 hg₀z
  obtain ⟨-, hA2⟩ := S.movesResiduePoint_and_distLtOne_at_image g₁ hg₁n hg₁K hB₁ hz''1 hg₁z
  obtain ⟨w, hw1, hnear, hmovw⟩ := hA1 δ hδ
  have hwr : ∀ l, residue (w l) = MvPolynomial.eval (fun i => residue (z i)) (S.frameActionPolynomial C δ l) :=
    fun l => S.residue_eq_eval_frameActionPolynomial hA C hδ hz1 hw1 hmovw l
  obtain ⟨w'', hw''1, hww⟩ := S.exists_point_map_evalTsum_eq ge.symm hgn' hgK' hw1
  have hnear'' : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => Desingularization.NonarchimedeanAnalysis.evalTsum z'' (S.ex h)) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum w'' (S.ex h)) := by
    have h1 := distLtOne_map ge.symm hgn' hnear
    have e1 : ∀ h, ge.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z'' (S.ex h) := fun h => by
      rw [← hzz h, RingEquiv.symm_apply_apply]
    simp only [e1, hww] at h1; exact h1
  obtain ⟨δ', hδ', hmov'⟩ := hA2 w'' hw''1 hnear''
  have hw''r : ∀ l, residue (w'' l) = MvPolynomial.eval (fun i => residue (z'' i)) (S.frameActionPolynomial C δ' l) :=
    fun l => S.residue_eq_eval_frameActionPolynomial hA C hδ' hz''1 hw''1 hmov' l
  have hwG : (fun l => residue (w l)) = G (fun l => residue (w'' l)) :=
    hG hw''1 hw1 fun h => by rw [← hww h, RingEquiv.apply_symm_apply]
  have hpoly : ∀ l, MvPolynomial.bind₁ H (S.frameActionPolynomial C δ l) =
      MvPolynomial.bind₁ (fun i => MvPolynomial.map gb (S.frameActionPolynomial C δ' i)) (H l) := by
    intro l
    refine ht.eq_of_eval_eq (hasCoeffsIn_bind₁ hHF (S.hasCoeffsIn_frameActionPolynomial hA C hqA hδ l))
      (hasCoeffsIn_bind₁ (fun i => hasCoeffsIn_map gb hFs (S.hasCoeffsIn_frameActionPolynomial hA C hqA hδ' i)) (hHF l)) ?_
    rw [eval_bind₁, eval_bind₁, show (fun i => MvPolynomial.eval t (H i)) = fun i => residue (z i) from hzr.symm,
      ← hwr l, congrFun hwG l, hGH]
    have et : (fun j => gb (residue (z'' j))) = t := funext fun j => by rw [hz''r, hgbb]
    rw [show (fun i => gb (residue (w'' i))) = fun i => MvPolynomial.eval t (MvPolynomial.map gb (S.frameActionPolynomial C δ' i)) from
      funext fun i => by rw [hw''r i, apply_eval_eq_eval_map gb, et]]
  have hid : ∀ u l, MvPolynomial.eval (G u) (S.frameActionPolynomial C δ l) =
      G (fun i => MvPolynomial.eval u (S.frameActionPolynomial C δ' i)) l := by
    intro u l
    have h1 := congrArg (MvPolynomial.eval (fun i => gb (u i))) (hpoly l)
    rw [eval_bind₁, eval_bind₁] at h1
    have e1 : G u = fun i => MvPolynomial.eval (fun j => gb (u j)) (H i) := funext fun i => hGH u i
    have e2 : (fun i => gb (MvPolynomial.eval u (S.frameActionPolynomial C δ' i))) =
        fun i => MvPolynomial.eval (fun j => gb (u j)) (MvPolynomial.map gb (S.frameActionPolynomial C δ' i)) :=
      funext fun i => apply_eval_eq_eval_map gb u _
    rw [hGH, e1, e2]; exact h1
  have hG0 : G (fun _ => 0) = fun l => residue (z₀ l) := by
    have h1 := hG (z := 0) (fun l => by simp) hz₀ (fun h => by rw [S.evalTsum_zero_expansion]; exact hgz h)
    rw [h1, show (fun l => residue ((0 : Fin m → P) l)) = fun _ => (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField P) from funext fun l => by simp [residue_zero]]
  have hD0 : ∀ l, MvPolynomial.eval (fun l => residue (z₀ l)) (S.frameActionPolynomial C δ l) = residue (z₀ l) := fun l => by
    rw [S.eval_frameActionPolynomial_eq_of_fixes C _ hfix l, S.eval_frameActionPolynomial_one hA C]
  have hδ'0 : ∀ i, MvPolynomial.eval (fun _ => 0) (S.frameActionPolynomial C δ' i) = 0 := by
    have h1 : G (fun i => MvPolynomial.eval (fun _ => 0) (S.frameActionPolynomial C δ' i)) = G (fun _ => 0) := by
      funext l; rw [← hid, hG0, hD0]
    have h2 := congrArg G' h1
    rw [hGG', hGG'] at h2
    exact congrFun h2
  have hz0 : ∀ l, ‖(0 : Fin m → P) l‖ ≤ 1 := fun l => by simp
  have hδ'1 : δ' = 1 := by
    obtain ⟨w₁, hw₁1, -, hmov₁⟩ := S.cls2 δ' hδ'
    refine S.cls3 δ' hδ' (S.movesResiduePoint_zero_of_residue_eq_zero hA hw₁1 hmov₁ fun l => ?_)
    rw [S.residue_eq_eval_frameActionPolynomial hA C hδ' hz0 hw₁1 hmov₁ l]
    rw [show (fun i => residue ((0 : Fin m → P) i)) = fun _ => (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField P) from funext fun i => by simp [residue_zero]]
    exact hδ'0 l
  subst hδ'1
  have hDid : ∀ v l, MvPolynomial.eval v (S.frameActionPolynomial C δ l) = v l := by
    intro v l
    have h1 := hid (G' v) l
    rw [hG'G] at h1
    rw [h1]
    have h2 : (fun i => MvPolynomial.eval (G' v) (S.frameActionPolynomial C 1 i)) = G' v := funext fun i => S.eval_frameActionPolynomial_one hA C _ i
    rw [h2, hG'G]
  obtain ⟨w₂, hw₂1, -, hmov₂⟩ := S.cls2 δ hδ
  refine S.cls3 δ hδ (S.movesResiduePoint_zero_of_residue_eq_zero hA hw₂1 hmov₂ fun l => ?_)
  rw [S.residue_eq_eval_frameActionPolynomial hA C hδ hz0 hw₂1 hmov₂ l, hDid]
  simp [residue_zero]

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ReductionTriviality
