module

public import Desingularization.LogResolution.AdditivePolynomials.SupNormPreservation

@[expose] public section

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
