module

public import Desingularization.LogResolution.UniformizationStates.AlgebraicOverZMod
public import Desingularization.LogResolution.UniformizationStates.DenseAdjoinConnectedness
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

section RangeIntermediateField

open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [Algebra C S]
  [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

def rangeIntermediateField (p : ℕ) [Fact p.Prime] (C S : Type u) [Field C] [NormedField S] [Algebra C S] [IsAlgClosed C]
    [Algebra (ZMod p) S] [Algebra (ZMod p) C] : IntermediateField (algebraicClosure (ZMod p) S) S :=
  Subfield.toIntermediateField (algebraMap C S).fieldRange fun c =>
    mem_range_of_isAlgebraic_zmod (p := p) (algebraMap C S) (mem_algebraicClosure_iff.mp c.2)

theorem isAlgClosed_rangeIntermediateField : IsAlgClosed (rangeIntermediateField p C S) := by
  let f : C →+* rangeIntermediateField p C S :=
    { toFun := fun c => ⟨algebraMap C S c, c, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf : Function.Bijective f := ⟨fun a b h => (algebraMap C S).injective
    (congrArg Subtype.val h), fun ⟨x, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
  exact IsAlgClosed.of_ringEquiv C _ (RingEquiv.ofBijective f hf)

end
end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end RangeIntermediateField

section TypeFourPoints

open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

theorem isSeparable_of_separable_of_coeff_mem {K S : Type*} [Field K] [Field S] [Algebra K S] (F : IntermediateField K S)
    {x : S} (P : S[X]) (hP : P.Separable) (hx : P.eval x = 0) (hc : ∀ i, P.coeff i ∈ F) :
    IsSeparable F x := by
  obtain ⟨Q, hQ'⟩ : P ∈ Polynomial.lifts (algebraMap F S) :=
    (lifts_iff_coeff_lifts P).mpr fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩
  have hQ : Q.map (algebraMap F S) = P := hQ'
  have hQs : Q.Separable := (separable_map (algebraMap F S)).mp (by rw [hQ]; exact hP)
  have hQx : aeval x Q = 0 := by rw [aeval_def, ← eval_map, hQ, hx]
  exact hQs.of_dvd (minpoly.dvd F x hQx)

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [IsUltrametricDist S]
  [Algebra C S] [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

theorem isTypeFour_of_forall_exists_lt {T : S} {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖) :
    Desingularization.LogResolution.Henselization.IsTypeFour NormedField.valuation (rangeIntermediateField p C S) T := by
  have hlow : ∀ c : rangeIntermediateField p C S, (⟨δ, hδ.le⟩ : ℝ≥0) ≤ NormedField.valuation (T - (c : S)) := by
    rintro ⟨x, c, rfl⟩
    show δ ≤ ‖T - algebraMap C S c‖
    exact hTδ c
  refine ⟨lt_of_lt_of_le (show (0 : ℝ≥0) < ⟨δ, hδ.le⟩ from hδ) (le_ciInf hlow), ?_⟩
  rintro _ ⟨c, rfl⟩ heq
  obtain ⟨c', hc'⟩ := hTim c
  have h1 : LocalMonomialization.valDist NormedField.valuation T (rangeIntermediateField p C S) ≤
      NormedField.valuation (T - algebraMap C S c') :=
    ciInf_le (OrderBot.bddBelow _) (⟨algebraMap C S c', c', rfl⟩ : rangeIntermediateField p C S)
  rw [← heq] at h1
  have h2 : NormedField.valuation (T - algebraMap C S c') < NormedField.valuation (T - algebraMap C S c) :=
    hc'
  exact absurd h1 (not_le.mpr h2)

theorem mem_rangeIntermediateField_sup_adjoin_of_mem_adjoin {T : S} {y : S} (hy : y ∈ IntermediateField.adjoin C {T}) :
    y ∈ (rangeIntermediateField p C S ⊔ IntermediateField.adjoin (algebraicClosure (ZMod p) S) {T}) := by
  set L := rangeIntermediateField p C S ⊔ IntermediateField.adjoin (algebraicClosure (ZMod p) S) {T}
  have hT : T ∈ L := (le_sup_right : _ ≤ L) (mem_adjoin_simple_self _ T)
  have hA : ∀ P : C[X], aeval T P ∈ L := by
    intro P
    rw [aeval_eq_sum_range]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact L.mul_mem ((le_sup_left : _ ≤ L) ⟨P.coeff i, rfl⟩) (pow_mem hT i)
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff C y).mp hy
  exact L.div_mem (hA P) (hA Q)

end
end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end TypeFourPoints

section TypeFourConnectedness

open Polynomial IntermediateField Desingularization.LogResolution.Henselization
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem exists_connected_intermediateField_of_isTypeFour (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) {C S : Type u} [NormedField C] [NormedField S]
    [IsUltrametricDist S] [IsAlgClosed S] [NormedAlgebra C S] [IsAlgClosed C] [CharP C p]
    (T : S) {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖)
    (s : Finset S) (hs : ∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧
      ∀ i, P.coeff i ∈ IntermediateField.adjoin C {T}) :
    ∃ H : IntermediateField C S, T ∈ H ∧ (∀ x ∈ s, x ∈ H) ∧
      ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
        IsConnected (tensorSpectrum C H N') := by
  letI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra (ZMod p) C := ZMod.algebra C p
  set k := algebraicClosure (ZMod p) S
  haveI : Desingularization.PerfectBaseField k := @Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k _ (IsAlgClosure.isAlgClosed (ZMod p))
  haveI : CharP k p := (algebraMap k S).charP (algebraMap k S).injective p
  set w : Valuation S ℝ≥0 := NormedField.valuation
  have hw : IsTrivialOn k S w := isTrivialOn_algebraicClosure_zmod (p := p)
  have hTow : SeparableExtensionTypeFourHenselization k S w := separableExtensionTypeFourHenselization hw (HenselizationAndApproximation.henselizationHasIsometricConjugates p hw) (HenselizationAndApproximation.isometricConjugatesHenselianUp hw)
    (HenselizationAndApproximation.typeFourPointProperties hw) (containsArtinSchreierExtension_of_isTrivialOn hw) (HenselizationAndApproximation.artinSchreierTypeFourPoint p hw)
  haveI hC' : IsAlgClosed (rangeIntermediateField p C S) := isAlgClosed_rangeIntermediateField
  set L := rangeIntermediateField p C S ⊔ IntermediateField.adjoin k {T}
  set F := HenselizationField.henselizationField w L
  have hLF : ∀ y ∈ L, y ∈ F := fun y hy => HenselizationField.self_subset_henselization w L hy
  have h4 := isTypeFour_of_forall_exists_lt (p := p) hδ hTδ hTim
  obtain ⟨T₁, h41, hH⟩ := hTow (rangeIntermediateField p C S) F T s hC' h4 rfl (fun x hx => by
    obtain ⟨P, hP, hPx, hPc⟩ := hs x hx
    exact isSeparable_of_separable_of_coeff_mem F P hP hPx fun i => hLF _ (mem_rangeIntermediateField_sup_adjoin_of_mem_adjoin (hPc i)))
  set L₁ := rangeIntermediateField p C S ⊔ IntermediateField.adjoin k {T₁}
  set H₁ := HenselizationField.henselizationField w L₁
  let H : IntermediateField C S := Subfield.toIntermediateField H₁.toSubfield fun c =>
    HenselizationField.self_subset_henselization w L₁ ((le_sup_left : _ ≤ L₁) ⟨c, rfl⟩)
  have memH : ∀ y, y ∈ F ⊔ IntermediateField.adjoin k (↑s : Set S) → y ∈ H := by
    intro y hy
    have : y ∈ ((F ⊔ IntermediateField.adjoin k (↑s : Set S) : IntermediateField k S) : Set S) := hy
    rw [hH] at this
    exact this
  refine ⟨H, memH T ((le_sup_left : F ≤ _) (hLF T ((le_sup_right : _ ≤ L)
    (mem_adjoin_simple_self k T)))), fun x hx => memH x ((le_sup_right : _ ≤ F ⊔ _)
      (subset_adjoin k _ hx)), ?_⟩
  intro N' _ _ _
  have hT₁H : T₁ ∈ H :=
    HenselizationField.self_subset_henselization w L₁ ((le_sup_right : _ ≤ L₁) (mem_adjoin_simple_self k T₁))
  let a : H := ⟨T₁, hT₁H⟩
  have hval : ∀ P : C[X], ((aeval a P : H) : S) = aeval T₁ P := fun P =>
    (Polynomial.aeval_algHom_apply H.val a P).symm
  refine isConnected_tensorSpectrum_of_dense_adjoin hAm a ?_ ?_
  · intro halg
    have h1 : IsAlgebraic C T₁ := by
      obtain ⟨P, hP, e⟩ := halg
      exact ⟨P, hP, by rw [← hval, e]; rfl⟩
    haveI : Algebra.IsAlgebraic C (IntermediateField.adjoin C {T₁}) :=
      isAlgebraic_adjoin_simple h1.isIntegral
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin C {T₁})
    have hmem : T₁ ∈ (⊥ : IntermediateField C S) := hbot ▸ mem_adjoin_simple_self C T₁
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hle : LocalMonomialization.valDist w T₁ (rangeIntermediateField p C S) ≤ w (T₁ - T₁) :=
      ciInf_le (OrderBot.bddBelow _) (⟨T₁, c, hc⟩ : rangeIntermediateField p C S)
    rw [sub_self, map_zero] at hle
    exact absurd h41.1 (not_lt.mpr hle)
  · intro n ε hε
    obtain ⟨G, hGc, hG⟩ := (HenselizationAndApproximation.typeFourPointProperties hw (rangeIntermediateField p C S) T₁ hC' h41).2.2.1 (n : S) n.2
      ⟨ε, hε.le⟩ hε
    obtain ⟨P, hP'⟩ : G ∈ Polynomial.lifts (algebraMap C S) :=
      (lifts_iff_coeff_lifts G).mpr fun i => hGc i
    have hP : P.map (algebraMap C S) = G := hP'
    refine ⟨aeval a P, IntermediateField.algebra_adjoin_le_adjoin C {a}
      (Polynomial.aeval_mem_adjoin_singleton C a), ?_⟩
    have : ‖(n : S) - aeval T₁ P‖ < ε := by
      have e : aeval T₁ P = G.eval T₁ := by rw [aeval_def, ← eval_map, hP]
      rw [e]; exact hG
    rw [← hval] at this
    exact this

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end TypeFourConnectedness
