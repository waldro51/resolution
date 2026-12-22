module

public import Desingularization.LogResolution.StableChartRefinement.TorusActionStability
public import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependentAppend

@[expose] public section

section AdjoinTupleAppend

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem range_vec_single (u₀ : Ω) : Set.range ![u₀] = {u₀} := by ext; simp [eq_comm]

theorem isGaussTuple_append_of_isGaussTuple {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    {M : IntermediateField k Ω} (hMa : adjoinTuple (adjoinTuple K₀ T) a ≤ M) {u₀ : Ω} {r₀ : ℝ≥0}
    (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀]) {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) ((M ⊔ k⟮u₀⟯) ⊔ adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) a).val u c) :
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
  rw [sup_eq_left.2 hMa]
  refine PushedFamilies.isGaussTuple_append hGu (isGaussTuple_of_le ?_ hG)
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  rw [range_vec_single]
  exact le_sup_right.trans le_sup_left

theorem sup_adjoin_sup_adjoin_eq_append (A : Subalgebra k Ω) (u₀ : Ω) {s : ℕ} (u : Fin s → Ω) :
    (A ⊔ Algebra.adjoin k {u₀}) ⊔ Algebra.adjoin k (Set.range u) =
      A ⊔ Algebra.adjoin k (Set.range (Fin.append ![u₀] u)) := by
  rw [range_fin_append, range_vec_single, Algebra.adjoin_union, sup_assoc]

theorem adjoinTuple_sup_adjoin_eq_append (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    adjoinTuple K₀ T ⊔ IntermediateField.adjoin k ((({u₀} : Finset Ω)) : Set Ω) = adjoinTuple K₀ (Fin.append T ![u₀]) := by
  rw [← adjoinTuple_adjoinTuple_eq_append, adjoinTuple_singleton]
  simp

theorem hasMonomialDenominators_append_of_localSubalgebra_eq (hCtr : CenterSupAdjoinEqCenter (k := k) (Ω := Ω)) (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ}
    {T : Fin j → Ω} {u₀ : Ω} {r₀ : ℝ≥0} (hr1 : r₀ < 1) (hu : ‖u₀‖₊ = r₀)
    {F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) F) {s : ℕ} (u : Fin s → Ω)
    (Ax : FormalFlow (adjoinTuple K₀ T)) (Ax' : FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (hSg : (Ax'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Ax.Sg ⊔ Algebra.adjoin k (Set.range ![u₀])))
    (hD : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])) B → (Ax'.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u))) :
    ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → (Ax.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![u₀] u))) := by
  intro B hBa hBs
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := AdjoinedVariable.normValuation_algebraMap_eq_one_of_isLargeHahnField hB
  have hA := Desingularization.LogResolution.LocalMonomialization.IsAffineModel.sup_adjoin hw hBa {u₀} (by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    have : ‖z‖₊ ≤ 1 := hu ▸ hr1.le
    simpa [normValuation] using this)
  rw [adjoinTuple_sup_adjoin_eq_append] at hA
  rw [← sup_adjoin_sup_adjoin_eq_append]
  refine hD _ (by simpa using hA) ?_
  rw [hSg, hCtr _ _ hBs, range_vec_single]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall

end AdjoinTupleAppend

section StabilityOfTransportedChart

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_adjoinTuple_append_single (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    u₀ ∈ adjoinTuple K₀ (Fin.append T ![u₀]) := by
  have e : Fin.append T ![u₀] (Fin.natAdd j 0) = u₀ := by simp
  exact (le_sup_right : adjoin k (Set.range (Fin.append T ![u₀])) ≤ adjoinTuple K₀ (Fin.append T ![u₀]))
    (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd j 0, e⟩)

theorem isStableAt_familyOfEq_chartOfEq_of_append {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) {u₀ : Ω} (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hFF : ∀ t, (∀ f ∈ adjoinTuple K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    {s : ℕ} {u : Fin s → Ω} (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u))
    (FF' : Fin (n + 2) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      IsStableAt κg C a (FF' t).g) (t : Fin n) :
    (∀ f ∈ adjoinTuple K₀ T, (familyOfEq hF (FF' (Fin.castAdd 2 t))).g f = (St.family t).g f) ∧
      (∀ i, (familyOfEq hF (FF' (Fin.castAdd 2 t))).g (Fin.append ![u₀] u i) = Fin.append ![u₀] u i) ∧
      IsStableAt κg (chartOfEq hF C) a (familyOfEq hF (FF' (Fin.castAdd 2 t))).g := by
  obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd 2 t)
  refine ⟨fun f hf => ?_, fun i => ?_, by rw [familyOfEq_toAlgEquiv]; exact (isStableAt_chartOfEq_iff hF C a _).2 h3⟩
  · rw [familyOfEq_toAlgEquiv, h1 f (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀] hf)]; exact (hFF t).1 f hf
  · rw [familyOfEq_toAlgEquiv]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Matrix.cons_val_fin_one, h1 u₀ (mem_adjoinTuple_append_single K₀ T u₀)]; exact (hFF t).2
    · rw [Fin.append_right]; exact h2 i

theorem isStableAt_chartOfEq_of_isTorusAction (hTorStab : TorusStability k Ω) (hFamExt : FamiliesExtend k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (hN : 0 < N) {u₀ : Ω} (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hE' : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ (Fin.append T ![u₀]))) (hE : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T))
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1)
    {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hGu : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) a).val u c)
    (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u)) (hCG : C.IsCenterOfFiniteType κg)
    (FF' : Fin (n + 2) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      IsStableAt κg C a (FF' t).g)
    (hTor : ∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a) i, Φ.IsTorusAction (adjoinTuple K₀ (Fin.append T ![u₀])) u i →
      IsStableAt κg C a Φ.g) :
    ∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)) a) i, Φ.IsTorusAction (adjoinTuple K₀ T) (Fin.append ![u₀] u) i →
      IsStableAt κg (chartOfEq hF C) a Φ.g := by
  obtain ⟨hext, -⟩ := hFamExt κg hB (adjoinTuple K₀ (Fin.append T ![u₀])) N a hE' ha'
  obtain ⟨haU, -, htori⟩ := hext s u c hc hGu
  have hle := adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]
  have hcG : ∀ {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) (C₀ : ValuationChart (normValuation Ω) F₁), (chartOfEq h C₀).IsCenterOfFiniteType κg ↔ C₀.IsCenterOfFiniteType κg := by
    intro F₁ F₂ h C₀; rw [chartOfEq_def]; subst h; rfl
  refine isStableAt_of_isTorusAction_of_exists hTorStab hB (chartOfEq hF C) ((hcG hF C).2 hCG) hE hN (by rw [← hF]; exact haU) fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨t, l, hK₀, hT'⟩ := St'.tori (Fin.natAdd j 0)
    obtain ⟨h1, h2, h3⟩ := hFam t
    refine ⟨familyOfEq hF (FF' t), ⟨l, ?_, fun i' => ?_⟩,
      by rw [familyOfEq_toAlgEquiv]; exact (isStableAt_chartOfEq_iff hF C a _).2 h3⟩
    · rw [familyOfEq_toAlgEquiv]
      refine apply_eq_self_of_mem_adjoinTuple _ (fun f hf => ?_) (fun i => ?_)
      · rw [h1 f (hle ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) hf))]; exact hK₀ f hf
      · rw [h1 _ (hle (apply_mem_adjoinTuple K₀ T i))]
        have := hT' (Fin.castAdd 1 i)
        rw [Fin.append_left] at this
        rw [this, if_neg]
        intro h; have := congrArg Fin.val h; simp at this; try omega
    · rw [familyOfEq_toAlgEquiv]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one, if_true]
        rw [h1 u₀ (mem_adjoinTuple_append_single K₀ T u₀)]
        have := hT' (Fin.natAdd j 0)
        simpa using this
      · simp only [Fin.append_right]
        rw [if_neg, h2 i']
        intro h; have := congrArg Fin.val h; simp at this; try omega
  · obtain ⟨τ, ⟨l, hfix, hscale⟩, -⟩ := htori i hN
    refine ⟨familyOfEq hF τ, ⟨l, fun f hf => ?_, fun i' => ?_⟩,
      by rw [familyOfEq_toAlgEquiv]; exact (isStableAt_chartOfEq_iff hF C a _).2 (hTor τ i ⟨l, hfix, hscale⟩)⟩
    · rw [familyOfEq_toAlgEquiv]; exact hfix f (hle hf)
    · rw [familyOfEq_toAlgEquiv]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one]
        rw [if_neg, hfix u₀ (mem_adjoinTuple_append_single K₀ T u₀)]
        intro h; have := congrArg Fin.val h; simp at this; try omega
      · simp only [Fin.append_right]
        rw [hscale i']
        simp only [Fin.natAdd_inj]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall

end StabilityOfTransportedChart

section FlowExtensionTransport

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem append_append_single_cast {j s : ℕ} (T : Fin j → Ω) (u₀ : Ω) (u : Fin s → Ω) (x : Fin (j + 1 + s)) :
    Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x) = Fin.append (Fin.append T ![u₀]) u x :=
  (congrFun (Fin.append_assoc T ![u₀] u) x).symm

theorem isExtensionTo_axisOfEq_of_isExtensionTo (hCo : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {u₀ : Ω} {s : ℕ} {u : Fin s → Ω}
    (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (A : FormalFlow (adjoinTuple K₀ T)) (A₁ : FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (hA₁ : A.IsExtensionTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) A₁)
    (A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)))
    (hA' : A.IsExtensionTo le_sup_left (Set.range (Fin.append ![u₀] u)) A') :
    A₁.IsExtensionTo le_sup_left (Set.range u) (axisOfEq hF.symm A') := by
  have hG : adjoinTuple K₀ (Fin.append T ![u₀]) = adjoinTuple (adjoinTuple K₀ T) ![u₀] := (adjoinTuple_adjoinTuple_eq_append K₀ T ![u₀]).symm
  have hmemF : ∀ x : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u, (x : Ω) ∈ adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u) :=
    fun x => by rw [← hF]; exact x.2
  have hmemG : ∀ x : adjoinTuple K₀ (Fin.append T ![u₀]), (x : Ω) ∈ adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u) :=
    fun x => by rw [← hF]; exact (le_sup_left : _ ≤ adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) x.2
  refine ⟨?_, fun f e => ?_, fun f hf => ?_⟩
  · rw [axisOfEq_radiusCap, hA'.1, hA₁.1]
  · have key := hCo (adjoinTuple K₀ T) (adjoinTuple K₀ (Fin.append T ![u₀])) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u)
      (adjoinTuple K₀ (Fin.append T ![u₀])) 1 ![u₀] hG le_sup_left le_rfl (axisOfEq hF.symm A') A₁ ?_ ?_ f e
    · rw [key, show inclusion le_rfl f = f from Subtype.ext (IntermediateField.coe_inclusion _ _)]
    · intro f e hfL
      rw [axisOfEq_coeff hF.symm A' e ⟨f, hmemG f⟩ (inclusion le_sup_left f) (IntermediateField.coe_inclusion le_sup_left f).symm]
      have e1 : (⟨(f : Ω), hmemG f⟩ : adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)) =
          inclusion le_sup_left (⟨(f : Ω), hfL⟩ : adjoinTuple K₀ T) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion])
      have e2 : inclusion le_rfl f = inclusion (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (⟨(f : Ω), hfL⟩ : adjoinTuple K₀ T) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion])
      rw [e1, e2, hA'.2.1 ⟨f, hfL⟩ e, hA₁.2.1 ⟨f, hfL⟩ e]
    · intro f hf
      refine ⟨?_, ?_⟩
      · rw [expansion_axisOfEq_eq_C_iff hF.symm A' ⟨f, hmemG f⟩ (inclusion le_sup_left f) (IntermediateField.coe_inclusion le_sup_left f).symm]
        refine hA'.2.2 _ ?_
        obtain ⟨i, hi⟩ := hf
        refine ⟨Fin.castAdd s i, ?_⟩
        rw [Fin.append_left, hi]
      · refine hA₁.2.2 _ ?_
        rw [IntermediateField.coe_inclusion]; exact hf
  · rw [expansion_axisOfEq_eq_C_iff hF.symm A' ⟨f, hmemF f⟩ f rfl]
    refine hA'.2.2 _ ?_
    obtain ⟨i, hi⟩ := hf
    refine ⟨Fin.natAdd 1 i, ?_⟩
    rw [Fin.append_right]; exact hi

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall

end FlowExtensionTransport

section RadiusCapAppend

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem norm_le_radiusCap_and_coeffs_of_append (hCo : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n) {u₀ : Ω}
    (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m) (l : Fin St.m)
    (hvar : St'.var (ι l) = Fin.castAdd 1 (St.var l)) (hfr : St'.rigid (ι l) ↔ St.rigid l)
    (hext : (St.Ax l).IsExtensionTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)))
    (hth : (St'.Ax (ι l)).radius = (St.Ax l).radius)
    (hV : ∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0)
    {s : ℕ} {u : Fin s → Ω} (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u)) (g : ℝ≥0) (x : Fin (j + 1 + s))
    (hz : ‖Fin.append (Fin.append T ![u₀]) u x‖₊ ≤ (St'.Ax (ι l)).cap ∧
      ‖Fin.append (Fin.append T ![u₀]) u x‖₊ < (St'.Ax (ι l)).radius * g ∧
      (St'.rigid (ι l) → x = Fin.castAdd s (St'.var (ι l))) ∧
      ((∃ i ∈ St'.V, x = Fin.castAdd s i) ∨ ∃ i, x = Fin.natAdd (j + 1) i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u), (St'.Ax (ι l)).IsExtensionTo le_sup_left (Set.range u) A' →
        ScaledCoeffsIntegral A' C (Fin.append (Fin.append T ![u₀]) u x) ∧
        (‖Fin.append (Fin.append T ![u₀]) u x‖₊ < (St'.Ax (ι l)).cap →
          ExistsScaledCoeffUnit A' C (Fin.append (Fin.append T ![u₀]) u x))) :
    ‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ ≤ (St.Ax l).cap ∧
      ‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ < (St.Ax l).radius * g ∧
      (St.rigid l → Fin.cast (Nat.add_assoc j 1 s) x = Fin.castAdd (1 + s) (St.var l)) ∧
      ((∃ i ∈ St.V, Fin.cast (Nat.add_assoc j 1 s) x = Fin.castAdd (1 + s) i) ∨
        ∃ i, Fin.cast (Nat.add_assoc j 1 s) x = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)),
        (St.Ax l).IsExtensionTo le_sup_left (Set.range (Fin.append ![u₀] u)) A' →
        ScaledCoeffsIntegral A' (chartOfEq hF C) (Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)) ∧
        (‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ < (St.Ax l).cap →
          ExistsScaledCoeffUnit A' (chartOfEq hF C) (Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x))) := by
  obtain ⟨hcap, hlt, hfrz, hVc, hring⟩ := hz
  rw [append_append_single_cast]
  have hcapEq : (St'.Ax (ι l)).cap = (St.Ax l).cap := hext.1
  refine ⟨hcapEq ▸ hcap, hth ▸ hlt, fun hf => ?_, ?_, fun A' hA' => ?_⟩
  · have h := hfrz (hfr.2 hf)
    rw [hvar] at h
    rw [h]; ext; simp
  · rcases hVc with ⟨i, hi, hx⟩ | ⟨i, hx⟩
    · rcases hV i hi with ⟨i₀, hi₀, rfl⟩ | rfl
      · exact Or.inl ⟨i₀, hi₀, by rw [hx]; ext; simp⟩
      · exact Or.inr ⟨Fin.castAdd s 0, by rw [hx]; ext; simp⟩
    · exact Or.inr ⟨Fin.natAdd 1 i, by rw [hx]; ext; simp; omega⟩
  · obtain ⟨hα, hβ⟩ := hring _ (isExtensionTo_axisOfEq_of_isExtensionTo hCo hF (St.Ax l) (St'.Ax (ι l)) hext A' hA')
    rw [← axisOfEq_axisOfEq_symm hF A', scaledCoeffsIntegral_axisOfEq_chartOfEq_iff, existsScaledCoeffUnit_axisOfEq_chartOfEq_iff]
    exact ⟨hα, fun h => hβ (hcapEq ▸ h)⟩

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall

end RadiusCapAppend

end
