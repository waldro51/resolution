module

public import Desingularization.LogResolution.StableChartRefinement.PointCompAutomorphismExtension
public import Desingularization.LogResolution.StableChartRefinement.PushedEmbedding
public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
public import Desingularization.LogResolution.StableChartRefinement.MovedGround.SharpClosure
public import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesExtendToSubrings
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver

@[expose] public section

section CenteredPointBounds

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}

omit [CompleteSpace Ω] in
theorem isAdmissible_span_norm_lt_one {B : Subalgebra k Ω} (π₀ : B →+* Ω) (h : ∀ f : B, ‖π₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π₀ f‖ < 1)) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : B | ‖(f : Ω)‖ < 1}) π₀ := by
  refine ⟨fun f => (h f).1, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact (h x).2 hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖π₀ x‖ * ‖π₀ y‖ ≤ 1 * ‖π₀ y‖ := mul_le_mul_of_nonneg_right (h x).1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

theorem mem_of_isClosed_of_isCentredPoint (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg)
    (hF : IsFull (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π)
    (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (hChartImageMem : ∀ f : C.R, π (Subalgebra.inclusion h f) ∈ E) :
    ∀ z, π z ∈ E := by
  obtain ⟨-, -, h3⟩ := hLH κg K C hG hF S h hS
  intro z
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  rw [← hFz π hπ]
  exact apply_mem_of_isClosed_subfield hF E hE _ (isAdmissible_span_norm_lt_one _ fun f => hπ.1 (Subalgebra.inclusion h f)) hChartImageMem

theorem mem_henselizationOver_of_isCentredPoint [Desingularization.LogResolution.IsPerfectPrimeField k] (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg)
    (hF : IsFull (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π)
    (κ₁ : Subfield Ω) (M : IntermediateField k Ω) (hChartImageMem : ∀ f : C.R, π (Subalgebra.inclusion h f) ∈ M)
    (hκ : ∀ f : C.R, (f : Ω) ∈ κg → π (Subalgebra.inclusion h f) ∈ κ₁) :
    ∀ z, π z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ₁ (normValuation Ω) M := by
  obtain ⟨-, -, h3⟩ := hLH κg K C hG hF S h hS
  intro z
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  rw [← hFz π hπ]
  have hg : IsGround (groundSubalgebra κg C.R) := (IsPresentedFunction.isGround_groundSubalgebra_iff (mem_centerRing_of_isCenterOfFiniteType hG)).2 (isFFiniteSubfield_of_isCenterOfFiniteType hG)
  letI : Field (groundSubalgebra κg C.R) := hg.1.toField
  exact PushedHenselization.SharpClosure.apply_mem_sharpClosure ((IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hF) _ (isAdmissible_span_norm_lt_one _ fun f => hπ.1 (Subalgebra.inclusion h f))
    (κ₁ ⊓ M.toSubfield) M.toSubfield (fun c => Subfield.mem_inf.2 ⟨hκ c c.2, hChartImageMem c⟩) hChartImageMem

theorem exists_lt_one_uniform_norm_bound_of_isCentredPoint [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    (hG : C.IsCenterOfFiniteType κg) (hF : IsFull (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) (hS1 : ∀ z ∈ S, ‖z‖ ≤ 1) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ z : S, ‖(z : Ω)‖ < 1 → ‖π z‖ ≤ θ := by
  classical
  obtain ⟨-, -, h3⟩ := hLH κg K C hG hF S h hS
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI := C.isNoetherianRing_centerRing hk
  let π₀ : C.R →+* Ω := ((π.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) : C.R →+* Ω)
  have h₀ : ∀ f : C.R, ‖π₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π₀ f‖ < 1) := fun f => hπ.1 (Subalgebra.inclusion h f)
  let θ : ℝ≥0 := Finset.univ.sup fun i => ‖π₀ ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩‖₊
  have hθ : θ < 1 := (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 one_ne_zero)).2 fun i _ =>
    (h₀ ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩).2 (C.params_mem_and_valuation_lt_one i).2
  have hm : ∀ f : C.R, ‖(f : Ω)‖ < 1 → ‖π₀ f‖ ≤ θ := by
    intro f hf
    obtain ⟨c, hc, e⟩ := C.memIdealSpan_params f.2 hf
    have e' : f = ∑ i, (⟨c i, hc i⟩ : C.R) * ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩ := Subtype.ext (by rw [e]; push_cast; rfl)
    rw [e', map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg θ.2 fun i _ => ?_
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₀ _).1).trans
      (Finset.le_sup (f := fun i => ‖π₀ ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩‖₊) (Finset.mem_univ i))
  refine ⟨θ, hθ, fun z hz => ?_⟩
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  have hg : IsGround (groundSubalgebra κg C.R) := (IsPresentedFunction.isGround_groundSubalgebra_iff (mem_centerRing_of_isCenterOfFiniteType hG)).2 (isFFiniteSubfield_of_isCenterOfFiniteType hG)
  letI : Field (groundSubalgebra κg C.R) := hg.1.toField
  obtain ⟨s, hs⟩ := Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization.exists_seq_tendsto_of_isHenselFunction (F := Ω) ⟨z₀, (IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hF⟩
  have hid : IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f f.2, id⟩, fun i => Fin.elim0 i⟩
  have t1 := hs _ (isAdmissible_span_norm_lt_one ((S.val.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) : C.R →+* Ω)
    fun f => hid.1 (Subalgebra.inclusion h f))
  have t2 := hs π₀ (isAdmissible_span_norm_lt_one π₀ h₀)
  rw [hFz S.val hid] at t1
  rw [show F π₀ = π z from hFz π hπ] at t2
  refine le_of_tendsto t2.norm ?_
  filter_upwards [t1.norm.eventually (gt_mem_nhds (show ‖S.val z‖ < 1 from hz))] with n hn
  exact hm _ hn

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end CenteredPointBounds

section MapOfSupAdjoin

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem forall_map_mem_of_mem_sup_adjoin {L₀ : IntermediateField k Ω} {s : Set Ω} (φ : (L₀ ⊔ adjoin k s : IntermediateField k Ω) →ₐ[k] Ω)
    (T : IntermediateField k Ω) (h1 : ∀ x (hx : x ∈ L₀), φ ⟨x, (le_sup_left : L₀ ≤ L₀ ⊔ adjoin k s) hx⟩ ∈ T)
    (h2 : ∀ x (hx : x ∈ s), φ ⟨x, (le_sup_right : adjoin k s ≤ L₀ ⊔ adjoin k s) (subset_adjoin k s hx)⟩ ∈ T) :
    ∀ x, φ x ∈ T := by
  let L := L₀ ⊔ adjoin k s
  let S' : Subfield L := T.toSubfield.comap (φ : L →+* Ω)
  let T0 : Subfield Ω := S'.map (L.val : L →+* Ω)
  have hk : ∀ c : k, algebraMap k Ω c ∈ T0 := fun c => by
    refine ⟨algebraMap k L c, ?_, rfl⟩
    show φ (algebraMap k L c) ∈ T
    rw [AlgHom.commutes]
    exact T.algebraMap_mem c
  let T' : IntermediateField k Ω :=
    { carrier := T0, mul_mem' := fun ha hb => T0.mul_mem ha hb, one_mem' := T0.one_mem,
      add_mem' := fun ha hb => T0.add_mem ha hb, zero_mem' := T0.zero_mem,
      algebraMap_mem' := hk, inv_mem' := fun _ hx => T0.inv_mem hx }
  have hL0 : L₀ ≤ T' := fun x hx => ⟨⟨x, _⟩, h1 x hx, rfl⟩
  have hs : adjoin k s ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨⟨x, _⟩, h2 x hx, rfl⟩
  intro x
  obtain ⟨g, hg, hgx⟩ := (sup_le hL0 hs) x.2
  have : g = x := Subtype.ext hgx
  rw [← this]
  exact hg

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end MapOfSupAdjoin

section IsometricAlgEquivExtension

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_isometric_algEquiv_extending_point (hBig : IsLargeHahnField k Ω) (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (hKfin : IsSmall K) (hIso : AutomorphismPreservesGaussNorm Y) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) (hQa_a : ∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (hG2 : IsGaussTuple (normValuation Ω) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru])) :
    ∃ (σ₁ : adjoinTuple K a →ₐ[k] Ω) (g₁ : Ω ≃ₐ[k] Ω), (∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z) ∧
      (∀ z, ‖g₁ z‖ = ‖z‖) ∧ (∀ x, g₁ (Qa x) = σ₁ x) ∧ (∀ i, g₁ (Y.c i) = Y.c i) ∧ g₁ Y.u = Y.u := by
  obtain ⟨σ₁, hσR, hσn⟩ := exists_algHom_extends_pointCompAutomorphism Y hIso t S hS π hπ Qa hQa
  let g0 : adjoinTuple K a →ₐ[k] Qa.fieldRange :=
    { toFun := fun x => ⟨Qa x, x, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      commutes' := fun c => by ext; simp }
  have hg0 : Function.Bijective g0 := by
    refine ⟨fun x y h => (Qa : adjoinTuple K a →+* Ω).injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let e : adjoinTuple K a ≃ₐ[k] Qa.fieldRange := AlgEquiv.ofBijective g0 hg0
  have he : ∀ x, ((e x : Qa.fieldRange) : Ω) = Qa x := fun _ => rfl
  let φ₁ : Qa.fieldRange →ₐ[k] Ω := σ₁.comp e.symm.toAlgHom
  have hφv : ∀ x, φ₁ (e x) = σ₁ x := fun x => by
    show σ₁ (e.symm (e x)) = σ₁ x; rw [e.symm_apply_apply]
  have hφ : ∀ y, ‖φ₁ y‖ = ‖(y : Ω)‖ := fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hφv, hσn, he]
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K X.C₂ N a hga
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨Qa', hQK', hQa_a', hQa'⟩ := exists_algHom_adjoinTuple_extending_imageOnBase Y hg1 hga
  let E := Qa.fieldRange.toSubfield.topologicalClosure
  have hEc : IsClosed (E : Set Ω) := Subfield.isClosed_topologicalClosure _
  have hπE : ∀ z, π z ∈ E := by
    refine mem_of_isClosed_of_isCentredPoint hLH C' (hG' _ X.secondChart_isCenterOfFiniteType) (X.isFull_adjoinTuple (fun _ => zero_lt_one) hga) S hle hS' π ⟨hπ.1.1, fun i => Fin.elim0 i⟩ E hEc fun f => ?_
    have hf : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by rw [← hC'R]; exact f.2
    have h1 := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f hf
    have e1 : Subalgebra.inclusion hle f = ⟨f, hRS f hf⟩ := rfl
    rw [e1, h1]
    exact Subfield.le_topologicalClosure _ ⟨_, rfl⟩
  have hσE : ∀ x, σ₁ x ∈ E := by
    intro x
    obtain ⟨y, hy, z, hz, -, hx⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X x x.2
    have ex : x = (⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ : adjoinTuple K a) / ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hz⟩ := Subtype.ext (by rw [hx]; rfl)
    rw [ex, map_div₀, hσR ⟨y, hy⟩, hσR ⟨z, hz⟩, pointCompAutomorphism_apply, pointCompAutomorphism_apply]
    exact E.div_mem (hπE _) (hπE _)
  have hG2' : IsGaussTuple (normValuation Ω) φ₁ (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    have hd := isGaussTuple_of_dense (E := φ₁.fieldRange) hG2 fun z hz ε hε => by
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hφv]
      obtain ⟨c, hc, hdc⟩ := Metric.mem_closure_iff.1 (hσE x) ε hε
      exact ⟨c, hc, by rwa [dist_eq_norm] at hdc⟩
    exact isGaussTuple_of_forall_mem (fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩) hd
  let b₂ : Fin (X.e + 1) → Ω := Fin.append Y.c ![Y.u]
  have hb₂ : ∀ i, b₂ i ∈ Qa.fieldRange ⊔ adjoin k (range b₂) := fun i =>
    (le_sup_right : adjoin k (range b₂) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hr : ∀ i, (0 : ℝ≥0) < Fin.append (1 : Fin X.e → ℝ≥0) ![Y.ru] i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp [Y.ru_pos]
  obtain ⟨ψ, hψL, hψb, hψn⟩ := exists_isometric_extension_of_isGaussTuple le_sup_left hb₂ le_rfl hr hG2 hφ hG2'
  have hfin : IsSmall (Qa.fieldRange ⊔ adjoin k (range b₂) : IntermediateField k Ω) :=
    ((hKfin.adjoinTuple a).fieldRange Qa).adjoinTuple b₂
  obtain ⟨g₁, hg₁n, hg₁ψ⟩ := hBig.ext _ hfin ψ hψn
  refine ⟨σ₁, g₁, hσR, hg₁n, fun x => ?_, fun i => ?_, ?_⟩
  · have := hg₁ψ (IntermediateField.inclusion le_sup_left (e x))
    rw [hψL, hφv] at this
    exact this
  · have := hg₁ψ ⟨b₂ (Fin.castAdd 1 i), hb₂ _⟩
    rw [hψb] at this
    simpa [b₂] using this
  · have := hg₁ψ ⟨b₂ (Fin.natAdd X.e 0), hb₂ _⟩
    rw [hψb] at this
    simpa [b₂] using this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end IsometricAlgEquivExtension

section CenterLocalizationAlgHom

open Set Polynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem centerLocalization_centerSubalgebra_subset (B : Subalgebra k Ω) : centerLocalization (normValuation Ω) (centerSubalgebra (normValuation Ω) B) ⊆ centerSubalgebra (normValuation Ω) B := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hg
  obtain ⟨h1', hh1, h2, hh2, hh21, rfl⟩ := hh
  have h20 : h2 ≠ 0 := by rintro rfl; simp at hh21
  have g20 : g2 ≠ 0 := by rintro rfl; simp at hg21
  have hw : normValuation Ω h1' = 1 := by
    have := h1; rw [map_div₀, hh21, div_one] at this; exact this
  have h10 : h1' ≠ 0 := by rintro rfl; simp at hw
  refine ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1', mul_mem hg2 hh1, by rw [map_mul, hg21, hw, one_mul], ?_⟩
  field_simp

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end CenterLocalizationAlgHom
