module

public import Desingularization.HenselianFunctions.DualNumberEvaluation
public import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing

@[expose] public section

section EvalAdjoinGaussTuple

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} {N : ℕ}

theorem nnnorm_coeff_mul_prod_le_nnnorm_eval₂ {x : Fin N → Ω} {r : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val x r) (p : MvPolynomial (Fin N) F)
    (d : Fin N →₀ ℕ) : ‖((p.coeff d : F) : Ω)‖₊ * ∏ i, ‖x i‖₊ ^ d i ≤ ‖eval₂ (algebraMap F Ω) x p‖₊ := by
  have hbound := hG.2 p d
  have hnorm : ∀ i, ‖x i‖₊ = r i := fun i => hG.1 i
  simp only [hnorm]
  exact hbound

theorem eq_zero_of_eval₂_eq_zero_of_isGaussTuple {x : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) F.val x r)
    (p : MvPolynomial (Fin N) F) (hp : eval₂ (algebraMap F Ω) x p = 0) : p = 0 := by
  ext d
  have hbound := nnnorm_coeff_mul_prod_le_nnnorm_eval₂ hG p d
  rw [hp, nnnorm_zero] at hbound
  have hnorm : ∀ i, ‖x i‖₊ = r i := fun i => hG.1 i
  simp only [hnorm] at hbound
  have hprod : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have hzero : ‖((p.coeff d : F) : Ω)‖₊ = 0 := by
    by_contra hne
    exact absurd hbound (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hprod))
  simpa using nnnorm_eq_zero.1 hzero

noncomputable def evalAdjoin (x : Fin N → Ω) : MvPolynomial (Fin N) F →+* adjoinTuple F x :=
  eval₂Hom (inclusion (le_sup_left : F ≤ adjoinTuple F x)).toRingHom fun i =>
    ⟨x i, (le_sup_right : adjoin k _ ≤ adjoinTuple F x) (subset_adjoin k _ ⟨i, rfl⟩)⟩

theorem coe_evalAdjoin (x : Fin N → Ω) (p : MvPolynomial (Fin N) F) :
    ((evalAdjoin x p : adjoinTuple F x) : Ω) = eval₂ (algebraMap F Ω) x p := by
  have hcomp := comp_eval₂Hom (inclusion (le_sup_left : F ≤ adjoinTuple F x)).toRingHom
    (fun i => (⟨x i, (le_sup_right : adjoin k _ ≤ adjoinTuple F x) (subset_adjoin k _ ⟨i, rfl⟩)⟩ : adjoinTuple F x))
    ((adjoinTuple F x).val : adjoinTuple F x →+* Ω)
  exact congrArg (fun φ : MvPolynomial (Fin N) F →+* Ω => φ p) hcomp

end Desingularization.LogResolution.PushedBall.DerivationExtension

end EvalAdjoinGaussTuple

section DerivationExtensionAdjoin

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} {N : ℕ}

theorem exists_derivation_adjoinTuple_extend_of_isGaussTuple {x : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) F.val x r)
    (D : Derivation k F Ω) (M : ℝ≥0) (hD : ∀ f : F, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) (l : Fin N → Ω)
    (hl : ∀ i, ‖l i‖₊ ≤ M) :
    ∃ D' : Derivation k (adjoinTuple F x) Ω, (∀ (f : F) (g : adjoinTuple F x), (g : Ω) = f → D' g = D f) ∧
      (∀ i (g : adjoinTuple F x), (g : Ω) = x i → D' g = l i * x i) ∧
      ∀ g : adjoinTuple F x, ‖D' g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  classical
  letI : Algebra (MvPolynomial (Fin N) F) (adjoinTuple F x) := (evalAdjoin x).toAlgebra
  have halg : ∀ p : MvPolynomial (Fin N) F, algebraMap (MvPolynomial (Fin N) F) (adjoinTuple F x) p = evalAdjoin x p :=
    fun _ => rfl
  have hev0 : ∀ p : MvPolynomial (Fin N) F, eval₂ (algebraMap F Ω) x p = 0 → p = 0 :=
    fun p hp => eq_zero_of_eval₂_eq_zero_of_isGaussTuple hr hG p hp
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin N) F) (adjoinTuple F x)) := by
    intro p q hpq
    have h1 : ((evalAdjoin x (p - q) : adjoinTuple F x) : Ω) = 0 := by
      rw [map_sub, ← halg, ← halg, hpq, sub_self]; rfl
    rw [coe_evalAdjoin] at h1
    exact sub_eq_zero.1 (hev0 _ h1)
  haveI : FaithfulSMul (MvPolynomial (Fin N) F) (adjoinTuple F x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (MvPolynomial (Fin N) F) (adjoinTuple F x) := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, h⟩ := LogNormalizer.exists_eq_aeval_div_aeval_of_mem_adjoinTuple x z.2
    refine ⟨p, q, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, halg, halg, coe_evalAdjoin, coe_evalAdjoin]
    simpa [aeval_def] using h
  set ψ := Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l with hψ
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin N) F), IsUnit (ψ y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst, isUnit_iff_ne_zero]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y (hev0 _ h0)
  let L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin N) F)) (S := adjoinTuple F x) hunit
  have hLp : ∀ p, L (evalAdjoin x p) = ψ p := fun p => IsLocalization.lift_eq hunit p
  have hfst : ∀ z : adjoinTuple F x, (L z).fst = z := by
    have h : (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp L = ((adjoinTuple F x).val : adjoinTuple F x →+* Ω) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin N) F))
      ext p
      · simp [halg, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst, coe_evalAdjoin]
      · simp [halg, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst, coe_evalAdjoin]
    intro z
    exact RingHom.congr_fun h z
  have hsndmul : ∀ a b : adjoinTuple F x, (L (a * b)).snd = (a : Ω) * (L b).snd + (L a).snd * (b : Ω) := by
    intro a b
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hkC : ∀ c : k, algebraMap k (adjoinTuple F x) c = evalAdjoin x (C (algebraMap k F c)) := by
    intro c
    apply Subtype.ext
    rw [coe_evalAdjoin, eval₂_C]
    rfl
  have hk0 : ∀ c : k, (L (algebraMap k (adjoinTuple F x) c)).snd = 0 := by
    intro c
    rw [hkC, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval, coe_eval₂Hom, eval₂_C]
    simp [Desingularization.HenselianFunctions.DualNumberJacobian.toDualNumber]
  let lin : adjoinTuple F x →ₗ[k] Ω :=
    { toFun := fun z => (L z).snd
      map_add' := fun a b => by simp only [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c z => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hsndmul, hk0, zero_mul, add_zero, Algebra.smul_def]
        rfl }
  let D' : Derivation k (adjoinTuple F x) Ω := Derivation.mk' lin fun a b => by
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [hsndmul, Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply]
    ring
  have hD'v : ∀ z, D' z = (L z).snd := fun _ => rfl
  refine ⟨D', fun f g hg => ?_, fun i g hg => ?_, fun g => ?_⟩
  · have : g = evalAdjoin x (C f) := Subtype.ext (by rw [coe_evalAdjoin, eval₂_C]; exact hg)
    rw [hD'v, this, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval, coe_eval₂Hom, eval₂_C]
    rfl
  · have : g = evalAdjoin x (X i) := Subtype.ext (by rw [coe_evalAdjoin, eval₂_X]; exact hg)
    rw [hD'v, this, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval, coe_eval₂Hom, eval₂_X]
    rfl
  · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin N) F)) g
    replace hpq : IsLocalization.mk' (adjoinTuple F x) p q = g := hpq
    have hspec := IsLocalization.mk'_spec (adjoinTuple F x) p q
    rw [hpq, halg, halg] at hspec
    have hL := congrArg L hspec
    rw [hLp] at hL
    have hsnd := congrArg TrivSqZeroExt.snd hL
    have hfs := congrArg TrivSqZeroExt.fst hL
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hLp] at hsnd
    rw [map_mul, TrivSqZeroExt.fst_mul, hfst, hLp] at hfs
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hsnd
    simp only [hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst] at hfs hsnd
    set qx := eval₂ (algebraMap F Ω) x (q : MvPolynomial (Fin N) F)
    set px := eval₂ (algebraMap F Ω) x p
    have hq0 : qx ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero q (hev0 _ h0)
    have hbp := Desingularization.HenselianFunctions.DualNumberJacobian.nnnorm_dualNumberEval_snd_le D x l M ‖px‖₊ hD hl p (nnnorm_coeff_mul_prod_le_nnnorm_eval₂ hG p)
    have hbq := Desingularization.HenselianFunctions.DualNumberJacobian.nnnorm_dualNumberEval_snd_le D x l M ‖qx‖₊ hD hl (q : MvPolynomial (Fin N) F) (nnnorm_coeff_mul_prod_le_nnnorm_eval₂ hG _)
    have key : D' g * qx = (Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l p).snd - (g : Ω) * (Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l q).snd := by
      rw [hD'v]; linear_combination hsnd
    have hqpos : 0 < ‖qx‖₊ := nnnorm_pos.2 hq0
    have hpx : ‖px‖₊ = ‖(g : Ω)‖₊ * ‖qx‖₊ := by rw [← hfs, nnnorm_mul]
    have h1 : ‖D' g‖₊ * ‖qx‖₊ ≤ M * ‖(g : Ω)‖₊ * ‖qx‖₊ := by
      rw [← nnnorm_mul, key]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [hpx, ← mul_assoc] at hbp; exact hbp
      · rw [nnnorm_neg, nnnorm_mul]
        calc ‖(g : Ω)‖₊ * ‖(Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l q).snd‖₊ ≤ ‖(g : Ω)‖₊ * (M * ‖qx‖₊) :=
              mul_le_mul_of_nonneg_left hbq bot_le
          _ = M * ‖(g : Ω)‖₊ * ‖qx‖₊ := by ring
    exact le_of_mul_le_mul_right h1 hqpos

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationExtensionAdjoin

section DerivationExtensionClosure

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  { carrier := closure (L : Set Ω)
    mul_mem' := fun ha hb => L.toSubfield.topologicalClosure.mul_mem ha hb
    one_mem' := L.toSubfield.topologicalClosure.one_mem
    add_mem' := fun ha hb => L.toSubfield.topologicalClosure.add_mem ha hb
    zero_mem' := L.toSubfield.topologicalClosure.zero_mem
    algebraMap_mem' := fun c => subset_closure (L.algebraMap_mem c)
    inv_mem' := fun _ hx => L.toSubfield.topologicalClosure.inv_mem hx }

theorem le_topologicalClosure (L : IntermediateField k Ω) : L ≤ topologicalClosure L := fun _ hx => subset_closure hx

theorem isClosed_topologicalClosure (L : IntermediateField k Ω) : IsClosed ((topologicalClosure L : IntermediateField k Ω) : Set Ω) :=
  isClosed_closure

theorem exists_derivation_topologicalClosure_extend [CompleteSpace Ω] (L : IntermediateField k Ω) (D : Derivation k L Ω) (M : ℝ≥0)
    (hD : ∀ f : L, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) :
    ∃ D' : Derivation k (topologicalClosure L) Ω, (∀ (f : L) (g : topologicalClosure L), (g : Ω) = f → D' g = D f) ∧
      ∀ g : topologicalClosure L, ‖D' g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  set ι : L → topologicalClosure L := fun f => ⟨f, le_topologicalClosure L f.2⟩ with hι
  have hui : IsUniformInducing ι := by
    refine IsUniformInducing.of_comp (g := ((↑) : topologicalClosure L → Ω)) ?_ uniformContinuous_subtype_val ?_
    · exact uniformContinuous_subtype_val.subtype_mk _
    · exact isUniformInducing_val (L : Set Ω)
  have hdr : DenseRange ι := by
    intro g
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : ((↑) : topologicalClosure L → Ω) '' Set.range ι = (L : Set Ω) := by
      ext z; constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact f.2
      · intro hz; exact ⟨ι ⟨z, hz⟩, ⟨_, rfl⟩, rfl⟩
    show (g : Ω) ∈ closure _
    have hg := g.2
    change (g : Ω) ∈ closure (L : Set Ω) at hg
    convert hg using 2
    exact h1
  have hlip : ∀ a b : L, ‖D a - D b‖₊ ≤ M * ‖(a : Ω) - b‖₊ := by
    intro a b; rw [← map_sub]; exact hD (a - b)
  have huc : UniformContinuous fun f : L => D f := by
    refine (LipschitzWith.of_dist_le_mul (K := M) fun a b => ?_).uniformContinuous
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have := hlip a b
    exact_mod_cast this
  set E := (hui.isDenseInducing hdr).extend (fun f : L => D f) with hEdef
  have hEι : ∀ f, E (ι f) = D f := uniformly_extend_of_ind hui hdr huc
  have hEc : Continuous E := (uniformContinuous_uniformly_extend hui hdr huc).continuous
  have hcv : Continuous ((↑) : topologicalClosure L → Ω) := continuous_subtype_val
  have hadd : ∀ a b, E (a + b) = E a + E b := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b => E (a + b) = E a + E b)
      (isClosed_eq (hEc.comp continuous_add) ((hEc.comp continuous_fst).add (hEc.comp continuous_snd)))
      (fun f g => ?_) a b
    rw [show ι f + ι g = ι (f + g) from Subtype.ext rfl, hEι, hEι, hEι, map_add]
  have hmul : ∀ a b : topologicalClosure L, E (a * b) = (a : Ω) * E b + (b : Ω) * E a := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b : topologicalClosure L => E (a * b) = (a : Ω) * E b + (b : Ω) * E a)
      (isClosed_eq (hEc.comp continuous_mul) (((hcv.comp continuous_fst).mul (hEc.comp continuous_snd)).add
        ((hcv.comp continuous_snd).mul (hEc.comp continuous_fst)))) (fun f g => ?_) a b
    rw [show ι f * ι g = ι (f * g) from Subtype.ext rfl, hEι, hEι, hEι, D.leibniz, Algebra.smul_def,
      Algebra.smul_def]
    rfl
  have hk : ∀ c : k, E (algebraMap k (topologicalClosure L) c) = 0 := by
    intro c
    rw [show algebraMap k (topologicalClosure L) c = ι (algebraMap k L c) from Subtype.ext rfl, hEι, D.map_algebraMap]
  let lin : topologicalClosure L →ₗ[k] Ω :=
    { toFun := E
      map_add' := hadd
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero, Algebra.smul_def]
        rfl }
  let D' : Derivation k (topologicalClosure L) Ω := Derivation.mk' lin fun a b => by
    show E (a * b) = a • E b + b • E a
    rw [hmul, Algebra.smul_def, Algebra.smul_def]
    rfl
  refine ⟨D', fun f g hg => ?_, fun g => ?_⟩
  · have : g = ι f := Subtype.ext hg
    rw [this]; exact hEι f
  · show ‖E g‖₊ ≤ M * ‖(g : Ω)‖₊
    refine DenseRange.induction_on hdr (p := fun a : topologicalClosure L => ‖E a‖₊ ≤ M * ‖(a : Ω)‖₊) g
      (isClosed_le (continuous_nnnorm.comp hEc) (continuous_const.mul (continuous_nnnorm.comp hcv))) ?_
    intro f
    rw [hEι]; exact hD f

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationExtensionClosure
