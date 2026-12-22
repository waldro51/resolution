module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SharpFamily
public import Desingularization.LogResolution.ThickLocalUniformization.BoundedSeriesSubstitution
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Basic.Finite.Sum
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.Tactic.LinearCombination
public import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasis
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section

section RepresentingFamilyDefs

open MvPowerSeries
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def ExistsIsometricAutomorphismRepresenting : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (c : Cardinal.{u}) (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
  (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N), IsometriesExtendToAutomorphisms c Ω →
  max (Cardinal.mk K) Cardinal.aleph0 < c → IsIsometricEmbedding η P → IsImageField P L → IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ →
  IsFamily η R₀ S p →
  ∃ g : Ω ≃+* Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧ IsLinkedOnGround k g ∧ ApproxRepresents η P (fun i => a (e i)) p.τ g

def SatisfiesGroupLawOfRepresents : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃+* Ω), IsIsometricEmbedding η P → IsImageField P L →
  IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → ApproxRepresents η P (fun i => a (e i)) p.τ g → SatisfiesGroupLaw g (overPrimeSubfield L) a

def PreservesSharpClosureOfRepresents : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃+* Ω), IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → (∀ z, ‖g z‖ = ‖z‖) →
  (∀ i, g (a i) = a i) → IsLinkedOnGround k g → ApproxRepresents η P (fun i => a (e i)) p.τ g →
  g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure (algebraMap k Ω).fieldRange (adjoinTuple L a).toSubfield =
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure (algebraMap k Ω).fieldRange (adjoinTuple L a).toSubfield

end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation

end RepresentingFamilyDefs

section FormalGroupLaw

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] {P : K →+* Ω} {σ σ' : Type}

theorem HasValueAt.rename [Finite σ] {b' : σ' → Ω} (hb : ∀ i, ‖b' i‖ ≤ 1) (e : σ ↪ σ') {F : MvPowerSeries σ K} {z : Ω}
    (h : HasValueAt P (fun i => b' (e i)) F z) : HasValueAt P b' (MvPowerSeries.rename e F) z := by
  rw [rename_eq_subst]
  exact HasValueAt.subst hb (fun i => by simp) (fun i => CoeffsBoundedBy.coeffsBoundedBy_one_X _) (fun i => HasValueAt.hasValueAt_X _) h

structure IsBoundedConstantCoeffSection (P : K →+* Ω) (τ : K →+* MvPowerSeries σ K) : Prop where
  id0 : ∀ f, constantCoeff (τ f) = f
  bounded_apply : ∀ f, CoeffsBoundedBy P (τ f) ‖P f‖

variable {τ : K →+* MvPowerSeries σ K} {b : σ → Ω}

theorem IsBoundedConstantCoeffSection.comp_rename [Finite σ] (h : IsBoundedConstantCoeffSection P τ) (e : σ ↪ σ') : IsBoundedConstantCoeffSection P ((rename (R := K) e).toRingHom.comp τ) :=
  ⟨fun f => by simp [h.id0], fun f => by
    show CoeffsBoundedBy P (MvPowerSeries.rename e (τ f)) _
    rw [rename_eq_subst]; exact (h.bounded_apply f).subst (fun i => by simp) fun i => CoeffsBoundedBy.coeffsBoundedBy_one_X _⟩

theorem IsBoundedConstantCoeffSection.exists_ringHom_hasValueAt [CompleteSpace Ω] (h : IsBoundedConstantCoeffSection P τ) (hg : IsGaussPoint P b)
    (hS : ∀ f : K, ∃ x y : K, y ≠ 0 ∧ f = x / y ∧ (∃ z, HasValueAt P b (τ x) z) ∧ ∃ z, HasValueAt P b (τ y) z) :
    ∃ χ : K →+* Ω, ∀ f, HasValueAt P b (τ f) (χ f) := by
  have hex : ∀ f, ∃ z, HasValueAt P b (τ f) z := fun f => by
    obtain ⟨x, y, hy, rfl, ⟨zx, hx⟩, zy, hzy⟩ := hS f
    have hPy : ‖P y‖ ≠ 0 := by simpa using hy
    refine exists_hasValueAt_of_approx_quotients hg ⟨_, h.bounded_apply _⟩ fun ε hε => ⟨C y⁻¹ * τ y, C y⁻¹ * τ x, _, _, (HasValueAt.hasValueAt_C _).mul hg.1 hzy,
      (HasValueAt.hasValueAt_C _).mul hg.1 hx, ?_, by rw [map_mul, constantCoeff_C, h.id0, inv_mul_cancel₀ hy], ?_⟩
    · have := (CoeffsBoundedBy.of_norm_C_le (σ := σ) y⁻¹ (le_refl ‖P y⁻¹‖)).mul (h.bounded_apply y)
      rwa [map_inv₀ P y, norm_inv, inv_mul_cancel₀ hPy] at this
    · rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hy, sub_self]; exact CoeffsBoundedBy.zero hε.le
  choose χ hχ using hex
  have h1 : HasValueAt P b (τ 1) 1 := by simpa using HasValueAt.hasValueAt_C (P := P) (b := b) 1
  have h0 : HasValueAt P b (τ 0) 0 := by simpa using HasValueAt.hasValueAt_C (P := P) (b := b) 0
  exact ⟨{ toFun := χ, map_one' := (hχ 1).unique hg h1, map_zero' := (hχ 0).unique hg h0
           map_mul' := fun x y => (hχ _).unique hg (by rw [map_mul]; exact (hχ x).mul hg.1 (hχ y))
           map_add' := fun x y => (hχ _).unique hg (by rw [map_add]; exact (hχ x).add hg.1 (hχ y)) }, hχ⟩

theorem coeff_eval₂_X (τ : K →+* MvPowerSeries σ K) (Q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (MvPolynomial.eval₂ τ X Q) =
      ∑ d ∈ Q.support, if d ≤ m then coeff (m - d) (τ (Q.coeff d)) else 0 := by
  classical
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : (∏ i ∈ d.support, (X i : MvPowerSeries σ K) ^ d i) = monomial d 1 := by
    rw [MvPowerSeries.monomial_one_eq]; rfl
  rw [this, coeff_mul_monomial, mul_one]

theorem IsBoundedConstantCoeffSection.coeffsBoundedBy_eval₂ (h : IsBoundedConstantCoeffSection P τ) (Q : MvPolynomial σ K) {m : ℝ} (hQ : CoeffsBoundedBy P (Q : MvPowerSeries σ K) m) :
    CoeffsBoundedBy P (MvPolynomial.eval₂ τ X Q) m := fun x => by
  rw [coeff_eval₂_X, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hQ.nonneg fun d _ => ?_
  split_ifs
  · exact (h.bounded_apply _ _).trans (by simpa [MvPolynomial.coeff_coe] using hQ d)
  · rw [map_zero, norm_zero]; exact hQ.nonneg

theorem IsBoundedConstantCoeffSection.coeffsBoundedBy_of_eval₂ (h : IsBoundedConstantCoeffSection P τ) (Q : MvPolynomial σ K) {m : ℝ} (hm : CoeffsBoundedBy P (MvPolynomial.eval₂ τ X Q) m) :
    CoeffsBoundedBy P (Q : MvPowerSeries σ K) m := fun d => by
  classical
  rw [MvPolynomial.coeff_coe]
  by_cases hne : Q.support.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hne
    simpa [hne] using hm.nonneg
  obtain ⟨d₁, hd₁, hmax⟩ := Q.support.exists_max_image (fun d => ‖P (Q.coeff d)‖) hne
  set M := ‖P (Q.coeff d₁)‖
  have hM : 0 < M := norm_pos_iff.2 ((_root_.map_ne_zero P).2 (MvPolynomial.mem_support_iff.1 hd₁))
  have hle : ∀ d, ‖P (Q.coeff d)‖ ≤ M := by
    intro d
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, norm_zero]; exact hM.le
  set S' := Q.support.filter (fun d => ‖P (Q.coeff d)‖ = M)
  obtain ⟨d₀, hmin⟩ := Finset.exists_minimal (s := S') ⟨d₁, Finset.mem_filter.2 ⟨hd₁, rfl⟩⟩
  have hd₀ := Finset.mem_filter.1 hmin.1
  refine (hle d).trans (le_trans (le_of_eq ?_) (hm d₀))
  rw [coeff_eval₂_X, ← Finset.add_sum_erase _ _ hd₀.1, if_pos le_rfl, tsub_self,
    coeff_zero_eq_constantCoeff_apply, h.id0, map_add]
  have hrest : ‖P (∑ x ∈ Q.support.erase d₀, if x ≤ d₀ then coeff (d₀ - x) (τ (Q.coeff x)) else 0)‖ < M := by
    rw [map_sum]
    have hterm : ∀ x ∈ Q.support.erase d₀,
        ‖P (if x ≤ d₀ then coeff (d₀ - x) (τ (Q.coeff x)) else 0)‖ < M := by
      intro x hx
      obtain ⟨hxd, hxs⟩ := Finset.mem_erase.1 hx
      split_ifs with hx'
      · refine (h.bounded_apply _ _).trans_lt (lt_of_le_of_ne (hle x) fun heq => hxd ?_)
        have hxS : x ∈ S' := Finset.mem_filter.2 ⟨hxs, heq⟩
        exact le_antisymm hx' (hmin.2 hxS hx')
      · rw [map_zero, norm_zero]; exact hM
    by_cases hn : (Q.support.erase d₀).Nonempty
    · obtain ⟨i, hi, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Q.support.erase d₀)
        (fun x => P (if x ≤ d₀ then coeff (d₀ - x) (τ (Q.coeff x)) else 0))
      exact hle'.trans_lt (hterm i (hi hn))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.sum_empty, norm_zero]; exact hM
  have hx : ‖P (Q.coeff d₀)‖ = M := hd₀.2
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hx]; exact hrest.ne'), hx, max_eq_left hrest.le]

theorem IsBoundedConstantCoeffSection.norm_evalHom_eq (h : IsBoundedConstantCoeffSection P τ) (hg : IsGaussPoint P b) {χ : K →+* Ω} (hχ : ∀ f, HasValueAt P b (τ f) (χ f)) (Q : MvPolynomial σ K) :
    ‖evalHom χ b Q‖ = ‖evalHom P b Q‖ := by
  have hv : HasValueAt P b (MvPolynomial.eval₂ τ X Q) (evalHom χ b Q) :=
    HasValueAt.of_ringHom_mvPolynomial hg.1 (MvPolynomial.eval₂Hom τ X) (evalHom χ b) (fun c => by simpa [evalHom] using hχ c)
      (fun i => by simpa [evalHom] using HasValueAt.hasValueAt_X i) Q
  exact le_antisymm (hv.norm_le hg (h.coeffsBoundedBy_eval₂ Q (hg.coeffsBoundedBy_norm_evalHom Q))) (norm_evalHom_le_of_coeffsBoundedBy hg.1 (h.coeffsBoundedBy_of_eval₂ Q (hv.coeffsBoundedBy_norm hg)))

omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.inj (hg : IsGaussPoint P b) : Function.Injective (evalHom P b) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  ext d
  have := hg.2 Q d
  rw [hQ, norm_zero, norm_le_zero_iff, _root_.map_eq_zero] at this
  simpa using this

omit [IsUltrametricDist Ω] in
theorem exists_small_subfield_isometry_extension [Finite σ] (hg : IsGaussPoint P b) {χ : K →+* Ω} (hχ : ∀ Q, ‖evalHom χ b Q‖ = ‖evalHom P b Q‖) :
    ∃ (M : Subfield Ω) (s : M →+* Ω), Cardinal.mk M ≤ max (Cardinal.mk K) Cardinal.aleph0 ∧ (∀ z : M, ‖s z‖ = ‖(z : Ω)‖) ∧
      ∀ Q, ∃ h : evalHom P b Q ∈ M, s ⟨_, h⟩ = evalHom χ b Q := by
  have h1 := hg.inj
  have h2 : Function.Injective (evalHom χ b) := by
    rw [injective_iff_map_eq_zero] at h1 ⊢
    exact fun Q hQ => h1 Q (by rw [← norm_eq_zero, ← hχ, hQ, norm_zero])
  let A := MvPolynomial σ K
  let l1 : FractionRing A →+* Ω := IsFractionRing.lift h1
  let l2 : FractionRing A →+* Ω := IsFractionRing.lift h2
  have hl1 : ∀ Q, l1 (algebraMap A _ Q) = evalHom P b Q := fun Q => IsFractionRing.lift_algebraMap h1 Q
  have hl2 : ∀ Q, l2 (algebraMap A _ Q) = evalHom χ b Q := fun Q => IsFractionRing.lift_algebraMap h2 Q
  let e := l1.rangeRestrictFieldEquiv
  refine ⟨l1.fieldRange, l2.comp e.symm.toRingHom, ?_, fun z => ?_, fun Q => ⟨⟨algebraMap A _ Q, hl1 Q⟩, ?_⟩⟩
  · rw [← Cardinal.mk_congr e.toEquiv, Cardinal.mk_fractionRing]
    refine MvPolynomial.cardinalMk_le_max_lift.trans ?_
    have : Cardinal.lift.{u} (Cardinal.mk σ) ≤ Cardinal.aleph0 := by
      rw [Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0
    rw [Cardinal.lift_uzero]
    exact max_le (max_le (le_max_left _ _) (this.trans (le_max_right _ _))) (le_max_right _ _)
  · obtain ⟨x, rfl⟩ := e.surjective z
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have e1 : ((e (algebraMap A _ n / algebraMap A _ d) : l1.fieldRange) : Ω) = l1 (algebraMap A _ n / algebraMap A _ d) := rfl
    rw [e1]
    show ‖l2 (e.symm (e _))‖ = _
    rw [RingEquiv.symm_apply_apply, map_div₀, map_div₀, hl1, hl1, hl2, hl2, norm_div, norm_div, hχ, hχ]
  · have e1 : (⟨evalHom P b Q, ⟨algebraMap A _ Q, hl1 Q⟩⟩ : l1.fieldRange) = e (algebraMap A _ Q) :=
      Subtype.ext (hl1 Q).symm
    rw [e1]
    show l2 (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply, hl2]

theorem IsBoundedConstantCoeffSection.coeffsBoundedBy_mapCoeffsToSumHom {σ₂ : Type} (h : IsBoundedConstantCoeffSection P τ) (F : MvPowerSeries σ₂ K) (t : ℝ) (hF : CoeffsBoundedBy P F t) : CoeffsBoundedBy P (mapCoeffsToSumHom τ F) t :=
  fun d => by rw [mapCoeffsToSumHom_apply, coeff_mapCoeffsToSumFun]; exact (h.bounded_apply _ _).trans (hF _)

theorem IsBoundedConstantCoeffSection.isBoundedSeriesHomWithValues_mapCoeffsToSumHom [Finite σ] {σ₂ : Type} (h : IsBoundedConstantCoeffSection P τ) {b₂ : σ₂ → Ω} (hb : ∀ i, ‖Sum.elim b b₂ i‖ ≤ 1) {χ : K →+* Ω}
    (hχ : ∀ f, HasValueAt P b (τ f) (χ f)) : IsBoundedSeriesHomWithValues P (Sum.elim b b₂) (mapCoeffsToSumHom τ) (evalHom χ b₂) :=
  IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt hb h.coeffsBoundedBy_mapCoeffsToSumHom (fun c => by rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_C, constantCoeff_rename, h.id0])
    (fun i => by rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_X, constantCoeff_X])
    (fun c => by
      rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_C]
      simpa [evalHom] using HasValueAt.rename hb Function.Embedding.inl (hχ c))
    (fun i => by rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_X]; simpa [evalHom] using HasValueAt.hasValueAt_X (P := P) (b := Sum.elim b b₂) (Sum.inr i))

noncomputable def formalGroupLaw (T : K) (ε : σ → Bool) (i : σ) : MvPowerSeries (σ ⊕ σ) K :=
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)
noncomputable def formalGroupInverse (T : K) (ε : σ → Bool) (i : σ) : MvPowerSeries σ K := if ε i then -X i * (1 + C T * X i)⁻¹ else -X i

variable {T : K} {ε : σ → Bool}
theorem constantCoeff_formalGroupLaw (i : σ) : constantCoeff (formalGroupLaw T ε i) = 0 := by unfold formalGroupLaw; split_ifs <;> simp
theorem constantCoeff_formalGroupInverse (i : σ) : constantCoeff (formalGroupInverse T ε i) = 0 := by unfold formalGroupInverse; split_ifs <;> simp
theorem formalGroupLaw_coeffsBoundedBy_one (hT : ‖P T‖ ≤ 1) (i : σ) : CoeffsBoundedBy P (formalGroupLaw T ε i) 1 := by
  unfold formalGroupLaw
  refine ((CoeffsBoundedBy.coeffsBoundedBy_one_X _).add (CoeffsBoundedBy.coeffsBoundedBy_one_X _)).add ?_
  split_ifs
  exacts [((CoeffsBoundedBy.of_norm_C_le T hT).mul_of_coeffsBoundedBy_one_right (CoeffsBoundedBy.coeffsBoundedBy_one_X _)).mul_of_coeffsBoundedBy_one_right (CoeffsBoundedBy.coeffsBoundedBy_one_X _), CoeffsBoundedBy.zero zero_le_one]
theorem one_add_C_mul_X_coeffsBoundedBy_one (hT : ‖P T‖ ≤ 1) (i : σ) : CoeffsBoundedBy P (1 + C T * X i : MvPowerSeries σ K) 1 := CoeffsBoundedBy.one.add ((CoeffsBoundedBy.of_norm_C_le T hT).mul_of_coeffsBoundedBy_one_right (CoeffsBoundedBy.coeffsBoundedBy_one_X _))
theorem formalGroupInverse_coeffsBoundedBy_one (hT : ‖P T‖ ≤ 1) (i : σ) : CoeffsBoundedBy P (formalGroupInverse T ε i) 1 := by
  unfold formalGroupInverse
  split_ifs
  exacts [(CoeffsBoundedBy.coeffsBoundedBy_one_X _).neg.mul_of_coeffsBoundedBy_one_right ((one_add_C_mul_X_coeffsBoundedBy_one hT i).inv (by simp)), (CoeffsBoundedBy.coeffsBoundedBy_one_X _).neg]
theorem formalGroupLaw_hasValueAt {b₂ : σ → Ω} (hb : ∀ i, ‖Sum.elim b b₂ i‖ ≤ 1) (i : σ) :
    HasValueAt P (Sum.elim b b₂) (formalGroupLaw T ε i) (b i + b₂ i + (if ε i then P T else 0) * b i * b₂ i) := by
  unfold formalGroupLaw
  refine ((HasValueAt.hasValueAt_X (Sum.inl i)).add hb (HasValueAt.hasValueAt_X (Sum.inr i))).add hb ?_
  split_ifs
  · exact ((HasValueAt.hasValueAt_C T).mul hb (HasValueAt.hasValueAt_X (Sum.inl i))).mul hb (HasValueAt.hasValueAt_X (Sum.inr i))
  · simpa using HasValueAt.hasValueAt_C (P := P) (b := Sum.elim b b₂) 0
theorem formalGroupInverse_hasValueAt (hg : IsGaussPoint P b) (hT : ‖P T‖ ≤ 1) (i : σ) :
    HasValueAt P b (formalGroupInverse T ε i) (if ε i then -b i / (1 + P T * b i) else -b i) := by
  have hu : HasValueAt P b (1 + C T * X i) (1 + P T * b i) := by
    simpa using (HasValueAt.hasValueAt_C (P := P) (b := b) 1).add hg.1 ((HasValueAt.hasValueAt_C T).mul hg.1 (HasValueAt.hasValueAt_X i))
  have hn := hu.norm_eq_one hg (one_add_C_mul_X_coeffsBoundedBy_one hT i) (by simp)
  have h0 : 1 + P T * b i ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
  by_cases he : ε i = true
  · refine hasValueAt_of_approx_quotients hg.1 ⟨1, formalGroupInverse_coeffsBoundedBy_one hT i⟩ fun δ hδ => ⟨_, _, _, _, hu, (HasValueAt.hasValueAt_X i).neg, one_add_C_mul_X_coeffsBoundedBy_one hT i, by simp, ?_, ?_⟩
    · rw [formalGroupInverse, if_pos he, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp), mul_one, sub_self]; exact CoeffsBoundedBy.zero hδ.le
    · rw [if_pos he, div_mul_cancel₀ _ h0, sub_self, norm_zero]; exact hδ.le
  · rw [formalGroupInverse, if_neg he, if_neg he]; exact (HasValueAt.hasValueAt_X i).neg

theorem subst_formalGroupLaw_formalGroupInverse [Finite σ] (i : σ) : subst (Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) (formalGroupLaw T ε i) = 0 := by
  have hc : ∀ j, constantCoeff ((Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) j) = 0 := by
    rintro (j | j); exacts [by simp, constantCoeff_formalGroupInverse j]
  rw [← substRingHom_apply _ hc, formalGroupLaw]
  by_cases he : ε i = true
  · have hu := MvPowerSeries.inv_mul_cancel (1 + C T * X i : MvPowerSeries σ K) (by simp)
    rw [if_pos he]
    simp only [map_add, map_mul, substRingHom_X, substRingHom_C, Sum.elim_inl, Sum.elim_inr, formalGroupInverse, if_pos he]
    linear_combination (-X i) * hu
  · rw [if_neg he]
    simp only [map_add, map_zero, substRingHom_X, Sum.elim_inl, Sum.elim_inr, formalGroupInverse, if_neg he]; ring

theorem IsBoundedConstantCoeffSection.exists_hasValueAt_subst_formalGroupInverse [Finite σ] [CompleteSpace Ω] (h : IsBoundedConstantCoeffSection P τ) (hg : IsGaussPoint P b) (hT : ‖P T‖ ≤ 1)
    (hgrp : ∀ f, mapCoeffsToSumHom τ (τ f) = subst (formalGroupLaw T ε) (τ f)) (g : Ω →+* Ω) (hgi : ∀ x, ‖g x‖ = ‖x‖) (hgb : ∀ i, g (b i) = b i)
    (hgT : g (P T) = P T) (hv : ∀ f, HasValueAt P b (τ f) (g (P f))) (f : K) :
    ∃ z, g z = P f ∧ HasValueAt P b (subst (formalGroupInverse T ε) (τ f)) z := by
  set w : σ → Ω := fun i => if ε i then -b i / (1 + P T * b i) else -b i with hw
  have T1 := isBoundedSeriesHomWithValues_substRingHom hg.1 constantCoeff_formalGroupInverse (formalGroupInverse_coeffsBoundedBy_one (ε := ε) hT) (w := w) (formalGroupInverse_hasValueAt hg hT)
  obtain ⟨z, hz⟩ := T1.exists_hasValueAt hg (hv f)
  refine ⟨z, ?_, by rwa [substRingHom_apply] at hz⟩
  have hc : ∀ j, constantCoeff ((Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) j) = 0 := by
    rintro (j | j); exacts [by simp, constantCoeff_formalGroupInverse j]
  have hcs := hasSubst_of_constantCoeff_zero hc
  let U : MvPowerSeries σ K →+* MvPowerSeries σ K := (substRingHom _ hc).comp (mapCoeffsToSumHom τ)
  have UC : ∀ c, U (C c) = τ c := fun c => by
    show substRingHom _ hc (mapCoeffsToSumFun τ (C c)) = _
    rw [mapCoeffsToSumFun_C, rename_eq_subst, substRingHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i => by simp) hcs]
    have : (fun s => subst (Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K)
        (((X : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) K) ∘ (Function.Embedding.inl : σ ↪ σ ⊕ σ)) s)) = (X : σ → MvPowerSeries σ K) :=
      funext fun s => by rw [Function.comp_apply, subst_X hcs]; rfl
    rw [this]; exact congrFun subst_self _
  have UX : ∀ i, U (X i) = formalGroupInverse T ε i := fun i => by
    show substRingHom _ hc (mapCoeffsToSumFun τ (X i)) = _
    rw [mapCoeffsToSumFun_X, substRingHom_X]; rfl
  have Uτ : U (τ f) = C f := by
    show substRingHom _ hc (mapCoeffsToSumHom τ (τ f)) = _
    rw [hgrp, substRingHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_formalGroupLaw) hcs]
    have : (fun s => subst (Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) (formalGroupLaw T ε s)) = 0 := funext subst_formalGroupLaw_formalGroupInverse
    rw [this, subst_zero_eq_C_constantCoeff, h.id0]; simp
  have hgw : ∀ i, g (w i) = w i := fun i => by simp only [hw]; split_ifs <;> simp [hgb, hgT]
  have T2 : IsBoundedSeriesHomWithValues P b U (g.comp (evalHom P w)) := IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt hg.1
    (fun F t hF => by
      show CoeffsBoundedBy P (substRingHom _ hc (mapCoeffsToSumHom τ F)) t
      rw [substRingHom_apply]
      exact (h.coeffsBoundedBy_mapCoeffsToSumHom F t hF).subst hc (by rintro (j | j); exacts [CoeffsBoundedBy.coeffsBoundedBy_one_X j, formalGroupInverse_coeffsBoundedBy_one hT j]))
    (fun c => by rw [UC, h.id0]) (fun i => by rw [UX, constantCoeff_formalGroupInverse]) (fun c => by rw [UC]; simpa [evalHom] using hv c)
    (fun i => by rw [UX]; simpa [evalHom, hgw] using formalGroupInverse_hasValueAt (ε := ε) hg hT i)
  have h2 : HasValueAt P b (U (τ f)) (g z) := T2.hasValueAt_of_approx hg.1 ⟨_, h.bounded_apply f⟩ fun δ hδ => by
    obtain ⟨N, Q, h1, h2, h3, -⟩ := (hv f).2 δ hδ
    refine ⟨N, Q, h1, h2, h3, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub, hgi]
    exact ((hz.mul hg.1 (T1.val Q)).sub hg.1 (T1.val N)).norm_le hg (by rw [← map_mul, ← map_sub]; exact T1.bd _ _ h3)
  rw [Uτ] at h2
  exact h2.unique hg (HasValueAt.hasValueAt_C f)
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation

end FormalGroupLaw

section TaylorDatum

universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem exists_isPBasis_subset_of_closure_frobenius_union (p : ℕ) [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] (hf : IsFrobeniusFinite p K) (S : Set K)
    (hS : ∀ f, f ∈ Subring.closure ({x | ∃ g, x = g ^ p} ∪ S)) :
    ∃ (D : ℕ) (t : Fin D → K), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t ∧ ∀ i, t i ∈ S := by
  classical
  have hf' := (isFrobeniusFinite_iff_moduleFinite p).1 hf
  have hbound : ∀ m (t : Fin m → K), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t → m ≤ Module.finrank (frobeniusFieldRange p K) K := by
    intro m t ht
    have h1 := (linearIndependent_pMonomial_of_isPIndependent p ht).fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1
  let Q : ℕ → Prop := fun m => ∃ t : Fin m → K, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t ∧ ∀ i, t i ∈ S
  have hP0 : Q 0 := by
    refine ⟨Fin.elim0, fun a ha I => ?_, fun i => i.elim0⟩
    rw [Fintype.sum_unique] at ha
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at ha
    convert (pow_eq_zero_iff hp.out.ne_zero).mp ha
  obtain ⟨t, ht, htS⟩ : Q (Nat.findGreatest Q (Module.finrank (frobeniusFieldRange p K) K)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, t, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) ht, htS⟩
  have : Subring.closure ({x | ∃ g, x = g ^ p} ∪ S) ≤ (pMonomialSubfield p t).toSubring := by
    rw [Subring.closure_le]
    rintro s (⟨g, rfl⟩ | hs)
    · exact mem_span_pMonomial_of_mem_frobeniusFieldRange p t (pow_mem_frobeniusFieldRange p g)
    · by_contra hfs
      have h1 := isPIndependent_cons p ht hfs
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ _ h1)
        ⟨_, h1, fun i => Fin.cases hs (fun j => htS j) i⟩
  exact this (hS f)

theorem exists_nonempty_taylorDatum (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (hf : IsFrobeniusFinite p κ) :
    ∃ e, Nonempty (TaylorDatum κ p e) := by
  classical
  obtain ⟨e, s, hs⟩ := (PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hf).1
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := PBasisProperties.existsUniqueTaylorMap p κ s hs
  refine ⟨e, ⟨⟨s, fun c => (hs c).exists, T, fun c => h2 c, fun b n => ?_⟩⟩⟩
  show MvPowerSeries.coeff n (T (s b)) = _
  rw [h1, map_add, MvPowerSeries.coeff_X, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
  · rw [if_neg h0, if_neg h0, zero_add]

variable {k K Ω : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω]

theorem image_sharpClosure_subset [Algebra.EssFiniteType k K] (P : K →ₐ[k] Ω) (htr : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (L' : Subfield Ω)
    (A : Set Ω) (hL : L' = Subfield.closure (Set.range P ∪ A)) (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hA : ∀ x ∈ A, g x = x) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : k, ‖g (algebraMap k Ω c) - algebraMap k Ω c‖ ≤ ρ)
    (hcl : ∀ f, g (P f) ∈ closure (L' : Set Ω)) (S : Set K)
    (hS : ∀ f, f ∈ Subring.closure ({x | ∃ g, x = g ^ ringExpChar K} ∪ S)) (hgS : ∀ f ∈ S, g (P f) ∈ L') :
    g '' sharpClosure (algebraMap k Ω).fieldRange L' ⊆ sharpClosure (algebraMap k Ω).fieldRange L' := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K] at hS
  generalize ringExpChar k = p at hp hc hS
  haveI : Fact p.Prime := ⟨hp⟩
  set κ := (algebraMap k Ω).fieldRange with hκ
  let e : k ≃+* κ := (algebraMap k Ω).rangeRestrictFieldEquiv
  have he : ∀ c, ((e c : κ) : Ω) = algebraMap k Ω c := fun _ => rfl
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP κ p := charP_of_injective_ringHom e.toRingHom.injective p
  letI : Algebra k κ := e.toRingHom.toAlgebra
  letI : Algebra κ K := ((algebraMap k K).comp e.symm.toRingHom).toAlgebra
  haveI : IsScalarTower k κ K := IsScalarTower.of_algebraMap_eq fun c => by
    show _ = algebraMap k K (e.symm (e c)); rw [RingEquiv.symm_apply_apply]
  haveI : Algebra.EssFiniteType κ K := Algebra.EssFiniteType.of_comp k κ K
  haveI : Module.Finite k κ := Module.Finite.of_surjective (Algebra.linearMap k κ) e.surjective
  haveI : Desingularization.LogResolution.FrobeniusFinite κ := Desingularization.LogResolution.FrobeniusFinite.of_moduleFinite k κ p
  have hFκ : IsFrobeniusFinite p κ := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius κ p).1 inferInstance
  have hFk : IsFrobeniusFinite p k := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius k p).1 inferInstance
  obtain ⟨e₀, he₀⟩ := (PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p k hFk).1
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  have hFK : IsFrobeniusFinite p K := PBasisProperties.frobeniusFiniteOfHasPDegree p K _ (PBasisProperties.pDegreeAddTrdeg p k K e₀ n he₀ hn)
  obtain ⟨D, t, ht, htS⟩ := exists_isPBasis_subset_of_closure_frobenius_union p hFK S hS
  obtain ⟨e₁, ⟨t₀⟩⟩ := exists_nonempty_taylorDatum p κ hFκ
  have hPL : ∀ f, P f ∈ L' := fun f => by rw [hL]; exact Subfield.subset_closure (Or.inl ⟨f, rfl⟩)
  have hκL : κ ≤ L' := by rintro _ ⟨c, rfl⟩; rw [← P.commutes]; exact hPL _
  have htr' : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1 := fun c hc0 => by
    obtain ⟨c, rfl⟩ := e.surjective c
    have h0 : c ≠ 0 := fun h => hc0 (by rw [h, map_zero])
    have h1 := htr c⁻¹
    have h2 : 0 < ‖algebraMap k Ω c‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 h0)
    rw [map_inv₀, norm_inv, inv_le_one₀ h2] at h1
    rw [he]; exact le_antisymm (htr c) h1
  obtain ⟨ρ, hρ, hlk⟩ := hl
  have hlk' : ∀ c : κ, ‖g c - c‖ ≤ ρ := fun c => by obtain ⟨c, rfl⟩ := e.surjective c; exact hlk c
  have halg : ∀ c : κ, P (algebraMap κ K c) = c := fun c => by
    obtain ⟨c, rfl⟩ := e.surjective c
    show P (algebraMap k K (e.symm (e c))) = _
    rw [RingEquiv.symm_apply_apply, P.commutes, he]
  have hZ := mapMemSharpClosureOfPBasis p e₁ Ω κ L' t₀ K hκL htr' hFκ D t ht (g.toRingHom.comp P.toRingHom) ρ hρ
    (fun c => by show ‖g (P _) - _‖ ≤ ρ; rw [halg]; exact hlk' c) hcl (fun i => NondegenerateZeros.mem_sharpClosure_of_mem (hgS _ (htS i)))
  have hall : ∀ x ∈ L', g x ∈ sharpClosure κ L' := by
    have : Subfield.closure (Set.range P ∪ A) ≤ (NondegenerateZeros.sharpClosureSubfield κ L').comap g.toRingHom := by
      rw [Subfield.closure_le]
      rintro x (⟨f, rfl⟩ | hx)
      · exact hZ f
      · show g x ∈ sharpClosure κ L'
        rw [hA x hx]; exact NondegenerateZeros.mem_sharpClosure_of_mem (by rw [hL]; exact Subfield.subset_closure (Or.inr hx))
    exact fun x hx => this (hL ▸ hx)
  refine NondegenerateZeros.image_sharpClosure_subset_of_isTwist htr' t₀ (fun b => g (t₀.s b) - t₀.s b) (fun b => ⟨?_, (hlk' _).trans_lt hρ⟩) g hg
    ⟨fun b => by simp, ρ, hρ, hlk'⟩ hall
  exact (NondegenerateZeros.sharpClosureSubfield κ L').sub_mem (hall _ (hκL (t₀.s b).2)) (NondegenerateZeros.mem_sharpClosure_of_mem (hκL (t₀.s b).2))
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation

end TaylorDatum

open MvPowerSeries
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {R₀ S : Subalgebra k K} {p : LocalPresentation k K}

theorem isGaussPoint_of_isGaussTuple {k' : Type u} [Field k'] [Algebra k' Ω] {L : IntermediateField k' Ω} {N : ℕ} {a : Fin N → Ω} (Q : K →+* Ω)
    (hL : ∀ f, Q f ∈ L) (hg : IsGaussTuple (normValuation Ω) L.val a 1) : IsGaussPoint Q a := by
  refine ⟨fun i => ?_, fun F d => ?_⟩
  · have := hg.1 i
    simp only [NormedField.valuation_apply, Pi.one_apply] at this
    rw [← coe_nnnorm, this, NNReal.coe_one]
  · let PL : K →+* L := RingHom.codRestrict Q L hL
    have := hg.2 (MvPolynomial.map PL F) d
    rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at this
    simp only [NormedField.valuation_apply, Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    exact this

theorem isBoundedConstantCoeffSection_expansion (hP : IsIsometricEmbedding η P) (hF : IsFamily η R₀ S p) : IsBoundedConstantCoeffSection (P : K →+* Ω) (p.τ : K →+* MvPowerSeries (Fin p.N) K) :=
  ⟨p.id0, fun f d => by
    have := (hF.isInvariantUnderUnitPolydisc f (by rw [hP.1]; trivial)).2 d
    simp only [radiusPow, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one] at this
    rw [← hP.2, ← hP.2] at this; exact this⟩

theorem coeffsBoundedBy_one_of_hasCoeffsIn (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hS : S ≤ R₀) {σ : Type} {G : MvPowerSeries σ K} (h : HasCoeffsIn S G) :
    CoeffsBoundedBy (P : K →+* Ω) G 1 := fun d => by
  have := (hc.2 _ (hS (h d))).1
  rwa [← hP.2] at this

theorem exists_ringHom_hasValueAt_expansion [CompleteSpace Ω] (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω}
    (hg : IsGaussPoint (P : K →+* Ω) b) : ∃ χ : K →+* Ω, ∀ f, HasValueAt (P : K →+* Ω) b (p.τ f) (χ f) := by
  obtain ⟨hS, -, ⟨t, -, ht, hrat, -⟩, -⟩ := hF.car
  have ht1 : ‖P t‖ < 1 := by rw [hP.2]; exact ((hc.2 t ht.1).2).2 ht.2
  have key : ∀ f ∈ S, ∃ z, HasValueAt (P : K →+* Ω) b (p.τ f) z := fun f hf =>
    exists_hasValueAt_of_approx_quotients hg ⟨_, (isBoundedConstantCoeffSection_expansion hP hF).bounded_apply f⟩ fun ε hε => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht1
      obtain ⟨h, Q, G, h1, -, h3, h4, h5⟩ := hrat f hf n
      refine ⟨h, Q, _, _, HasValueAt.coe_mvPolynomial h, HasValueAt.coe_mvPolynomial Q, coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS fun d => by rw [MvPolynomial.coeff_coe]; exact h1 d,
        by rw [constantCoeff_coe_mvPolynomial, h3], ?_⟩
      rw [mul_comm, h5]
      exact (CoeffsBoundedBy.of_norm_C_le _ (by rw [map_pow, norm_pow]; exact hn.le)).mul_of_coeffsBoundedBy_one_right (coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS h4)
  refine (isBoundedConstantCoeffSection_expansion hP hF).exists_ringHom_hasValueAt hg fun f => ?_
  obtain ⟨x, hx, y, hy, h0, rfl⟩ := hF.frac f
  exact ⟨x, y, h0, rfl, key x hx, key y hy⟩

theorem approxRepresents_of_hasValueAt (hP : IsIsometricEmbedding η P) {σ : Type} {b : σ → Ω} {τ : K → MvPowerSeries σ K} {g : Ω ≃+* Ω}
    (h : ∀ f, HasValueAt (P : K →+* Ω) b (τ f) (g (P f))) : ApproxRepresents η P b τ g := fun f ε hε => by
  obtain ⟨N, Q, h1, -, h3, h4⟩ := (h f).2 ε hε
  exact ⟨N, Q, h1, fun d => by rw [← hP.2]; exact h3 d, h4⟩

theorem hasValueAt_of_approxRepresents [CompleteSpace Ω] (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω}
    (hg : IsGaussPoint (P : K →+* Ω) b) {g : Ω ≃+* Ω} (h : ApproxRepresents η P b p.τ g) (f : K) : HasValueAt (P : K →+* Ω) b (p.τ f) (g (P f)) := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_hasValueAt_expansion hP hc hF hg
  rw [(hχ f).eq_of_approx hg (z' := g (P f)) fun ε hε => by
    obtain ⟨N, Q, h1, h3, h4⟩ := h f ε hε
    exact ⟨N, Q, h1, fun d => by have := h3 d; rwa [← hP.2] at this, h4⟩]
  exact hχ f

theorem mapCoeffsToSumHom_expansion_eq_subst_formalGroupLaw (hF : IsFamily η R₀ S p) (f : K) :
    mapCoeffsToSumHom (p.τ : K →+* MvPowerSeries (Fin p.N) K) (p.τ f) = subst (formalGroupLaw p.T p.ε) (p.τ f) := hF.grp f

theorem hasValueAt_inverseMove_symm [CompleteSpace Ω] (hP : IsIsometricEmbedding η P) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω} (hg : IsGaussPoint (P : K →+* Ω) b)
    {g : Ω ≃+* Ω} (hi : ∀ z, ‖g z‖ = ‖z‖) (hb : ∀ i, g (b i) = b i) (hv : ∀ f, HasValueAt (P : K →+* Ω) b (p.τ f) (g (P f)))
    (f : K) : HasValueAt (P : K →+* Ω) b (inverseMove p f) (g.symm (P f)) := by
  have hT : ‖(P : K →+* Ω) p.T‖ ≤ 1 := by have := hF.T_le; rwa [← hP.2] at this
  have hgT : g (P p.T) = P p.T := (hv p.T).unique hg (by rw [p.apply_radius]; exact HasValueAt.hasValueAt_C p.T)
  obtain ⟨z, h1, h2⟩ := (isBoundedConstantCoeffSection_expansion hP hF).exists_hasValueAt_subst_formalGroupInverse hg hT (mapCoeffsToSumHom_expansion_eq_subst_formalGroupLaw hF) g.toRingHom hi hb hgT hv f
  rw [show g.symm (P f) = z from (g.symm_apply_eq).2 h1.symm]; exact h2

theorem mem_subfield_of_isRationalModulo {σ σ' : Type} {Q : K →+* Ω} {b : σ' → Ω} (hg : IsGaussPoint Q b) {Φ : MvPowerSeries σ K →+* MvPowerSeries σ' K}
    {w : σ → Ω} (T : IsBoundedSeriesHomWithValues Q b Φ (evalHom Q w)) {F : MvPowerSeries σ K} {z : Ω} (hz : HasValueAt Q b (Φ F) z)
    (hr : IsRationalModulo (Set.univ : Set K) 0 F) (L : Subfield Ω) (hQ : ∀ f, Q f ∈ L) (hw : ∀ i, w i ∈ L) : z ∈ L := by
  obtain ⟨h, N, G, -, -, h3, -, h5⟩ := hr
  rw [map_zero, zero_mul, sub_eq_zero] at h5
  have hL : ∀ A : MvPolynomial σ K, evalHom Q w A ∈ L := fun A => by
    induction A using MvPolynomial.induction_on with
    | C a => simpa [evalHom] using hQ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa [evalHom] using hw i)
  have e1 : evalHom Q w h * z = evalHom Q w N := ((T.val h).mul hg.1 hz).unique hg (by rw [← map_mul, h5]; exact T.val N)
  have h0 : evalHom Q w h ≠ 0 := fun h0 => by
    have := (T.val h).coeffsBoundedBy_norm hg 0
    rw [coeff_zero_eq_constantCoeff_apply, T.c0, h3, h0, map_one, norm_one, norm_zero] at this
    exact absurd this (by norm_num)
  rw [show z = evalHom Q w N / evalHom Q w h by rw [← e1]; field_simp]
  exact div_mem (hL N) (hL h)
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsIsometricAutomorphismRepresenting : ExistsIsometricAutomorphismRepresenting k := by
  intro K _ _ Ω _ _ _ _ N c η P L a R₀ S p e hB hcard hP hL hg hc hF
  have ga : IsGaussPoint (P : K →+* Ω) a := isGaussPoint_of_isGaussTuple _ (fun f => (hL _).2 ⟨f, rfl⟩) hg
  obtain ⟨χ, hχ⟩ := exists_ringHom_hasValueAt_expansion hP hc hF (ga.comp_embedding e)
  obtain ⟨M, s, hM, hs, hsQ⟩ := exists_small_subfield_isometry_extension ga (χ := χ)
    (((isBoundedConstantCoeffSection_expansion hP hF).comp_rename e).norm_evalHom_eq ga fun f => HasValueAt.rename ga.1 e (hχ f))
  obtain ⟨j, hj, hjs⟩ := hB M (hM.trans_lt hcard) s hs
  have hjQ : ∀ Q, j (evalHom (P : K →+* Ω) a Q) = evalHom χ a Q := fun Q => by
    obtain ⟨h, h'⟩ := hsQ Q
    rw [← h']; exact hjs ⟨_, h⟩
  have hjP : ∀ f, j (P f) = χ f := fun f => by simpa [evalHom] using hjQ (MvPolynomial.C f)
  refine ⟨j, hj, fun i => by simpa [evalHom] using hjQ (MvPolynomial.X i), ?_, approxRepresents_of_hasValueAt hP fun f => by rw [hjP]; exact hχ f⟩
  obtain ⟨hS, -, ⟨t, -, ht, -, hkt⟩, -⟩ := hF.car
  refine ⟨‖P t‖, by rw [hP.2]; exact ((hc.2 t ht.1).2).2 ht.2, fun x => ?_⟩
  obtain ⟨G, hG, hG'⟩ := hkt x
  rw [← P.commutes, hjP]
  exact ((hχ _).sub (ga.comp_embedding e).1 (HasValueAt.hasValueAt_C _)).norm_le (ga.comp_embedding e)
    (by rw [hG']; exact (CoeffsBoundedBy.of_norm_C_le t le_rfl).mul_of_coeffsBoundedBy_one_right (coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS hG))

theorem satisfiesGroupLawOfRepresents : SatisfiesGroupLawOfRepresents k := by
  classical
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hP hL hg hc hF hR
  have hPL : ∀ f, P f ∈ overPrimeSubfield L := fun f => (hL _).2 ⟨f, rfl⟩
  have ga : IsGaussPoint (P : K →+* Ω) a := isGaussPoint_of_isGaussTuple _ (fun f => (hL _).2 ⟨f, rfl⟩) hg
  have hv := hasValueAt_of_approxRepresents hP hc hF (ga.comp_embedding e) hR
  have hT : ‖(P : K →+* Ω) p.T‖ ≤ 1 := by have := hF.T_le; rwa [← hP.2] at this
  let c : Fin N → overPrimeSubfield L := fun i => if ∃ j, e j = i ∧ p.ε j = true then ⟨P p.T, hPL _⟩ else 0
  have hce : ∀ j, (c (e j) : Ω) = if p.ε j then P p.T else 0 := fun j => by
    by_cases h : p.ε j = true
    · simp only [c]; rw [if_pos ⟨j, rfl, h⟩, if_pos h]
    · simp only [c]
      rw [if_neg (by rintro ⟨j', h1, h2⟩; exact h (e.injective h1 ▸ h2)), if_neg h]; rfl
  refine ⟨c, fun i => ?_, ?_⟩
  · simp only [c]; split_ifs
    · exact hT
    · simp
  rintro a' a'' hg' Q₁ Q₂ Q₃ ⟨j₁, i₁, k₁, l₁, m₁⟩ ⟨j₂, i₂, k₂, l₂, m₂⟩ ⟨j₃, i₃, k₃, l₃, m₃⟩
  simp only [if_true] at m₁ m₂ m₃
  have gb : IsGaussPoint (P : K →+* Ω) (Sum.elim (fun i => a' (e i)) fun i => a'' (e i)) := by
    have := (isGaussPoint_of_isGaussTuple (P : K →+* Ω) hPL hg').comp_embedding ((e.sumMap e).trans finSumFinEquiv.toEmbedding)
    convert this using 1
    funext i
    rcases i with i | i
    · exact (Fin.append_left a' a'' (e i)).symm
    · exact (Fin.append_right a' a'' (e i)).symm
  let χ : K →+* Ω := j₁.toRingHom.comp (g.toRingHom.comp (P : K →+* Ω))
  have hχ : ∀ f, HasValueAt (P : K →+* Ω) (fun i => a' (e i)) (p.τ f) (χ f) := fun f => by
    have := (hv f).map_isometry j₁.toRingHom i₁ fun f => k₁ ⟨P f, hPL f⟩
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, l₁] at this
    exact this
  have e₂ : j₂.toRingHom.comp (evalHom (P : K →+* Ω) fun i => a (e i)) = evalHom χ fun i => a'' (e i) :=
    MvPolynomial.ringHom_ext (fun x => by
      have := (k₂ ⟨P x, hPL x⟩).trans (m₁ ⟨P x, hPL x⟩)
      simpa [evalHom, χ] using this) (fun i => by simp [evalHom, l₂])
  refine ⟨0, zero_lt_one, fun z => ?_⟩
  obtain ⟨f, hf⟩ := (hL z).1 z.2
  have v₂ := ((isBoundedConstantCoeffSection_expansion hP hF).isBoundedSeriesHomWithValues_mapCoeffsToSumHom gb.1 hχ).hasValueAt_of_approx (F := p.τ f) (z := j₂ (g (P f))) gb.1 (hv f).1 fun ε hε => by
    obtain ⟨M, Q, h1, h2, h3, h4⟩ := (hv f).2 ε hε
    refine ⟨M, Q, h1, h2, h3, ?_⟩
    rw [← i₂, map_sub, map_mul] at h4
    rw [← e₂]; exact h4
  have v₃ : HasValueAt (P : K →+* Ω) (Sum.elim (fun i => a' (e i)) fun i => a'' (e i)) (subst (formalGroupLaw p.T p.ε) (p.τ f))
      (j₃ (g (P f))) := by
    refine HasValueAt.subst gb.1 constantCoeff_formalGroupLaw (formalGroupLaw_coeffsBoundedBy_one hT) (formalGroupLaw_hasValueAt gb.1) ?_
    have := (hv f).map_isometry j₃.toRingHom i₃ fun f => k₃ ⟨P f, hPL f⟩
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, l₃, hce] at this
    exact this
  rw [mapCoeffsToSumHom_expansion_eq_subst_formalGroupLaw hF] at v₂
  rw [m₂, m₃, ← hf, v₂.unique gb v₃]; simp

theorem preservesSharpClosureOfRepresents : PreservesSharpClosureOfRepresents k := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hP hL hft hg hc hF hi ha hl hR
  have ga : IsGaussPoint (P : K →+* Ω) a := isGaussPoint_of_isGaussTuple _ (fun f => (hL _).2 ⟨f, rfl⟩) hg
  have gb := ga.comp_embedding e
  have hv := hasValueAt_of_approxRepresents hP hc hF gb hR
  have hw := hasValueAt_inverseMove_symm hP hF gb hi (fun i => ha _) hv
  have hT : ‖(P : K →+* Ω) p.T‖ ≤ 1 := by have := hF.T_le; rwa [← hP.2] at this
  set L' := (adjoinTuple L a).toSubfield with hL'
  have hPL : ∀ f, P f ∈ L' := fun f => (le_sup_left : L ≤ adjoinTuple L a) ((hL _).2 ⟨f, rfl⟩)
  have haL : ∀ i, a i ∈ L' := fun i =>
    (le_sup_right : _ ≤ adjoinTuple L a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hcl : L' = Subfield.closure (Set.range P ∪ Set.range a) := by
    refine le_antisymm ?_ (Subfield.closure_le.2 (by rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩); exacts [hPL f, haL i]))
    let E := (Subfield.closure (Set.range P ∪ Set.range a)).toIntermediateField (K := k) fun x =>
      Subfield.subset_closure (Or.inl ⟨algebraMap k K x, P.commutes x⟩)
    have : adjoinTuple L a ≤ E := sup_le (fun z hz => Subfield.subset_closure (Or.inl ((hL z).1 hz)))
      (IntermediateField.adjoin_le_iff.2 fun z hz => Subfield.subset_closure (Or.inr hz))
    exact this
  have htr : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by rw [← P.commutes, hP.2]; exact η.triv c
  obtain ⟨S₀, ⟨-, -, hS₀⟩, hrat⟩ := hF.car.2.2.2
  have hS₁ : ∀ f, f ∈ Subring.closure ({x | ∃ g, x = g ^ ringExpChar K} ∪ S₀) := fun f => by
    simpa using hS₀ f trivial
  have T0 := isBoundedSeriesHomWithValues_substRingHom (P := (P : K →+* Ω)) gb.1 (c := X) (fun i => by simp) (fun i => CoeffsBoundedBy.coeffsBoundedBy_one_X i) (fun i => HasValueAt.hasValueAt_X i)
  have T1 := isBoundedSeriesHomWithValues_substRingHom gb.1 constantCoeff_formalGroupInverse (formalGroupInverse_coeffsBoundedBy_one (ε := p.ε) hT) (formalGroupInverse_hasValueAt gb hT)
  have h1 := image_sharpClosure_subset P htr L' _ hcl g hi (by rintro _ ⟨i, rfl⟩; exact ha i) hl
    (fun f => (hv f).mem_closure gb L' hPL fun i => haL _) S₀ hS₁ fun f hf =>
      mem_subfield_of_isRationalModulo gb T0 (by rw [substRingHom_apply, subst_self]; exact hv f) (hrat f hf) L' hPL fun i => haL _
  have hi' : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hi, g.apply_symm_apply]
  have h2 := image_sharpClosure_subset P htr L' _ hcl g.symm hi' (by rintro _ ⟨i, rfl⟩; exact g.symm_apply_eq.2 (ha i).symm)
    (hl.imp fun ρ h => ⟨h.1, fun c => by rw [← hi, map_sub, g.apply_symm_apply, norm_sub_rev]; exact h.2 c⟩)
    (fun f => (hw f).mem_closure gb L' hPL fun i => haL _) S₀ hS₁ fun f hf =>
      mem_subfield_of_isRationalModulo gb T1 (by rw [substRingHom_apply]; exact hw f) (hrat f hf) L' hPL fun i => by
        split_ifs
        exacts [div_mem (neg_mem (haL _)) (add_mem (one_mem _) (mul_mem (hPL _) (haL _))), neg_mem (haL _)]
  exact h1.antisymm fun z hz => ⟨g.symm z, h2 ⟨z, hz, rfl⟩, g.apply_symm_apply z⟩

end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
