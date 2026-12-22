module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueOfLiftedCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeMonomialPullback

@[expose] public section

section SumInrFinsupp

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ β : Type}

theorem coeff_compExpansion (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (f : K) (D : σ ⊕ β →₀ ℕ) :
    coeff D (compExpansion τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp D).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp D).2 (τ₂ f))) := rfl

theorem sumFinsuppEquivProdFinsupp_zero : Finsupp.sumFinsuppEquivProdFinsupp (0 : σ ⊕ β →₀ ℕ) = (0, 0) := by
  ext <;> simp

noncomputable def sumInrFinsupp (d : β →₀ ℕ) : σ ⊕ β →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d)

theorem sumFinsuppEquivProdFinsupp_sumInrFinsupp_fst (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (sumInrFinsupp (σ := σ) d)).1 = 0 := by
  simp [sumInrFinsupp]

theorem sumFinsuppEquivProdFinsupp_sumInrFinsupp_snd (d : β →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (sumInrFinsupp (σ := σ) d)).2 = d := by
  simp [sumInrFinsupp]

theorem sumInrFinsupp_apply_inr (d : β →₀ ℕ) (b : β) : sumInrFinsupp (σ := σ) d (Sum.inr b) = d b := by
  simp [sumInrFinsupp, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem coeff_sumInrFinsupp_compExpansion {τ₁ : K → MvPowerSeries σ K} (h₁ : IsConstantCoeffSection τ₁) (τ₂ : K → MvPowerSeries β K) (f : K)
    (d : β →₀ ℕ) : coeff (sumInrFinsupp d) (compExpansion τ₁ τ₂ f) = coeff d (τ₂ f) := by
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_sumInrFinsupp_fst, sumFinsuppEquivProdFinsupp_sumInrFinsupp_snd, coeff_zero_eq_constantCoeff_apply, h₁]

theorem coeff_zero_compExpansion {τ₁ : K → MvPowerSeries σ K} (h₁ : IsConstantCoeffSection τ₁) {τ₂ : K → MvPowerSeries β K} (h₂ : IsConstantCoeffSection τ₂)
    (f : K) : coeff 0 (compExpansion τ₁ τ₂ f) = f := by
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_zero, coeff_zero_eq_constantCoeff_apply, h₁, coeff_zero_eq_constantCoeff_apply, h₂]

theorem compExpansion_one (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K β) : compExpansion τ₁ τ₂ 1 = 1 := by
  classical
  ext D
  rw [coeff_compExpansion, map_one, coeff_one]
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp D).2 = 0
  · rw [if_pos h2, map_one, coeff_one, coeff_one]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp D).1 = 0
    · have : D = 0 := by
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        rw [sumFinsuppEquivProdFinsupp_zero]; exact Prod.ext h1 h2
      rw [if_pos h1, if_pos this]
    · have : D ≠ 0 := by rintro rfl; rw [sumFinsuppEquivProdFinsupp_zero] at h1; exact h1 rfl
      rw [if_neg h1, if_neg this]
  · have : D ≠ 0 := by rintro rfl; rw [sumFinsuppEquivProdFinsupp_zero] at h2; exact h2 rfl
    rw [if_neg h2, map_zero, map_zero, coeff_one, if_neg this]

theorem hasCoeffsIn_C_inv_mul_compExpansion_mul {z : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K β) (hk₁ : Preserves τ₁ (z : Set K))
    (hk₂ : Preserves τ₂ (z : Set K)) {n : K} (hn : n ≠ 0) (hs₁ : IsUnitMultiple (z : Set K) τ₁ n)
    (hs₂ : IsUnitMultiple (z : Set K) τ₂ n) {a : K} (ha : a ∈ z) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * compExpansion τ₁ τ₂ (n * a)) := by
  intro D
  rw [coeff_C_mul, coeff_compExpansion]
  obtain ⟨U₂, hU₂, -, he₂⟩ := hs₂
  obtain ⟨U₁, hU₁, -, he₁⟩ := hs₁
  rw [map_mul, he₂, mul_assoc, coeff_C_mul, map_mul, he₁, mul_assoc, coeff_C_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]
  exact RescaledCoefficients.hasCoeffsIn_mul hU₁ (hk₁ _ (RescaledCoefficients.hasCoeffsIn_mul hU₂ (hk₂ a ha) _)) _

theorem coeff_zero_C_inv_mul_compExpansion_mul (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K β) (h₁ : IsConstantCoeffSection τ₁) (h₂ : IsConstantCoeffSection τ₂) {n : K} (hn : n ≠ 0)
    (a : K) : coeff 0 (C n⁻¹ * compExpansion τ₁ τ₂ (n * a)) = a := by
  rw [coeff_C_mul, coeff_zero_compExpansion h₁ h₂, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem mul_inrDegreeZeroPart_sub_eq_mul_sub (G Y : MvPowerSeries (σ ⊕ β) K) :
    (G * Y) * inrDegreeZeroPart G - G * inrDegreeZeroPart (G * Y) = G * inrDegreeZeroPart G * (Y - inrDegreeZeroPart Y) := by
  simp only [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.inrDegreeZeroPart_mul]
  ring

theorem hasUnitCoeff_mul {z : Subalgebra k K} [IsLocalRing z] {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) (hFu : HasUnitCoeff z F) (hGu : HasUnitCoeff z G) : HasUnitCoeff z (F * G) := by
  have hFG : HasCoeffsIn (z : Set K) (F * G) := RescaledCoefficients.hasCoeffsIn_mul hF hG
  rw [DegreeZeroParts.hasUnitCoeff_iff_map_residue_ne_zero z _ hF] at hFu
  rw [DegreeZeroParts.hasUnitCoeff_iff_map_residue_ne_zero z _ hG] at hGu
  rw [DegreeZeroParts.hasUnitCoeff_iff_map_residue_ne_zero z _ hFG]
  have e : DegreeZeroParts.liftCoeffs z (F * G) hFG = DegreeZeroParts.liftCoeffs z F hF * DegreeZeroParts.liftCoeffs z G hG :=
    DegreeZeroParts.liftCoeffs_eq_of_map_eq z _ hFG _ (by rw [map_mul, DegreeZeroParts.map_liftCoeffs, DegreeZeroParts.map_liftCoeffs])
  rw [e, map_mul]
  exact mul_ne_zero hFu hGu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

end SumInrFinsupp

section TubeBoundByIdealNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R' S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' S).add_mem ha hb
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R') • y := rfl
    rw [e]
    exact (Submodule.span R' S).smul_mem _ hy

theorem hasCenter_of_dominates {w : SeminormPoint k K} {z R : Subalgebra k K} (hw : w.HasCenterOn z) (hd : Dominates z R) :
    w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hf, hU.2.1, hd.1 hU.2.2⟩
  · intro hU
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hU⟩).2

theorem isPoint_of_mem (hV : BirationalSubalgebras.VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {z : Subalgebra k K} (hz : z ∈ W) :
    BirationalSubalgebras.IsPoint z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact ⟨A, hA, hzA⟩

theorem subset_and_exists_finite_generators (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨hsub, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt (CongruenceModNonUnits.isOpenIn_self hW) hJ hR
  have hTJ : T ⊆ J R := fun x hx => hJT ▸ (Submodule.subset_span hx : x ∈ spanIn R T)
  exact ⟨hsub, T, hT, ⟨f, hfT⟩, hTJ.trans hsub, hJT, f, hTJ hfT, hf0⟩

theorem one_mem_apply_top (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    (htop : (⊤ : Subalgebra k K) ∈ W) : (1 : K) ∈ J ⊤ := by
  obtain ⟨-, T, -, -, -, hJT, f, hf, hf0⟩ := subset_and_exists_finite_generators hI hW hJ htop
  have hm : f⁻¹ * f ∈ J ⊤ := by
    rw [hJT] at hf ⊢
    have := (Submodule.span (⊤ : Subalgebra k K) T).smul_mem (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k K)) hf
    exact this
  rwa [inv_mul_cancel₀ hf0] at hm

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : BallAppending.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem exists_dominated_mem_monomials_of_pullback_eq_span (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k)
    (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf k B.K} (hE : B.F.IsAdmissibleIdeal B.space E) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {g : B.K} (hg : pullback B.space E z = spanIn z {g}) :
    ∃ R₀ ∈ B.space, Dominates z R₀ ∧ BirationalSubalgebras.IsLocalSubalgebra z ∧ g ∈ monomials (pullback C.X C.π) z ∧ spanIn z (E R₀) = spanIn z {g} ∧
      E R₀ ⊆ R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hset.loc.op.1 hz
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hpE : pullback B.F.X E z = spanIn z (E R₀) := hI.pull_at B.F.var hR₀ hloc hdom
  obtain ⟨hER, -, -, -, -, -, f, hf, hf0⟩ := subset_and_exists_finite_generators hI B.F.var hE.1 hR₀
  have hgg : g ∈ spanIn z {g} := Submodule.subset_span rfl
  have hgz : g ∈ z := by
    rw [← hg, hpE] at hgg
    exact CubePullbackMonomials.spanIn_subset_of_le z z le_rfl _ (hER.trans hdom.1) hgg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf' : f ∈ spanIn z (E R₀) := Submodule.subset_span hf
    rw [← hpE, hg] at hf'
    obtain ⟨a, -, ha⟩ := (CubePullbackMonomials.mem_spanIn_singleton_iff z 0 f).1 hf'
    exact hf0 (by rw [ha, mul_zero])
  refine ⟨R₀, hR₀, hdom, hloc, ⟨hgz, hg0, ?_⟩, by rw [← hpE, hg], hER⟩
  rw [hI.pull_self C.var C.idl hz, hset.loc.π_eq z hz, hI.pull_at B.F.var hR₀ hloc hdom]
  apply CubePullbackMonomials.spanIn_subset_radicalIn_singleton_of_le z z le_rfl hgz
  intro b hb'
  obtain ⟨hbR, n, hn⟩ := hE.2.2 R₀ hR₀ (CubePullbackMonomials.mem_pullback_of_mem B.F.X B.F.π hR₀ hb')
  refine ⟨hdom.1 hbR, n, ?_⟩
  rw [← hg, hpE]
  exact spanIn_mono hdom.1 _ hn

theorem exists_mem_eq_mul_of_forall_tube_le_idealNorm (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hvt : BirationalSubalgebras.ValuativeCriterion k) (hicl : BirationalSubalgebras.IntegralClosureProperties k)
    (hpt : BirationalSubalgebras.ValuativePointProperties k) (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf k B.K} (hE : B.F.IsAdmissibleIdeal B.space E)
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {g : B.K} (hg : pullback B.space E z = spanIn z {g}) {f' : B.K}
    (hf' : ∀ u' ∈ B.F.tube {z}, u'.v f' ≤ B.idealNorm E u') : ∃ h ∈ z, f' = h * g := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominated_mem_monomials_of_pullback_eq_span hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := subset_and_exists_finite_generators hI B.F.var hE.1 hR₀
  have hzpt := isPoint_of_mem hV C.var hz
  have key : ∀ w : SeminormPoint k B.K, w.R = ⊤ → w.HasCenterOn z → w.v f' ≤ w.v g := by
    intro w hw hwc
    have hwt : w ∈ B.F.tube {z} := by
      refine ⟨?_, ?_, z, rfl, hwc⟩
      · rw [hw]; exact hV.top B.F.var
      · rw [hw]; exact one_mem_apply_top hI B.F.var B.F.idl (hV.top B.F.var)
    refine (hf' w hwt).trans ?_
    obtain ⟨⟨g₁, hg₁T, hnm⟩, -⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hwc hdom) hTf hTn hTR hET
    show idealNorm B.F.X E w ≤ w.v g
    rw [hnm]
    have hg₁E : g₁ ∈ E R₀ := by rw [hET]; exact Submodule.subset_span hg₁T
    have hg₁ : g₁ ∈ spanIn z {g} := hspan ▸ (Submodule.subset_span hg₁E : g₁ ∈ spanIn z (E R₀))
    obtain ⟨a, ha, rfl⟩ := (CubePullbackMonomials.mem_spanIn_singleton_iff z g g₁).1 hg₁
    rw [w.mul a (hwc.1 ha) g (hwc.1 hmono.1)]
    exact mul_le_of_le_one_left (w.nonneg g) (hwc.2 a ha).1
  have hf'i : f' ∈ integralClosureIdeal z {g} :=
    (hvt.test hzpt (Set.finite_singleton g) ⟨g, rfl, hmono.2.1⟩).2 (fun w hw hwc => ⟨g, rfl, key w hw hwc⟩)
  rw [hicl.princ (hb.pt hzpt).2.1] at hf'i
  obtain ⟨a, ha, e⟩ := (CubePullbackMonomials.mem_spanIn_singleton_iff z g f').1 hf'i
  exact ⟨a, ha, e⟩

theorem toFun_le_idealNorm_and_pos (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hicl : BirationalSubalgebras.IntegralClosureProperties k) (hpt : BirationalSubalgebras.ValuativePointProperties k)
    (hM : BirationalSubalgebras.ModelProperties k) (hlf : BallAppending.LocalizationProperties k) (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf k B.K}
    (hE : B.F.IsAdmissibleIdeal B.space E) {z : Subalgebra k B.K} (hz : z ∈ C.X) {g : B.K} (hg : pullback B.space E z = spanIn z {g})
    {u : SeminormPoint k B.K} (hu : u ∈ C.tube C.X) (hcz : u.HasCenterOn z) : u.v g ≤ B.idealNorm E u ∧ 0 < B.idealNorm E u := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominated_mem_monomials_of_pullback_eq_span hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := subset_and_exists_finite_generators hI B.F.var hE.1 hR₀
  obtain ⟨⟨g₁, -, hnm⟩, hle⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hcz hdom) hTf hTn hTR hET
  have hnn : 0 ≤ B.idealNorm E u := by
    show 0 ≤ idealNorm B.F.X E u
    rw [hnm]
    exact u.nonneg g₁
  refine ⟨hicl.norm hcz (fun x hx => hcz.1 (hdom.1 (hER hx))) (hcz.1 hmono.1) ?_ hnn hle, ?_⟩
  · exact hicl.span.2.2.1 (hspan ▸ (Submodule.subset_span rfl : g ∈ spanIn z {g}))
  · exact hM.pos (hM.self B.F).1 (CongruenceModNonUnits.isOpenIn_self B.F.var) hE.1 hE.2.2 ((hlf B J' C c hset.loc).2.1 hu)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

end TubeBoundByIdealNorm

section DoubleSubstitutionCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem exists_hasCoeffsIn_C_inv_mul_eq_mul {z : Subalgebra k K} (τ : PowerSeriesHom k K σ) (hk : Preserves τ (z : Set K)) {n : K} (hn : n ≠ 0)
    (hs : IsUnitMultiple (z : Set K) τ n) {a : K} (ha : a ∈ z) : ∃ U : MvPowerSeries σ K, HasCoeffsIn (z : Set K) U ∧
      constantCoeff U = 1 ∧ C n⁻¹ * τ (n * a) = U * τ a ∧ HasCoeffsIn (z : Set K) (C n⁻¹ * τ (n * a)) := by
  obtain ⟨U, hU, hU1, he⟩ := hs
  have e : C n⁻¹ * τ (n * a) = U * τ a := by
    rw [map_mul, he, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  exact ⟨U, hU, hU1, e, e ▸ RescaledCoefficients.hasCoeffsIn_mul hU (hk a ha)⟩

theorem exists_coeff_subst_subst_eq_mul_nonUnitsIn (hSA : PowerSeriesMapProperties k) (hb : BirationalSubalgebras.SubalgebraSpecProperties k) {z : Subalgebra k K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {N M N₀ : ℕ}
    (c' : Fin N → MvPowerSeries (Fin M) K) (c₁ : Fin M → MvPowerSeries (Fin N₀) K) (hc' : HasZeroConstantCoeffIn (z : Set K) c')
    (hc₁ : HasZeroConstantCoeffIn (z : Set K) c₁) {F : MvPowerSeries (Fin N) K} {g : K} (hg0 : g ≠ 0)
    (hF : HasCoeffsIn (z : Set K) (C g⁻¹ * F)) (hno : ∀ d, d ≠ 0 → ¬ IsUnitIn z (coeff d (C g⁻¹ * F))) :
    ∀ d, d ≠ 0 → ∃ x ∈ nonUnitsIn z, coeff d (subst c₁ (subst c' F)) = g * x := by
  classical
  set κ := constantCoeff (C g⁻¹ * F)
  set Φ := C g⁻¹ * F - C κ with hΦdef
  have hΦ : HasCoeffsIn (nonUnitsIn z) Φ := by
    intro d
    by_cases hd : d = 0
    · subst hd
      rw [hΦdef, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, sub_self]
      exact MonomialProductsOnBoxes.zero_mem_nonUnitsIn z
    · rw [hΦdef, map_sub, coeff_C, if_neg hd, sub_zero]
      exact ⟨hF d, hno d hd⟩
  have hspan : spanIn z (nonUnitsIn z) = nonUnitsIn z := hb.nonU_add hz
  have ha' : HasSubst c' := hasSubst_of_constantCoeff_zero (fun a => (hc' a).2)
  have ha₁ : HasSubst c₁ := hasSubst_of_constantCoeff_zero (fun a => (hc₁ a).2)
  have h1 : HasCoeffsIn (nonUnitsIn z) (subst c₁ (subst c' Φ)) := by
    have h0 : HasCoeffsIn (spanIn z (nonUnitsIn z)) Φ := by rw [hspan]; exact hΦ
    have := hSA.coefIn_subst hc₁ (hSA.coefIn_subst hc' h0)
    rwa [hspan] at this
  have e : subst c₁ (subst c' Φ) = C g⁻¹ * subst c₁ (subst c' F) - C κ := by
    rw [hΦdef, subst_sub ha', subst_mul ha', subst_C, subst_C, subst_sub ha₁, subst_mul ha₁, subst_C, subst_C]
  intro d hd
  have hx := h1 d
  rw [e, map_sub, coeff_C_mul, coeff_C, if_neg hd, sub_zero] at hx
  exact ⟨_, hx, by rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

end DoubleSubstitutionCoefficients

section BallPresentationSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isAlgIndepGenerators_single (i : K →ₐ[k] K') (T : K') (h1 : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (h2 : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsAlgIndepGenerators i ![T] := by
  have e : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ => ()) := by
    funext a; fin_cases a; rfl
  have hr : Set.range (![T] : Fin 1 → K') = Set.range (fun _ : Unit => T) := by
    ext x; simp
  refine ⟨?_, by rw [hr]; exact h2⟩
  rw [e]
  exact h1.comp _ (fun a b _ => Subsingleton.elim a b)

theorem pullback_subset_and_exists_ne_zero (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal W J) {R R₁ : Subalgebra k K} (hR₁ : R₁ ∈ W) (hloc : BirationalSubalgebras.IsLocalSubalgebra R) (hd : Dominates R R₁) :
    pullback W J R ⊆ R ∧ ∃ f ∈ pullback W J R, f ≠ 0 := by
  rw [hI.pull_at hW hR₁ hloc hd]
  obtain ⟨hsub, -, -, -, -, -, f, hf, hf0⟩ := subset_and_exists_finite_generators hI hW hJ hR₁
  exact ⟨CubePullbackMonomials.spanIn_subset_of_le R R le_rfl _ (hsub.trans hd.1), f, Submodule.subset_span hf, hf0⟩

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : BallAppending.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem exists_subst_expansion_eq_of_isBallPresentation (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k)
    (hBallTranslationProperties : BallTranslationProperties k) (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K} (hz : z ∈ C.X)
    {p : LocalPresentation k B.K} (hp : IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) {y : Subalgebra k A.K} (hy : y ∈ V)
    (hdy : Dominates z (y.map i)) {p₀ : LocalPresentation k B.K} (hp₀ : IsBallPresentation i A.boundaryIdeal y ![T] T p₀) :
    ∃ (M : ℕ) (c' : Fin p.N → MvPowerSeries (Fin M) B.K) (c₁ : Fin M → MvPowerSeries (Fin p₀.N) B.K),
      HasZeroConstantCoeffIn (z : Set B.K) c' ∧ HasZeroConstantCoeffIn (z : Set B.K) c₁ ∧ ∀ f, p₀.τ f = subst c₁ (subst c' (p.τ f)) := by
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hrep, hpc⟩ := hp
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hvar : IsNormalSeparatedVariety (normalizedBlowup A.F.X s) := (hNormalizedBlowupProperties.var A.F.var hset.st.1.1).1
  have hRy : R = y := hV.dom_eq hvar (hset.op.1 hR) (hset.op.1 hy) (CubePullbackMonomials.isLocal_comap i z hloc)
    (CubePullbackMonomials.dominates_comap i R z hdR) (CubePullbackMonomials.dominates_comap i y z hdy)
  subst hRy
  have hpt : BirationalSubalgebras.IsPoint R := isPoint_of_mem hV hvar (hset.op.1 hR)
  have hRloc : BirationalSubalgebras.IsLocalSubalgebra R := (hb.pt hpt).1
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd₁⟩ := hset.op.1 hR
  obtain ⟨hπR, hπ0⟩ := pullback_subset_and_exists_ne_zero hb hI A.F.var A.F.idl hR₁ hRloc hd₁
  obtain ⟨cR, e'', hb''⟩ := (hBallTranslationProperties.pres_iff i T A.boundaryIdeal R p'').1 hp''
  obtain ⟨c0, e0, hb0⟩ := (hBallTranslationProperties.pres_iff i T A.boundaryIdeal R p₀).1 hp₀
  obtain ⟨τ'', hL''⟩ := (hBallTranslationProperties.pt A.boundaryIdeal R cR hpt hπR hπ0).1
  obtain ⟨τ0, hL0⟩ := (hBallTranslationProperties.pt A.boundaryIdeal R c0 hpt hπR hπ0).1
  have hvars : IsAlgIndepGenerators i ![T] := isAlgIndepGenerators_single i T hset.cube.indep hset.cube.gen
  obtain ⟨c₁, hc₁, hc₁e⟩ := hBallTranslationProperties.rel i T A.boundaryIdeal R z _ _ τ'' _ _ τ0 p'' p₀ e'' e0 hvars hL'' hL0 hb'' hb0 hdR.1
    (CongruenceModNonUnits.mem_of_isBallLocalization hb hset hz)
  obtain ⟨hcc0, hN, hdet⟩ := hrep
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesHomExtensionLaws.inv cc (Fin.cast hN.symm) hcc0 hdet
  refine ⟨p''.N, c', c₁, hc', hc₁.1, fun f => ?_⟩
  rw [hpc f, hinv, hc₁e f]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

end BallPresentationSubstitution

section UnitConstantCoefficient

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ β : Type}

theorem sumInrFinsupp_ne_zero {d : β →₀ ℕ} (hd : d ≠ 0) : sumInrFinsupp (σ := σ) d ≠ 0 := by
  intro h
  apply hd
  have key := sumFinsuppEquivProdFinsupp_sumInrFinsupp_snd (σ := σ) d
  rw [h, sumFinsuppEquivProdFinsupp_zero] at key
  exact key.symm

theorem coeff_sumInrFinsupp_inrDegreeZeroPart {d : β →₀ ℕ} (hd : d ≠ 0) (F : MvPowerSeries (σ ⊕ β) K) : coeff (sumInrFinsupp d) (inrDegreeZeroPart F) = 0 := by
  classical
  rw [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.coeff_inrDegreeZeroPart, if_neg]
  intro hall
  apply hd
  ext b
  rw [← sumInrFinsupp_apply_inr (σ := σ) d b]
  exact hall b

theorem coeff_zero_inrDegreeZeroPart (F : MvPowerSeries (σ ⊕ β) K) : coeff 0 (inrDegreeZeroPart F) = coeff 0 F := by
  classical
  rw [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.coeff_inrDegreeZeroPart, if_pos (fun b => Finsupp.zero_apply)]

theorem hasUnitCoeff_of_isUnitIn_coeff_zero {z : Subalgebra k K} {F : MvPowerSeries σ K} (h : IsUnitIn z (coeff 0 F)) : HasUnitCoeff z F := ⟨0, h⟩

theorem isUnitIn_add_one {z : Subalgebra k K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {h : K} (hh : h ∈ z) (hn : ¬ IsUnitIn z h) :
    IsUnitIn z (h + 1) := by
  rcases hz (-h) (z.neg_mem hh) with h1 | h1
  · exfalso
    apply hn
    refine ⟨hh, fun e => h1.2.1 (by rw [e, neg_zero]), ?_⟩
    have hm := z.neg_mem h1.2.2
    rwa [inv_neg, neg_neg] at hm
  · have e : (1 : K) - -h = h + 1 := by ring
    rwa [e] at h1

theorem one_mem_monomials_of_mem {π : IdealSheaf k K} {z : Subalgebra k K} {g : K} (hg : g ∈ monomials π z) : (1 : K) ∈ monomials π z := by
  refine ⟨z.one_mem, one_ne_zero, fun x hx => ⟨(hg.2.2 hx).1, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

end UnitConstantCoefficient

section AdjoinedPairTranscendental

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem adjoinedPairTranscendental_of_ballProperties (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k)
    (hvt : BirationalSubalgebras.ValuativeCriterion k) (hicl : BirationalSubalgebras.IntegralClosureProperties k) (hpt : BirationalSubalgebras.ValuativePointProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hlf : BallAppending.LocalizationProperties k)
    (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hBallTranslationProperties : BallTranslationProperties k) : BallRankConditions.AdjoinedPairTranscendental k := by
  classical
  intro A B i T N s V Cf c J' c' mb E l p hset hc'M hmb hE hEpr u hu z hz hcz hTz hwl hp y hy hdy f hf hf' p₀ hp₀
    d hd hval
  obtain ⟨g, hg⟩ := hEpr z hz
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominated_mem_monomials_of_pullback_eq_span hb hV hI hset hE hz hg
  have hg0 : g ≠ 0 := hmono.2.1
  have hgz : g ∈ z := hmono.1
  haveI : IsLocalRing z := DegreeZeroParts.isLocalRing_of_isLocalSubalgebra hloc
  obtain ⟨h, hhz, hfh⟩ := exists_mem_eq_mul_of_forall_tube_le_idealNorm hb hV hI hvt hicl hpt hset hE hz hg hf'
  have hfg : i f = g * h := by rw [hfh, mul_comm]
  have hmod : Cf.IsNormalizedBlowup Cf.X := (hM.self Cf).1
  have hop : IsOpenIn Cf.X Cf.X := CongruenceModNonUnits.isOpenIn_self Cf.var
  have hmem : ∀ q ∈ l, IsMember c z q := (hCh.word_ok c hz hwl).1
  have hkl : ∀ q ∈ l, Preserves q.τ (z : Set B.K) := fun q hq => (hCh.mapsCoeffsInto_of_isMember c Cf.var Cf.inv hz (hmem q hq)).1
  have hsl : ∀ q ∈ l, IsUnitMultiple (z : Set B.K) q.τ g := fun q hq => ((hCh.pi c hmod hop Cf.inv).2 z hz q (hmem q hq)).2 g hmono
  have hmemp : IsMember c' z p := Or.inr ⟨mb, hc'M ▸ List.mem_append_right _ (List.mem_singleton_self _), hp⟩
  have hkp : Preserves p.τ (z : Set B.K) := (hCh.mapsCoeffsInto_of_isMember c' Cf.var Cf.inv hz hmemp).1
  have hsp : IsUnitMultiple (z : Set B.K) p.τ g := ((hCh.pi c' hmod hop Cf.inv).2 z hz p hmemp).2 g hmono
  obtain ⟨τw, hτw, hmw⟩ := hSA.word_hom l
  have hwe : (wordExpansion l).τ = τw := funext fun x => (hτw x).symm
  have hkw : Preserves τw (z : Set B.K) := hwe ▸ hSA.word_keeps l z.zero_mem hkl
  have hsw : IsUnitMultiple (z : Set B.K) τw g := hwe ▸ hSA.word_scales l hkl hsl
  have hmp : IsConstantCoeffSection p.τ := p.id0
  have hunit : ∃ d', d' ≠ 0 ∧ IsUnitIn z (coeff d' (C g⁻¹ * p.τ (i f))) := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    obtain ⟨M, c'', c₁, hc'', hc₁, hrel⟩ := exists_subst_expansion_eq_of_isBallPresentation hb hV hI hNormalizedBlowupProperties hPowerSeriesHomExtensionLaws hBallTranslationProperties hset hz (hmb z hz p hp) hy hdy hp₀
    obtain ⟨-, -, -, -, hQ⟩ := exists_hasCoeffsIn_C_inv_mul_eq_mul p.τ hkp hg0 hsp hhz
    rw [← hfg] at hQ
    obtain ⟨x, hx, hxe⟩ := exists_coeff_subst_subst_eq_mul_nonUnitsIn hSA hb hloc c'' c₁ hc'' hc₁ hg0 hQ hcon d hd
    rw [← hrel (i f)] at hxe
    rw [hxe, u.mul g (hcz.1 hgz) x (hcz.1 hx.1)] at hval
    obtain ⟨hvg, hpos⟩ := toFun_le_idealNorm_and_pos hb hV hI hicl hpt hM hlf hset hE hz hg hu hcz
    have hvx : u.v x < 1 := ((hcz.2 x hx.1).2).2 hx.2
    rcases eq_or_lt_of_le (u.nonneg g) with h0 | h0
    · rw [← h0, zero_mul] at hval; linarith
    · have := mul_lt_of_lt_one_right h0 hvx; linarith
  obtain ⟨d', hd', hud⟩ := hunit
  rw [coeff_C_mul] at hud
  have hbz1 : inrDegreeZeroPart (1 : MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) B.K) = 1 := by
    rw [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.inrDegreeZeroPart_one]
  have hone : IsUnitIn z (coeff 0 (1 : MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) B.K)) := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_one]; exact RescaledCoefficients.isUnitIn_one z
  rw [hwe]
  by_cases hU : IsUnitIn z h
  · refine ⟨g, h, 1, 1, hmono, one_mem_monomials_of_mem hmono, hhz, z.one_mem, hasUnitCoeff_of_isUnitIn_coeff_zero ?_, hasUnitCoeff_of_isUnitIn_coeff_zero ?_, ?_⟩
    · rw [coeff_zero_compExpansion hmw hmp]; exact hU
    · rw [coeff_zero_compExpansion hmw hmp]; exact RescaledCoefficients.isUnitIn_one z
    · dsimp only
      have hG1 : MvPowerSeries.C (1 : B.K)⁻¹ * compExpansion τw p.τ (1 * 1) = 1 := by
        rw [inv_one, map_one, one_mul, mul_one, compExpansion_one]
      rw [hG1, hbz1, mul_one, one_mul]
      refine ⟨hasCoeffsIn_C_inv_mul_compExpansion_mul τw p.τ hkw hkp hg0 hsw hsp hhz, RescaledCoefficients.hasCoeffsIn_one, ⟨0, hone⟩, sumInrFinsupp d', ?_⟩
      rw [map_sub, coeff_sumInrFinsupp_inrDegreeZeroPart hd', sub_zero, coeff_C_mul, coeff_sumInrFinsupp_compExpansion hmw, ← hfg]
      exact hud
  · refine ⟨g, h + 1, g, 1, hmono, hmono, z.add_mem hhz z.one_mem, z.one_mem, hasUnitCoeff_of_isUnitIn_coeff_zero ?_,
      hasUnitCoeff_of_isUnitIn_coeff_zero ?_, ?_⟩
    · rw [coeff_zero_compExpansion hmw hmp]; exact isUnitIn_add_one hloc hhz hU
    · rw [coeff_zero_compExpansion hmw hmp]; exact RescaledCoefficients.isUnitIn_one z
    · dsimp only
      obtain ⟨τd, hτd⟩ := hSA.exists_powerSeriesHom_compose τw p.τ
      have hde : compExpansion τw p.τ = τd := funext fun x => (hτd x).symm
      have hG : HasCoeffsIn (z : Set B.K) (MvPowerSeries.C g⁻¹ * τd (g * 1)) := by
        rw [← hde]; exact hasCoeffsIn_C_inv_mul_compExpansion_mul τw p.τ hkw hkp hg0 hsw hsp z.one_mem
      have hG0 : coeff 0 (MvPowerSeries.C g⁻¹ * τd (g * 1)) = 1 := by
        rw [← hde]; exact coeff_zero_C_inv_mul_compExpansion_mul τw p.τ hmw hmp hg0 1
      have hFe : MvPowerSeries.C g⁻¹ * τd (g * (h + 1)) = MvPowerSeries.C g⁻¹ * τd (g * 1) * (τd h + 1) := by
        rw [map_mul, map_mul, map_add, map_one, mul_one, mul_assoc]
      rw [hde, hFe]
      set G := MvPowerSeries.C g⁻¹ * τd (g * 1) with hGdef
      set Y := τd h + 1 with hYdef
      have hbG : HasCoeffsIn (z : Set B.K) (inrDegreeZeroPart G) := DegreeZeroParts.hasCoeffsIn_inrDegreeZeroPart z hG
      have hbG0 : IsUnitIn z (coeff 0 (inrDegreeZeroPart G)) := by rw [coeff_zero_inrDegreeZeroPart, hG0]; exact RescaledCoefficients.isUnitIn_one z
      have hY : HasCoeffsIn (z : Set B.K) Y := by
        rw [hYdef, ← hde]
        exact RescaledCoefficients.hasCoeffsIn_add (hSA.dbl_keeps hkw hkp h hhz) RescaledCoefficients.hasCoeffsIn_one
      have hYY : HasCoeffsIn (z : Set B.K) (Y - inrDegreeZeroPart Y) := fun e => by
        rw [map_sub]; exact z.sub_mem (hY e) (DegreeZeroParts.hasCoeffsIn_inrDegreeZeroPart z hY e)
      have hph : ∃ e, e ≠ 0 ∧ IsUnitIn z (coeff e (p.τ h)) := by
        by_contra hcon
        simp only [not_exists, not_and] at hcon
        obtain ⟨U, hU', -, hUe, -⟩ := exists_hasCoeffsIn_C_inv_mul_eq_mul p.τ hkp hg0 hsp hhz
        have hspan' : spanIn z (nonUnitsIn z) = nonUnitsIn z := hb.nonU_add hloc
        have hN : HasCoeffsIn (nonUnitsIn z) (p.τ h) := by
          intro e
          by_cases he : e = 0
          · subst he; rw [coeff_zero_eq_constantCoeff_apply, hmp]; exact ⟨hhz, hU⟩
          · exact ⟨hkp h hhz e, hcon e he⟩
        have hN' : HasCoeffsIn (spanIn z (nonUnitsIn z)) (p.τ h) := by rw [hspan']; exact hN
        have hN2 := hSA.coefIn_mul hU' hN'
        rw [hspan', ← hUe, ← hfg] at hN2
        have h2 := (hN2 d').2
        rw [coeff_C_mul] at h2
        exact h2 hud
      obtain ⟨e, he, hue⟩ := hph
      have hYu : HasUnitCoeff z (Y - inrDegreeZeroPart Y) := by
        refine ⟨sumInrFinsupp e, ?_⟩
        rw [map_sub, coeff_sumInrFinsupp_inrDegreeZeroPart he, sub_zero, hYdef, map_add, ← hde, coeff_sumInrFinsupp_compExpansion hmw, coeff_one,
          if_neg (sumInrFinsupp_ne_zero he), add_zero]
        exact hue
      refine ⟨RescaledCoefficients.hasCoeffsIn_mul hG hY, hG, ⟨0, hbG0⟩, ?_⟩
      rw [mul_inrDegreeZeroPart_sub_eq_mul_sub]
      exact hasUnitCoeff_mul (RescaledCoefficients.hasCoeffsIn_mul hG hbG) hYY
        (hasUnitCoeff_mul hG hbG ⟨0, by rw [hG0]; exact RescaledCoefficients.isUnitIn_one z⟩ ⟨0, hbG0⟩) hYu

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end AdjoinedPairTranscendental
