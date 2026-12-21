module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ComapRadicalSingleton

@[expose] public section

section LogCoordinateSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SmallBallCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra k K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun q _ => R.mul_mem (hF _) (hG _)

theorem mem_spanIn_singleton {z : Subalgebra k K} {g x : K} : x ∈ spanIn z {g} ↔ ∃ a ∈ z, x = g * a := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩

theorem exists_coeff_mul_eq_mul_of_isLogCoordinateSystem {π : IdealSheaf k K} {y : Subalgebra k K} {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool}
    {τ₀ : PowerSeriesHom k K σ} (hL : IsLogCoordinateSystem π y x ε τ₀) {n₁ u₁ : K} (hn : n₁ ∈ monomials π y) (hu : u₁ ∈ y) (d : σ →₀ ℕ) :
    ∃ r ∈ y, coeff d (τ₀ (n₁ * u₁)) = n₁ * r := by
  obtain ⟨U, hU, -, hτ⟩ := hL.scales n₁ hn
  refine ⟨coeff d (U * τ₀ u₁), hasCoeffsIn_mul hU (hL.keeps u₁ hu) d, ?_⟩
  rw [map_mul, hτ, mul_assoc, coeff_C_mul]
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_coeff_expansion_eq_mul (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') {T : K'} (π : IdealSheaf k K) {y : Subalgebra k K}
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra k K'} (hle : y.map i ≤ z) (hT : T ∈ z)
    {p : LocalPresentation k K'} (hp : IsBallPresentation i π y ![T] T p) {n₁ u₁ : K} (hn : n₁ ∈ monomials π y) (hu : u₁ ∈ y)
    (d : Fin p.N →₀ ℕ) (hd : d ≠ 0) : ∃ a ∈ z, coeff d (p.τ (i (n₁ * u₁))) = i n₁ * T * a := by
  obtain ⟨c, e, hb⟩ := (hBallTranslationProperties.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hL⟩ := (hBallTranslationProperties.pt π y c hPt hπ hne).1
  rw [hBallTranslationProperties.coef i T _ _ τ₀ p e hL.move hL.tr hL.sep hb]
  obtain ⟨r, hr, hrr⟩ := exists_coeff_mul_eq_mul_of_isLogCoordinateSystem hL hn hu (Finsupp.equivMapDomain e d)
  rw [hrr]
  have hdeg : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
  refine ⟨T ^ m * i r, z.mul_mem (z.pow_mem hT m) (hle ⟨r, hr, rfl⟩), ?_⟩
  rw [hm, pow_succ, map_mul]; ring

theorem coeff_subst_mem_of_hasZeroConstantCoeffIn (hBallTranslationProperties : BallTranslationProperties k) {N N' : ℕ} {z : Subalgebra k K'} {c : Fin N → MvPowerSeries (Fin N') K'}
    (hc : HasZeroConstantCoeffIn (z : Set K') c) (S : Submodule z K') {F : MvPowerSeries (Fin N) K'}
    (hF : ∀ d, d ≠ 0 → coeff d F ∈ S) (d' : Fin N' →₀ ℕ) (hd' : d' ≠ 0) : coeff d' (subst c F) ∈ S := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun a => (hc a).2
  have hsplit : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [hsplit, subst_add hs, subst_C, map_add, coeff_C, if_neg hd', zero_add]
  have h1 := hBallTranslationProperties.deg (R := z) c (F - C (constantCoeff F)) hc d'
  unfold spanIn at h1
  have hle : Submodule.span z {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧
      g = coeff d (F - C (constantCoeff F))} ≤ S := by
    rw [Submodule.span_le]
    rintro g ⟨d, -, rfl⟩
    by_cases h0 : d = 0
    · subst h0
      simp [S.zero_mem]
    · rw [map_sub, coeff_C, if_neg h0, sub_zero]
      exact hF d h0
  exact hle h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SmallBallCoefficients

end LogCoordinateSubstitution

section BallPresentationSmallCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace SmallBallCoefficients
section
variable {k : Type u} [Field k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K}
  {V : BirationalSpace k A.K} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isOpenIn_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenIn V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem liesOver_space (h : IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isPoint_and_boundaryIdeal_subset_and_ne_zero (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  have hid : IsCoherentIdeal V A.boundaryIdeal := (hIdealSheafProperties.pull_idl A.F.var (isOpenIn_self h) (liesOver_space h) A.F.idl).1
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self h) hid hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem eq_of_dominates (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (h : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {y R : Subalgebra k A.K} (hy : y ∈ V) (hR : R ∈ V)
    (hdy : Dominates z (y.map i)) (hdR : Dominates z (R.map i)) : R = y := by
  obtain ⟨A1, hA1, hzA1, -⟩ := hVar.pt C.var hz
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hB.pt ⟨A1, hA1, hzA1⟩).1
  have hvar : IsNormalSeparatedVariety (normalizedBlowup A.space s) := (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1
  exact hVar.dom_eq hvar (h.op.1 hR) (h.op.1 hy) (CubePullbackMonomials.isLocal_comap i z hloc)
    (CubePullbackMonomials.dominates_comap i R z hdR) (CubePullbackMonomials.dominates_comap i y z hdy)
end
end SmallBallCoefficients

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballPresentationCoeffSmall_of_ballTranslationProperties (hBallTranslationProperties : BallTranslationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k)
    (hIdealSheafProperties : BirationalSubalgebras.IdealSheafProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k := by
  intro A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn u₁ hu d hd
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hcc, hpp⟩ := hp
  have hRy : R = y := SmallBallCoefficients.eq_of_dominates hB hVar hNormalizedBlowupProperties hset hz hy hR hdom hdR
  subst hRy
  have hTz : T ∈ z := CongruenceModNonUnits.mem_of_isBallLocalization hB hset hz
  obtain ⟨hPt, hπ, hne⟩ := SmallBallCoefficients.isPoint_and_boundaryIdeal_subset_and_ne_zero hset hIdealSheafProperties hR
  let S : Submodule z B.K := Submodule.span z {i n₁ * T}
  have hF : ∀ d', d' ≠ 0 → coeff d' (p''.τ (i (n₁ * u₁))) ∈ S := by
    intro d' hd'
    obtain ⟨a, ha, he⟩ := SmallBallCoefficients.exists_coeff_expansion_eq_mul hBallTranslationProperties i A.boundaryIdeal hPt hπ hne hdom.1 hTz hp'' hn hu d' hd'
    rw [he]
    exact SmallBallCoefficients.mem_spanIn_singleton.2 ⟨a, ha, rfl⟩
  have hmem := SmallBallCoefficients.coeff_subst_mem_of_hasZeroConstantCoeffIn hBallTranslationProperties hcc.1 S hF d hd
  rw [← hpp] at hmem
  exact SmallBallCoefficients.mem_spanIn_singleton.1 hmem

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end BallPresentationSmallCoefficients
