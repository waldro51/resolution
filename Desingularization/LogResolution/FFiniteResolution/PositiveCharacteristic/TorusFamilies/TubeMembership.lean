module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FractionSubalgebraComap
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusPresentationPreservation

@[expose] public section

section BoundaryIdealPrincipal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun a ha => Algebra.subset_adjoin (Or.inl ha)

lemma le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun a ha =>
  Algebra.subset_adjoin (show IsIntegral A a from isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))

lemma mem_of_mem_spec_normalization {A R : Subalgebra k K} (h : R ∈ spec (GlobalPresentations.normalization A)) {f : K} (hf : f ∈ A) : f ∈ R :=
  le_of_mem_spec h (le_normalization A hf)

lemma exists_boundaryIdeal_eq_spanIn_singleton (hI : IdealSheafProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (hpp : BoundaryIdealPrincipal F) {x : Subalgebra k K} (hx : x ∈ F.X) :
    ∃ g, g ∈ x ∧ g ≠ 0 ∧ F.π x = spanIn x {g} := by
  obtain ⟨g, hg⟩ := hpp x hx
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenIn_self F.var) F.idl hx
  have hgπ : g ∈ F.π x := by rw [hg]; exact Submodule.subset_span rfl
  refine ⟨g, hsub hgπ, ?_, hg⟩
  rintro rfl
  have hf : f ∈ F.π x := by rw [hT]; exact Submodule.subset_span hfT
  rw [hg] at hf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
  exact hf0 (by rw [← ha, smul_zero])

lemma div_mem_of_forall_toFun_le (hV : ValuativeCriterion k) {z : Subalgebra k K} (hz : IsPoint z) {c j : K}
    (h : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn z → w.v c ≤ w.v j) : c / j ∈ z := by
  refine (hV.mem hz).mpr fun w hw hc => ?_
  have hm : ∀ x y : K, w.v (x * y) = w.v x * w.v y := fun x y => w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)
  by_cases hj : j = 0
  · rw [hj, div_zero]
    have h0 : w.v 0 = 0 := (w.supp 0 (by rw [hw]; trivial)).mpr (fun h => h.2.1 rfl)
    rw [h0]; exact zero_le_one
  · rw [div_eq_mul_inv, hm]
    have h1 : w.v j * w.v j⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ hj, w.one]
    calc w.v c * w.v j⁻¹ ≤ w.v j * w.v j⁻¹ := mul_le_mul_of_nonneg_right (h w hw hc) (w.nonneg _)
      _ = 1 := h1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_expansion_div (hS : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) (z : Subalgebra k K) {j f : K} (hj : j ≠ 0)
    (hjc : ∀ d, coeff d (τ j) / j ∈ z) (hfc : ∀ d, coeff d (τ f) / j ∈ z) (hτj : constantCoeff (τ j) = j) :
    HasCoeffsIn (z : Set K) (τ (f / j)) := by
  set u : MvPowerSeries σ K := fun d => coeff d (τ j) / j with hu
  set F' : MvPowerSeries σ K := fun d => coeff d (τ f) / j with hF'
  have hτj' : τ j = C j * u := by
    ext d; rw [coeff_C_mul]; change _ = j * (coeff d (τ j) / j); field_simp
  have hτf : τ f = C j * F' := by
    ext d; rw [coeff_C_mul]; change _ = j * (coeff d (τ f) / j); field_simp
  have hu1 : constantCoeff u = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (τ j) / j = 1
    rw [coeff_zero_eq_constantCoeff_apply, hτj, div_self hj]
  have hτ : τ f = τ (f / j) * τ j := by rw [← map_mul, div_mul_cancel₀ f hj]
  have hF'u : F' = τ (f / j) * u := by
    have e : C j * F' = C j * (τ (f / j) * u) := by rw [← hτf, hτ, hτj']; ring
    have hC : C j⁻¹ * C j = (1 : MvPowerSeries σ K) := by rw [← map_mul, inv_mul_cancel₀ hj, map_one]
    calc F' = C j⁻¹ * C j * F' := by rw [hC, one_mul]
      _ = C j⁻¹ * (C j * (τ (f / j) * u)) := by rw [mul_assoc, e]
      _ = _ := by rw [← mul_assoc, hC, one_mul]
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv (R := z) (F := u) (fun d => hjc d)
    (by rw [hu1]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩)
  have : τ (f / j) = F' * u⁻¹ := by rw [hF'u, mul_assoc, hmul, mul_one]
  rw [this]
  exact hasCoeffsIn_mul (fun d => hfc d) hinv

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end BoundaryIdealPrincipal

section BallPresentationCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma hasCoeffsIn_expansion_of_isBallPresentation (hF : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (y : Subalgebra k K) (z : Subalgebra k K') (T : K')
    (p : LocalPresentation k K') (hy : IsPoint y) (hπ : π y ⊆ y) (hπ0 : ∃ f ∈ π y, f ≠ 0) (hp : IsBallPresentation i π y ![T] T p)
    (hyz : y.map i ≤ z) (hT : T ∈ z) :
    (∀ f ∈ y, HasCoeffsIn (z : Set K') (p.τ (i f))) ∧
    ∀ m ∈ monomials π y, ∃ U : MvPowerSeries (Fin p.N) K', HasCoeffsIn (z : Set K') U ∧ constantCoeff U = 1 ∧
      p.τ (i m) = C (i m) * U := by
  obtain ⟨c, e, hb⟩ := (hF.pres_iff i T π y p).mp hp
  obtain ⟨⟨τ₀, hL⟩, -⟩ := hF.pt π y c hy hπ hπ0
  have hcoef := hF.coef i T _ _ τ₀ p e hL.move hL.tr hL.sep hb
  refine ⟨fun f hf d => ?_, fun m hm => ?_⟩
  · rw [hcoef]
    exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.mpr ⟨_, hL.keeps f hf _, rfl⟩))
  · obtain ⟨u, hu, hu1, hτm⟩ := hL.scales m hm
    let U : MvPowerSeries (Fin p.N) K' :=
      fun d => T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u)
    have hUd : ∀ d, coeff d U = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) :=
      fun d => rfl
    refine ⟨U, fun d => ?_, ?_, ?_⟩
    · rw [hUd]
      exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.mpr ⟨_, hu _, rfl⟩))
    · rw [← coeff_zero_eq_constantCoeff_apply]
      rw [hUd, map_zero, pow_zero, one_mul, Finsupp.equivMapDomain_zero,
        coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    · ext d
      rw [coeff_C_mul, hcoef, hτm, coeff_C_mul, map_mul]
      rw [hUd]
      ring

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end BallPresentationCoefficients

section TubeMembership

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k]

lemma one_mem_boundaryIdeal_top (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) : (1 : B.K) ∈ B.F.π ⊤ := by
  have htopB : (⊤ : Subalgebra k B.K) ∈ B.F.X := hVar.top B.F.var
  have htopA : (⊤ : Subalgebra k A.K) ∈ A.F.X := hVar.top A.F.var
  obtain ⟨g, -, hg0, hg⟩ := exists_boundaryIdeal_eq_spanIn_singleton hI A.pp htopA
  rw [hc.π_eq _ htopB]
  have hgmem : i g ∈ {g' | ∃ R ∈ A.F.X, Dominates ⊤ (R.map i) ∧ ∃ f ∈ A.F.π R, g' = i f} := by
    refine ⟨⊤, htopA, ⟨le_top, ?_⟩, g, by rw [hg]; exact Submodule.subset_span rfl, rfl⟩
    rintro f ⟨hf, hfu⟩
    refine ⟨Algebra.mem_top, fun hu => hfu ⟨hf, hu.2.1, ?_⟩⟩
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.mp hf
    exact Subalgebra.mem_map.mpr ⟨a⁻¹, Algebra.mem_top, map_inv₀ i a⟩
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hone : (1 : B.K) = ((⟨(i g)⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k B.K)) • i g) := by
    rw [Subalgebra.smul_def]
    exact (inv_mul_cancel₀ hig).symm
  rw [hone]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hgmem)

lemma mem_tube_of_hasCenter (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (w : SeminormPoint k B.K) (hw : w.R = ⊤)
    (hcz : w.HasCenterOn z) : w ∈ B.F.tube {z} :=
  ⟨by rw [hw]; exact hVar.top B.F.var, by rw [hw]; exact one_mem_boundaryIdeal_top hI hVar A B i v N hc,
    z, Set.mem_singleton z, hcz⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube

end TubeMembership
