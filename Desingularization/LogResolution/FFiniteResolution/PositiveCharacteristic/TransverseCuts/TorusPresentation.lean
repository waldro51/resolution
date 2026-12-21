module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.UnitPowerSeries
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets

@[expose] public section

section TorusPresentationPBasis

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mvPolynomial_of_mem_polynomialSubalgebra {S : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra S σ) :
    ∃ P : MvPolynomial σ K, (∀ d, P.coeff d ∈ S) ∧ (P : MvPowerSeries σ K) = F := by
  classical
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨MvPolynomial.C f, fun d => ?_, MvPolynomial.coe_C f⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hf
      · exact S.zero_mem
    · refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.coe_X i⟩
      rw [MvPolynomial.coeff_X']
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap k K c), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]
      split_ifs
      · exact S.algebraMap_mem c
      · exact S.zero_mem
    · rw [MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P + Q, fun d => ?_, MvPolynomial.coe_add P Q⟩
    rw [MvPolynomial.coeff_add]
    exact S.add_mem (hP d) (hQ d)
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, MvPolynomial.coe_mul P Q⟩
    rw [MvPolynomial.coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => S.mul_mem (hP _) (hQ _)

noncomputable def prodOneAddXPowPolynomial {N : ℕ} (a : Fin N → ℕ) : MvPolynomial (Fin N) K := ∏ i, (1 + MvPolynomial.X i) ^ a i

theorem coe_prodOneAddXPowPolynomial {N : ℕ} (a : Fin N → ℕ) :
    ((prodOneAddXPowPolynomial a : MvPolynomial (Fin N) K) : MvPowerSeries (Fin N) K) = ∏ i, (1 + X i) ^ a i := by
  show MvPolynomial.coeToMvPowerSeries.ringHom (∏ i, (1 + MvPolynomial.X i) ^ a i) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_add, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

theorem coeff_zero_prodOneAddXPowPolynomial {N : ℕ} (a : Fin N → ℕ) : (prodOneAddXPowPolynomial a : MvPolynomial (Fin N) K).coeff 0 = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, prodOneAddXPowPolynomial, map_prod]
  simp

theorem isRationalModulo_expansion_of_mem_component {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (h : IsTorusPresentation G tor) {l : Fin j → ℤ} {f : K}
    (hf : f ∈ G.pc l) : IsRationalModulo (Set.univ : Set K) 0 (tor.τ f) := by
  obtain ⟨-, -, hN, hτ⟩ := h
  have e := hτ l f hf
  refine ⟨prodOneAddXPowPolynomial (fun i => (-l (Fin.cast hN i)).toNat), MvPolynomial.C f * prodOneAddXPowPolynomial (fun i => (l (Fin.cast hN i)).toNat),
    0, fun _ => trivial, fun _ => trivial, coeff_zero_prodOneAddXPowPolynomial _, fun _ => trivial, ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, coe_prodOneAddXPowPolynomial, coe_prodOneAddXPowPolynomial, map_zero, zero_mul, sub_eq_zero, mul_comm]
  exact e

theorem isPGenerating_top_of_union_component (hp : 1 < ringExpChar K) {j : ℕ} (G : TorusGrading k K j) :
    IsPGenerating (⊤ : Subalgebra k K) {f | ∃ l, f ∈ G.pc l} := by
  refine ⟨hp, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
  have hsum : ∀ a ∈ ⨆ l, G.pc l, a ∈ powExpCharClosure (⊤ : Subalgebra k K) {f | ∃ l, f ∈ G.pc l} := by
    intro a ha
    refine Submodule.iSup_induction _ (motive := fun x => x ∈ powExpCharClosure (⊤ : Subalgebra k K) {f | ∃ l, f ∈ G.pc l}) ha
      (fun l x hx => mem_powExpCharClosure_of_mem ⟨l, hx⟩) (zero_mem _) (fun x y hx hy => add_mem hx hy)
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac f
  rw [div_eq_mul_inv]
  exact mul_mem (hsum a ha) (inv_mem_powExpCharClosure hp (hsum b hb) Algebra.mem_top)

theorem movesPBasisRationally_of_isTorusPresentation (hp : 1 < ringExpChar K) {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (h : IsTorusPresentation G tor) :
    MovesPBasisRationally k tor.τ :=
  ⟨_, isPGenerating_top_of_union_component hp G, fun f ⟨_, hf⟩ => isRationalModulo_expansion_of_mem_component h hf⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct

end TorusPresentationPBasis

section TorusPresentation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
universe u

theorem of_isTorusPresentation_of_isLocalSubalgebra {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hT : TorusPresentationProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading k K j) (tor : LocalPresentation k K) (S R : Subalgebra k K),
    IsTorusPresentation G tor → G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S tor.τ := by
  intro K _ _ j G tor S R h hS hSR _
  have hloc : IsLocalizationOf S S := ⟨le_rfl, fun x hx => ⟨x, hx, 1, S.one_mem, isUnitIn_one S, (div_one x).symm⟩⟩
  have hkeep : Preserves tor.τ S := hT.keeps h hS hloc
  have hp : 1 < ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  refine ⟨hSR, hkeep, ⟨0, S.zero_mem, ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩, fun f hf n => ?_, fun c => ?_⟩,
    movesPBasisRationally_of_isTorusPresentation hp h⟩
  · cases n with
    | zero =>
      refine ⟨1, 0, tor.τ f, fun d => ?_, fun d => ?_, MvPolynomial.coeff_zero_one, hkeep f hf, ?_⟩
      · rw [MvPolynomial.coeff_one]; split_ifs
        · exact S.one_mem
        · exact S.zero_mem
      · rw [MvPolynomial.coeff_zero]; exact S.zero_mem
      · simp only [pow_zero, map_one, MvPolynomial.coe_one, MvPolynomial.coe_zero, one_mul, sub_zero]
    | succ n =>
      obtain ⟨M, hM⟩ := exists_unitSeries_mul_mem h hS hf
      obtain ⟨Q, hQ, hQe⟩ := exists_mvPolynomial_of_mem_polynomialSubalgebra (hM 0)
      obtain ⟨U, hU, hUe⟩ := exists_mvPolynomial_of_mem_polynomialSubalgebra (unitSeries_mem S tor.N (M + 0))
      refine ⟨U, Q, 0, hU, hQ, ?_, fun d => by rw [map_zero]; exact S.zero_mem, ?_⟩
      · rw [← MvPolynomial.coeff_coe, hUe, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_unitSeries]
      · rw [hUe, hQe, sub_self, mul_zero]
  · refine ⟨0, fun d => by rw [map_zero]; exact S.zero_mem, ?_⟩
    rw [mul_zero, sub_eq_zero]
    have hc : algebraMap k K c ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
    have e := h.2.2.choose_spec 0 _ hc
    simpa using e

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end TorusPresentation
