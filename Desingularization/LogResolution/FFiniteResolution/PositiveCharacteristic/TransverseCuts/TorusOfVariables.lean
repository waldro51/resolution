module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.GaussLifts
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RenameVariables
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstRename
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLaw
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RenamePresentation

@[expose] public section

section UnitPowerSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem X_mem (S : Subalgebra k K) {σ : Type} (i : σ) : (X i : MvPowerSeries σ K) ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem C_mem_of_mem {S : Subalgebra k K} {σ : Type} {f : K} (hf : f ∈ S) : (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)

noncomputable def prodOneAddXPowPowerSeries (N : ℕ) (M : ℕ) : MvPowerSeries (Fin N) K := ∏ i : Fin N, (1 + X i) ^ M

theorem unitSeries_mem (S : Subalgebra k K) (N M : ℕ) : (prodOneAddXPowPowerSeries N M : MvPowerSeries (Fin N) K) ∈ polynomialSubalgebra S (Fin N) :=
  Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem S i)) _

theorem constantCoeff_unitSeries (N M : ℕ) : constantCoeff (prodOneAddXPowPowerSeries N M : MvPowerSeries (Fin N) K) = 1 := by
  simp [prodOneAddXPowPowerSeries, map_prod]

theorem prod_one_add_X_pow_eq_mul (N : ℕ) (a : Fin N → ℕ) (m : ℕ) (ha : ∀ i, a i ≤ m) :
    (∏ i : Fin N, ((1 : MvPowerSeries (Fin N) K) + X i) ^ m) =
      (∏ i : Fin N, ((1 : MvPowerSeries (Fin N) K) + X i) ^ (m - a i)) * ∏ i : Fin N, ((1 : MvPowerSeries (Fin N) K) + X i) ^ a i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (ha i)]

theorem exists_unitSeries_mul_mem {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (h : IsTorusPresentation G tor) {S : Subalgebra k K}
    (hS : G.IsGradedSubalgebra S) {f : K} (hf : f ∈ S) : ∃ M : ℕ, ∀ n : ℕ, prodOneAddXPowPowerSeries tor.N (M + n) * tor.τ f ∈ polynomialSubalgebra S (Fin tor.N) := by
  obtain ⟨-, -, hN, hτ⟩ := h
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS (by simpa using hf)
  refine Submodule.iSup_induction _ (motive := fun x => ∃ M : ℕ, ∀ n : ℕ,
    prodOneAddXPowPowerSeries tor.N (M + n) * tor.τ x ∈ polynomialSubalgebra S (Fin tor.N)) hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨hxl, hxS⟩ := Submodule.mem_inf.1 hx
    have hxS' : x ∈ S := by simpa using hxS
    let a : Fin tor.N → ℕ := fun i => (-l (Fin.cast hN i)).toNat
    let b : Fin tor.N → ℕ := fun i => (l (Fin.cast hN i)).toNat
    refine ⟨∑ i, a i, fun n => ?_⟩
    have hle : ∀ i, a i ≤ ∑ i, a i + n := fun i =>
      le_trans (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_right _ _)
    have e := hτ l x hxl
    rw [prodOneAddXPowPowerSeries, prod_one_add_X_pow_eq_mul tor.N a _ hle, mul_assoc, mul_comm _ (tor.τ x), e]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ (C_mem_of_mem hxS') ?_)
    · exact Subalgebra.prod_mem _ fun i _ =>
        Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem S i)) _
    · exact Subalgebra.prod_mem _ fun i _ =>
        Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem S i)) _
  · exact ⟨0, fun n => by rw [map_zero, mul_zero]; exact Subalgebra.zero_mem _⟩
  · rintro x y ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ + M₂, fun n => ?_⟩
    rw [map_add, mul_add]
    have e₁ : M₁ + M₂ + n = M₁ + (M₂ + n) := by omega
    have e₂ : M₁ + M₂ + n = M₂ + (M₁ + n) := by omega
    refine Subalgebra.add_mem _ ?_ ?_
    · rw [e₁]; exact h₁ _
    · rw [e₂]; exact h₂ _

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct

end UnitPowerSeries

section TorusPresentation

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

end TorusPresentation

section ExpansionHomomorphisms

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def compExpansionHom (hA : PowerSeriesMapProperties k) {σ σ' : Type} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ') : PowerSeriesHom k K (σ ⊕ σ') :=
  Classical.choose (hA.exists_powerSeriesHom_compose τ₁ τ₂)

theorem mkHom_apply (hA : PowerSeriesMapProperties k) {σ σ' : Type} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ') (f : K) :
    compExpansionHom hA τ₁ τ₂ f = compExpansion τ₁ τ₂ f := Classical.choose_spec (hA.exists_powerSeriesHom_compose τ₁ τ₂) f

def unitSumFinEquivFinSucc (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm Unit (Fin n)).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)

theorem finSuccSum_inr (n : ℕ) (b : Fin n) : unitSumFinEquivFinSucc n (Sum.inr b) = b.succ := by simp [unitSumFinEquivFinSucc]

noncomputable def iteratedCompExpansionHom (hA : PowerSeriesMapProperties k) : (n : ℕ) → (Fin n → PowerSeriesHom k K Unit) → PowerSeriesHom k K (Fin n)
  | 0, _ => Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.constantAlgHom k K (Fin 0)
  | n + 1, T => Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars (unitSumFinEquivFinSucc n) (compExpansionHom hA (T 0) (iteratedCompExpansionHom hA n fun b => T b.succ))

theorem productHom_zero (hA : PowerSeriesMapProperties k) (T : Fin 0 → PowerSeriesHom k K Unit) (f : K) : iteratedCompExpansionHom hA 0 T f = C f :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.apply_eq_C f

theorem productHom_succ (hA : PowerSeriesMapProperties k) (n : ℕ) (T : Fin (n + 1) → PowerSeriesHom k K Unit) (f : K) :
    iteratedCompExpansionHom hA (n + 1) T f = rename (unitSumFinEquivFinSucc n) (compExpansion (T 0) (iteratedCompExpansionHom hA n fun b => T b.succ) f) := by
  rw [iteratedCompExpansionHom, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars_apply, mkHom_apply]

theorem productHom_mapsTo (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit),
    (∀ b, Preserves (T b) (R : Set K)) → Preserves (iteratedCompExpansionHom hA n T) (R : Set K)
  | 0, T, _ => by
    intro f hf d
    rw [productHom_zero, coeff_C]
    split_ifs
    · exact hf
    · exact R.zero_mem
  | n + 1, T, hT => by
    intro f hf d
    rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.preserves_compExpansion (hT 0) (productHom_mapsTo hA n _ fun b => hT b.succ) f hf _

theorem isUnitMultiple_productHom (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} {x : K} : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit),
    (∀ b, Preserves (T b) (R : Set K)) → (∀ b, IsUnitMultiple (R : Set K) (T b) x) → IsUnitMultiple (R : Set K) (iteratedCompExpansionHom hA n T) x
  | 0, T, _, _ => by
    refine ⟨1, fun d => ?_, by simp, by rw [productHom_zero, mul_one]⟩
    rw [coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | n + 1, T, hT, hS => by
    obtain ⟨u, hu, hu1, he⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.isUnitMultiple_compExpansion (T 0) (iteratedCompExpansionHom hA n fun b => T b.succ) (hT 0) (hS 0)
      (isUnitMultiple_productHom hA n _ (fun b => hT b.succ) fun b => hS b.succ)
    refine ⟨rename (unitSumFinEquivFinSucc n) u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]; exact hu _
    · rw [constantCoeff_rename]; exact hu1
    · rw [productHom_succ, he, map_mul, rename_C]

theorem productHom_eq_C_of_forall_eq_C (hA : PowerSeriesMapProperties k) : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit) (g : K),
    (∀ b, T b g = C g) → iteratedCompExpansionHom hA n T g = C g
  | 0, T, g, _ => productHom_zero hA T g
  | n + 1, T, g, h => by
    rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_eq_C (T 0) _ g (productHom_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ), h 0,
      rename_C, rename_C]

theorem apply_mul_eq_C_of_eq_zero_or_one {σ : Type} (τ : PowerSeriesHom k K σ) {g : K} (hg : τ g = C g) {c : K} (hc : c = 0 ∨ c = 1) :
    τ (g * c) = C (g * c) := by
  rcases hc with rfl | rfl
  · simp
  · rw [mul_one, hg]

theorem apply_coeff_C_mul_one_add_X_eq_C {σ σ' : Type} (τ : PowerSeriesHom k K σ) {g : K} (hg : τ g = C g) (j : σ') (e : σ' →₀ ℕ) :
    τ (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) = C (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) := by
  classical
  rw [coeff_C_mul, map_add, mul_add, map_add, map_add, apply_mul_eq_C_of_eq_zero_or_one τ hg, apply_mul_eq_C_of_eq_zero_or_one τ hg]
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp

theorem productHom_eq_C_mul_one_add_X (hA : PowerSeriesMapProperties k) : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit) (g : K) (b₀ : Fin n),
    T b₀ g = C g * (1 + X ()) → (∀ b, b ≠ b₀ → T b g = C g) → iteratedCompExpansionHom hA n T g = C g * (1 + X b₀)
  | 0, _, _, b₀, _, _ => b₀.elim0
  | n + 1, T, g, b₀, h₀, h => by
    induction b₀ using Fin.cases with
    | zero =>
      rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_eq_C (T 0) _ g
        (productHom_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ (Fin.succ_ne_zero b)), h₀]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rfl
    | succ b' =>
      have hT0 : T 0 g = C g := h 0 (Fin.succ_ne_zero b').symm
      have hIH := productHom_eq_C_mul_one_add_X hA n (fun b => T b.succ) g b' h₀ fun b hb => h b.succ fun hb' => hb (Fin.succ_injective _ hb')
      rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_forall_coeff_eq_C (T 0) _ g (fun e => by rw [hIH]; exact apply_coeff_C_mul_one_add_X_eq_C (T 0) hT0 b' e), hIH]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rw [Function.Embedding.inr_apply, finSuccSum_inr]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct

end ExpansionHomomorphisms

section CubeVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

def cubeVariablesEquiv {na nb ja jb s : ℕ} {ι : Type} (hA : na = ja) (hB : nb = jb) (σ : Fin jb ≃ Fin ja ⊕ ι) (e : Fin s ≃ ι) :
    Fin na ⊕ Fin s ≃ Fin nb :=
  (Equiv.sumCongr (finCongr hA) e).trans (σ.symm.trans (finCongr hB.symm))

theorem prod_one_add_X_pow_eq_mul_cubeVariablesEquiv {K : Type u} [CommRing K] {na nb ja jb s : ℕ} {ι : Type} (hA : na = ja) (hB : nb = jb)
    (σ : Fin jb ≃ Fin ja ⊕ ι) (e : Fin s ≃ ι) (F : ℤ → ℕ) (l : Fin ja → ℤ) (m : ι → ℤ) :
    (∏ c : Fin nb, ((1 : MvPowerSeries (Fin nb) K) + X c) ^ F (Sum.elim l m (σ (Fin.cast hB c)))) =
      (∏ a : Fin na, ((1 : MvPowerSeries (Fin nb) K) + X (cubeVariablesEquiv hA hB σ e (Sum.inl a))) ^ F (l (Fin.cast hA a))) *
      ∏ b : Fin s, ((1 : MvPowerSeries (Fin nb) K) + X (cubeVariablesEquiv hA hB σ e (Sum.inr b))) ^ F (m (e b)) := by
  rw [← Fintype.prod_equiv (cubeVariablesEquiv hA hB σ e) (fun t => ((1 : MvPowerSeries (Fin nb) K) + X (cubeVariablesEquiv hA hB σ e t)) ^
    F (Sum.elim l m (σ (Fin.cast hB (cubeVariablesEquiv hA hB σ e t))))) _ (fun t => rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp [cubeVariablesEquiv]
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp [cubeVariablesEquiv]

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem adjoin_image_homogeneous_union_range_eq_top {j : ℕ} (G : TorusGrading k K j) (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    IntermediateField.adjoin k ((i '' ⋃ l, (G.pc l : Set K)) ∪ Set.range v) = ⊤ := by
  rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  have hsum : ∀ a ∈ ⨆ l, G.pc l, i a ∈ IntermediateField.adjoin k ((i '' ⋃ l, (G.pc l : Set K)) ∪ Set.range v) := by
    intro a ha
    refine Submodule.iSup_induction _ (motive := fun a => i a ∈ IntermediateField.adjoin k
      ((i '' ⋃ l, (G.pc l : Set K)) ∪ Set.range v)) ha ?_ ?_ ?_
    · intro l x hx
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, Set.mem_iUnion.2 ⟨l, hx⟩, rfl⟩)
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
  · obtain ⟨a, ha, c, hc, -, rfl⟩ := G.frac y
    rw [map_div₀]
    exact div_mem (hsum a ha) (hsum c hc)
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct

end CubeVariables

section CubeExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k : Type u} [Field k]

theorem prod_one_add_X_pow_ne_zero {L : Type u} [Field L] {n m : ℕ} (g : Fin m → Fin n) (a : Fin m → ℕ) :
    (∏ c : Fin m, ((1 : MvPowerSeries (Fin n) L) + X (g c)) ^ a c) ≠ 0 := by
  intro h
  have h1 := congrArg (constantCoeff (R := L) (σ := Fin n)) h
  simp [map_prod] at h1

theorem exists_equiv_expansion_eq_compExpansion_of_isCube (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (s : ℕ) (e : Fin s ≃ ι) (hc : IsCube A B i v N)
    (τ₁ : PowerSeriesHom k B.K (Fin A.c.tor.N)) (hE1 : IsExtensionFixing i (fun a => v (e a)) A.c.tor.τ τ₁)
    (T : Fin s → PowerSeriesHom k B.K Unit) (hT : ∀ b, IsTorusOfVariable i (fun a => v (e a)) b (T b)) :
    ∃ E : Fin A.c.tor.N ⊕ Fin s ≃ Fin B.c.tor.N, ∀ f, B.c.tor.τ f = rename E (compExpansion τ₁ (iteratedCompExpansionHom hSA s T) f) := by
  classical
  obtain ⟨-, -, hA, hAτ⟩ := A.c.isTor
  obtain ⟨-, -, hB, hBτ⟩ := B.c.isTor
  obtain ⟨σ, hwt⟩ := hc.wt
  refine ⟨cubeVariablesEquiv hA hB σ e, ?_⟩
  have hΘ : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars (cubeVariablesEquiv hA hB σ e) (compExpansionHom hSA τ₁ (iteratedCompExpansionHom hSA s T)) f =
      rename (cubeVariablesEquiv hA hB σ e) (compExpansion τ₁ (iteratedCompExpansionHom hSA s T) f) := fun f => by
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars_apply, mkHom_apply]
  suffices hsuff : B.c.tor.τ = Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars (cubeVariablesEquiv hA hB σ e) (compExpansionHom hSA τ₁ (iteratedCompExpansionHom hSA s T)) by
    intro f; rw [hsuff, hΘ]
  have : IsDomain (MvPowerSeries (Fin B.c.tor.N) B.K) := NoZeroDivisors.to_isDomain _
  have hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun a => v (e a))) = ⊤ := by
    rw [show Set.range (fun a => v (e a)) = Set.range v from e.surjective.range_comp v]; exact hc.gen
  refine hPowerSeriesHomExtensionLaws.algHom_ext_of_range_algebraMap_subset _ _ _ (adjoin_image_homogeneous_union_range_eq_top A.F.G i _ hgen) ?_ (fun c => Or.inl ⟨algebraMap k _ c,
    Set.mem_iUnion.2 ⟨0, by rw [Algebra.algebraMap_eq_smul_one]; exact (A.F.G.pc 0).smul_mem c A.F.G.one⟩,
      i.commutes c⟩)
  rintro _ (⟨y, hy, rfl⟩ | ⟨b, rfl⟩)
  · obtain ⟨l, hyl⟩ := Set.mem_iUnion.1 hy
    rw [hΘ]
    have h2 : iteratedCompExpansionHom hSA s T (i y) = C (i y) := productHom_eq_C_of_forall_eq_C hSA s T (i y) fun b => (hT b).1 y
    have h1 : τ₁ (i y) = MvPowerSeries.map (i : A.K →+* B.K) (A.c.tor.τ y) := by
      ext d; rw [hE1.1, coeff_map]; rfl
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_eq_C τ₁ _ _ h2, h1]
    have hw : i y ∈ B.F.G.pc (fun c => Sum.elim l (0 : ι → ℤ) (σ c)) := by
      have := hwt l 0 y hyl; simpa using this
    have eB := hBτ _ (i y) hw
    have eA := congrArg (fun F => rename (cubeVariablesEquiv hA hB σ e)
      (rename (Function.Embedding.inl : Fin A.c.tor.N ↪ Fin A.c.tor.N ⊕ Fin s)
        (MvPowerSeries.map (i : A.K →+* B.K) F)))
      (hAτ l y hyl)
    simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, rename_X, rename_C,
      Function.Embedding.inl_apply] at eA
    have p1 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => (-z).toNat) l 0
    have p2 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => z.toNat) l 0
    simp only [Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, mul_one] at p1 p2
    rw [p1, p2] at eB
    exact mul_right_cancel₀ (prod_one_add_X_pow_ne_zero _ _) (eB.trans eA.symm)
  · show B.c.tor.τ (v (e b)) = _
    rw [hΘ]
    have h2 : iteratedCompExpansionHom hSA s T (v (e b)) = C (v (e b)) * (1 + X b) := by
      refine productHom_eq_C_mul_one_add_X hSA s T _ b ?_ fun b' hb' => ?_
      · have := (hT b).2 b; simpa using this
      · have := (hT b').2 b; rwa [if_neg (fun h => hb' h.symm)] at this
    have h1 : τ₁ (v (e b)) = C (v (e b)) := hE1.2 b
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_forall_coeff_eq_C τ₁ _ _ (fun d => by rw [h2]; exact apply_coeff_C_mul_one_add_X_eq_C τ₁ h1 b d), h2]
    simp only [map_mul, map_add, map_one, rename_C, rename_X, Function.Embedding.inr_apply]
    have hprod : (∏ a, v a ^ ((Pi.single (e b) (1 : ℤ) : ι → ℤ) a : ℤ)) = v (e b) := by
      rw [Finset.prod_eq_single (e b) (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zpow_zero]) (by simp)]
      simp
    have hw : v (e b) ∈ B.F.G.pc
        (fun c => Sum.elim (0 : Fin A.j → ℤ) (Pi.single (e b) (1 : ℤ)) (σ c)) := by
      have := hwt 0 (Pi.single (e b) (1 : ℤ)) 1 A.F.G.one
      rwa [map_one, one_mul, hprod] at this
    have eB := hBτ _ _ hw
    have hm : ∀ b', (Pi.single (e b) (1 : ℤ) : ι → ℤ) (e b') = if b' = b then 1 else 0 := by
      intro b'
      by_cases h : b' = b
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne (fun h' => h (e.injective h'))]
    have p1 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => (-z).toNat) 0 (Pi.single (e b) (1 : ℤ))
    have p2 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => z.toNat) 0 (Pi.single (e b) (1 : ℤ))
    simp only [Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, one_mul,
      hm] at p1 p2
    rw [p1, p2] at eB
    have q1 : (∏ b' : Fin s, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) +
        X (cubeVariablesEquiv hA hB σ e (Sum.inr b'))) ^ (-(if b' = b then (1 : ℤ) else 0)).toNat) = 1 :=
      Finset.prod_eq_one fun b' _ => by split_ifs <;> simp
    have q2 : (∏ b' : Fin s, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) +
        X (cubeVariablesEquiv hA hB σ e (Sum.inr b'))) ^ (if b' = b then (1 : ℤ) else 0).toNat) =
        1 + X (cubeVariablesEquiv hA hB σ e (Sum.inr b)) := by
      rw [Finset.prod_eq_single b (fun b' _ hb' => by rw [if_neg hb']; simp) (by simp)]
      simp
    rw [q1, q2, mul_one] at eB
    exact eB

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct

end CubeExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
universe u

theorem torusCarriedAndCubeTorusOfVariables {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hT : TorusPresentationProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) : TorusCarriedAndCubeTorusOfVariables k := by
  refine ⟨of_isTorusPresentation_of_isLocalSubalgebra hT, ?_⟩
  intro A B i ι _ v N s e η' C' hc hK
  have hV : IsPureTranscendentalBy i (fun a => v (e a)) := by
    refine ⟨hc.indep.comp e e.injective, ?_⟩
    rw [show Set.range (fun a => v (e a)) = Set.range v from e.surjective.range_comp v]
    exact hc.gen
  obtain ⟨τ₁, -, hE1⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties.exists_isExtensionFixing_and_localPresentation hSA hPowerSeriesHomExt hV).1 A.c.tor.τ A.c.tor.id0
  have hk1 : C'.PreservesRingAndMonomials τ₁ := hK.1 A.c.tor (List.mem_singleton_self _) τ₁ hE1
  choose T hT using fun b => Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations.exists_isTorusOfVariable hPowerSeriesHomExt hV b
  have hkT : ∀ b, C'.PreservesRingAndMonomials (T b) := fun b => hK.2 b (T b) (hT b)
  obtain ⟨E, hE⟩ := exists_equiv_expansion_eq_compExpansion_of_isCube hSA hPowerSeriesHomExt A B i ι v N s e hc τ₁ hE1 T hT
  refine ⟨fun f hf d => ?_, fun l => ?_⟩
  · rw [hE, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.preserves_compExpansion hk1.1 (productHom_mapsTo hSA s T fun b => (hkT b).1) f hf _
  · obtain ⟨u, hu, hu1, he⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.isUnitMultiple_compExpansion τ₁ (iteratedCompExpansionHom hSA s T) hk1.1 (hk1.2 l)
      (isUnitMultiple_productHom hSA s T (fun b => (hkT b).1) fun b => (hkT b).2 l)
    refine ⟨rename E u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]
      exact hu _
    · rw [constantCoeff_rename]
      exact hu1
    · rw [hE, he, map_mul, rename_C]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
