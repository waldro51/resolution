import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

section EmbDomainRename

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem mapCoeffs_eq_map (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) :
    mapCoeffs i F = MvPowerSeries.map (i : K →+* K') F := by
  ext d
  rw [coeff_mapCoeffs, coeff_map]
  rfl

theorem mapCoeffs_X (i : K →ₐ[k] K') {σ : Type} (s : σ) : mapCoeffs i (X s : MvPowerSeries σ K) = X s := by
  rw [mapCoeffs_eq_map, map_X]

theorem coeff_compExpansion {L : Type u} [Field L] {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    coeff d (compExpansion τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) := rfl
end

theorem coeff_rename_eq_zero_of_not_exists_embDomain {R : Type*} [CommSemiring R] {α β : Type} (E : α ↪ β) (F : MvPowerSeries α R)
    (d : β →₀ ℕ) (h : ¬ ∃ d₀, d = Finsupp.embDomain E d₀) : coeff d (rename E F) = 0 := by
  apply coeff_rename_eq_zero
  rintro ⟨d₀, hd₀⟩
  exact h ⟨d₀, by rw [Finsupp.embDomain_eq_mapDomain]; exact hd₀.symm⟩

theorem sumFinsuppEquivProdFinsupp_embDomain_sumMap {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ↪ β₁) (e₂ : α₂ ↪ β₂) (d₀ : (α₁ ⊕ α₂) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.embDomain (e₁.sumMap e₂) d₀) =
      (Finsupp.embDomain e₁ (Finsupp.sumFinsuppEquivProdFinsupp d₀).1,
        Finsupp.embDomain e₂ (Finsupp.sumFinsuppEquivProdFinsupp d₀).2) := by
  refine Prod.ext ?_ ?_
  · ext s
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    by_cases hs : ∃ a, e₁ a = s
    · obtain ⟨a, rfl⟩ := hs
      show Finsupp.embDomain (e₁.sumMap e₂) d₀ ((e₁.sumMap e₂) (Sum.inl a)) = _
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]; rfl
    · rw [Finsupp.embDomain_of_notMem_range, Finsupp.embDomain_of_notMem_range]
      · exact fun ⟨a, ha⟩ => hs ⟨a, ha⟩
      · rintro ⟨x, hx⟩
        cases x with
        | inl a => exact hs ⟨a, Sum.inl.inj hx⟩
        | inr a => cases hx
  · ext s
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    by_cases hs : ∃ a, e₂ a = s
    · obtain ⟨a, rfl⟩ := hs
      show Finsupp.embDomain (e₁.sumMap e₂) d₀ ((e₁.sumMap e₂) (Sum.inr a)) = _
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]; rfl
    · rw [Finsupp.embDomain_of_notMem_range, Finsupp.embDomain_of_notMem_range]
      · exact fun ⟨a, ha⟩ => hs ⟨a, ha⟩
      · rintro ⟨x, hx⟩
        cases x with
        | inl a => cases hx
        | inr a => exact hs ⟨a, Sum.inr.inj hx⟩

theorem eq_embDomain_sumMap {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ↪ β₁) (e₂ : α₂ ↪ β₂) (d : (β₁ ⊕ β₂) →₀ ℕ)
    (d₁ : α₁ →₀ ℕ) (d₂ : α₂ →₀ ℕ) (h₁ : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = Finsupp.embDomain e₁ d₁)
    (h₂ : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.embDomain e₂ d₂) :
    d = Finsupp.embDomain (e₁.sumMap e₂) (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)) := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  rw [sumFinsuppEquivProdFinsupp_embDomain_sumMap, Equiv.apply_symm_apply]
  exact Prod.ext h₁ h₂

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem compExpansion_map_eq_rename_mapCoeffs (i : K →ₐ[k] K') {σ₁ σ₂ σ₁' σ₂' : Type} (e₁ : σ₁ ↪ σ₁') (e₂ : σ₂ ↪ σ₂')
    (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (τ₁' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁' K')
    (τ₂' : K' → MvPowerSeries σ₂' K')
    (h₁ : ∀ x, τ₁' (i x) = rename e₁ (mapCoeffs i (τ₁ x))) (h₂ : ∀ x, τ₂' (i x) = rename e₂ (mapCoeffs i (τ₂ x)))
    (x : K) : compExpansion τ₁' τ₂' (i x) = rename (e₁.sumMap e₂) (mapCoeffs i (compExpansion τ₁ τ₂ x)) := by
  ext d
  rw [coeff_compExpansion, h₂]
  by_cases hd₂ : ∃ d₂, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.embDomain e₂ d₂
  · obtain ⟨d₂, hd₂⟩ := hd₂
    rw [hd₂, coeff_embDomain_rename, coeff_mapCoeffs, h₁]
    by_cases hd₁ : ∃ d₁, (Finsupp.sumFinsuppEquivProdFinsupp d).1 = Finsupp.embDomain e₁ d₁
    · obtain ⟨d₁, hd₁⟩ := hd₁
      rw [hd₁, coeff_embDomain_rename, coeff_mapCoeffs, eq_embDomain_sumMap e₁ e₂ d d₁ d₂ hd₁ hd₂,
        coeff_embDomain_rename, coeff_mapCoeffs, coeff_compExpansion, Equiv.apply_symm_apply]
    · rw [coeff_rename_eq_zero_of_not_exists_embDomain e₁ _ _ hd₁, coeff_rename_eq_zero_of_not_exists_embDomain]
      rintro ⟨d₀, rfl⟩
      exact hd₁ ⟨_, by rw [sumFinsuppEquivProdFinsupp_embDomain_sumMap]⟩
  · rw [coeff_rename_eq_zero_of_not_exists_embDomain e₂ _ _ hd₂, map_zero, coeff_zero, coeff_rename_eq_zero_of_not_exists_embDomain]
    rintro ⟨d₀, rfl⟩
    exact hd₂ ⟨_, by rw [sumFinsuppEquivProdFinsupp_embDomain_sumMap]⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced

end EmbDomainRename

section TorusVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def cubeTorusVarEquiv {ι : Type} {j j' n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (hN' : n' = j') : Fin n' ≃ Fin j ⊕ ι :=
  (finCongr hN').trans σ

def baseVarEmbedding {ι : Type} {j j' n n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (hN : n = j) (hN' : n' = j') : Fin n ↪ Fin n' :=
  ⟨fun b => (cubeTorusVarEquiv σ hN').symm (Sum.inl (finCongr hN b)),
    (cubeTorusVarEquiv σ hN').symm.injective.comp (Sum.inl_injective.comp (finCongr hN).injective)⟩

theorem baseVarEmbedding_apply {ι : Type} {j j' n n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (hN : n = j) (hN' : n' = j') (b : Fin n) :
    baseVarEmbedding σ hN hN' b = (cubeTorusVarEquiv σ hN').symm (Sum.inl (finCongr hN b)) := rfl

theorem prod_one_add_X_pow_cast_eq_mul {R : Type*} [CommRing R] {ι : Type} [Fintype ι] {j j' n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)
    (hN' : n' = j') (H : Fin j ⊕ ι → ℕ) :
    ∏ b : Fin n', (1 + X b : MvPowerSeries (Fin n') R) ^ H (σ (Fin.cast hN' b)) =
      (∏ m : Fin j, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inl m))) ^ H (Sum.inl m)) *
        ∏ a : ι, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) ^ H (Sum.inr a) := by
  rw [← Fintype.prod_sum_type (fun s => (1 + X ((cubeTorusVarEquiv σ hN').symm s) : MvPowerSeries (Fin n') R) ^ H s)]
  refine Fintype.prod_equiv (cubeTorusVarEquiv σ hN') _ _ (fun b => ?_)
  rw [Equiv.symm_apply_apply]
  rfl

theorem rename_baseVarEmbedding_prod_one_add_X_pow {R : Type*} [CommRing R] {ι : Type} {j j' n n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)
    (hN : n = j) (hN' : n' = j') (F : Fin j → ℕ) :
    rename (baseVarEmbedding σ hN hN') (∏ b : Fin n, (1 + X b : MvPowerSeries (Fin n) R) ^ F (Fin.cast hN b)) =
      ∏ m : Fin j, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inl m))) ^ F m := by
  rw [map_prod]
  refine Fintype.prod_equiv (finCongr hN) _ _ (fun b => ?_)
  rw [map_pow, map_add, map_one, rename_X, baseVarEmbedding_apply]
  rfl

theorem map_prod_one_add_X_pow {σ : Type} [Fintype σ] (i : K →ₐ[k] K') (F : σ → ℕ) :
    MvPowerSeries.map (i : K →+* K') (∏ b, (1 + X b : MvPowerSeries σ K) ^ F b) = ∏ b, (1 + X b) ^ F b := by
  simp [map_prod, map_pow, map_add, map_one, map_X]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced

end TorusVariables

section ComponentExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem prod_one_add_X_comp_pow_ne_zero {L : Type u} [Field L] {σ τ : Type} [Fintype τ] (e : τ → σ) (F : τ → ℕ) :
    (∏ b, (1 + X (e b) : MvPowerSeries σ L) ^ F b) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro b _
  refine pow_ne_zero _ (fun h => ?_)
  have hc := congrArg constantCoeff h
  simp at hc

theorem adjoin_iUnion_component_eq_top {j : ℕ} (G : TorusGrading k K j) : IntermediateField.adjoin k (⋃ l, (G.pc l : Set K)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac x
  have hS : ∀ y ∈ ⨆ l, G.pc l, y ∈ IntermediateField.adjoin k (⋃ l, (G.pc l : Set K)) := by
    intro y hy
    refine Submodule.iSup_induction (fun l => G.pc l) (motive := fun y => y ∈ IntermediateField.adjoin k
      (⋃ l, (G.pc l : Set K))) hy (fun l y hy => ?_) (zero_mem _) (fun _ _ h1 h2 => add_mem h1 h2)
    exact IntermediateField.subset_adjoin k _ (Set.mem_iUnion.2 ⟨l, hy⟩)
  exact div_mem (hS a ha) (hS b hb)

variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
  (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation k K) (tor' : LocalPresentation k K')

theorem expansion_map_of_mem_component (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    tor'.τ (i f) = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ f)) := by
  have hif : i f ∈ G'.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) := by
    have hmem : i f ∈ (G'.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) : Set K') := by
      rw [hpc]; exact ⟨f, hf, by simp⟩
    exact hmem
  have h1 := hτ' _ _ hif
  have h2 := congrArg (fun F => rename (baseVarEmbedding σ hN hN') (MvPowerSeries.map (i : K →+* K') F)) (hτ l f hf)
  simp only [map_mul] at h2
  have e3 := rename_baseVarEmbedding_prod_one_add_X_pow (R := K') σ hN hN' (fun m => (-l m).toNat)
  have e4 := rename_baseVarEmbedding_prod_one_add_X_pow (R := K') σ hN hN' (fun m => (l m).toNat)
  beta_reduce at e3 e4
  rw [map_prod_one_add_X_pow, map_prod_one_add_X_pow, e3, e4, map_C, rename_C] at h2
  have e1 := prod_one_add_X_pow_cast_eq_mul (R := K') σ hN' (fun s => (-Sum.elim l (0 : ι → ℤ) s).toNat)
  have e2 := prod_one_add_X_pow_cast_eq_mul (R := K') σ hN' (fun s => (Sum.elim l (0 : ι → ℤ) s).toNat)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero,
    Finset.prod_const_one, mul_one] at e1 e2
  rw [e1, e2] at h1
  rw [mapCoeffs_eq_map]
  exact mul_right_cancel₀ (prod_one_add_X_comp_pow_ne_zero _ _) (h1.trans h2.symm)

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced

end ComponentExpansion

section CubeVariableExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
  (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation k K) (tor' : LocalPresentation k K')

omit [Algebra k K'] in
theorem eq_on_adjoin_of_eq_on_algebraMap {L : Type u} [CommRing L] (S : Set K)
    (φ ψ : K →+* L) (hk : ∀ c : k, φ (algebraMap k K c) = ψ (algebraMap k K c)) (h : ∀ f ∈ S, φ f = ψ f) :
    ∀ f ∈ IntermediateField.adjoin k S, φ f = ψ f := by
  intro f hf
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact hk x
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h2 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [h2, mul_one]
      _ = (φ x * φ x⁻¹) * ψ x⁻¹ := by rw [← hx]; ring
      _ = ψ x⁻¹ := by rw [h1, one_mul]

theorem expansion_map_eq_rename_mapCoeffs (hB : PowerSeriesHomExtensionLaws k) (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (x : K) :
    tor'.τ (i x) = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ x)) := by
  have : IsDomain (MvPowerSeries (Fin tor'.N) K') := NoZeroDivisors.to_isDomain _
  let Ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N) K' :=
    ((rename (baseVarEmbedding σ hN hN') : MvPowerSeries (Fin tor.N) K' →ₐ[K'] _).restrictScalars (⊥ : Subfield k)).comp
      ((MvPowerSeries.mapAlgHom (i.restrictScalars (⊥ : Subfield k))).comp tor.τ)
  have hΨ : ∀ y, Ψ y = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ y)) := by
    intro y; rw [mapCoeffs_eq_map]; rfl
  have hhom : ∀ l, ∀ f ∈ G.pc l, tor'.τ (i f) = Ψ f := by
    intro l f hl
    rw [hΨ, expansion_map_of_mem_component i v G G' σ tor tor' hpc hN hN' hτ hτ' l f hl]
  have key := eq_on_adjoin_of_eq_on_algebraMap (k := k) (⋃ l, (G.pc l : Set K))
    ((tor'.τ : K' →+* MvPowerSeries (Fin tor'.N) K').comp (i : K →+* K')) (Ψ : K →+* MvPowerSeries (Fin tor'.N) K')
    (fun c => hhom 0 _ (by rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one))
    (fun f hf => by
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
      exact hhom l f hl) x (by rw [adjoin_iUnion_component_eq_top G]; trivial)
  rw [← hΨ]
  exact key

theorem expansion_cubeVariable_eq (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN' : tor'.N = j')
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (a : ι) :
    tor'.τ (v a) = C (v a) * (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) := by
  classical
  have hva : v a ∈ G'.pc (fun b => Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) (σ b)) := by
    have : v a ∈ (G'.pc (fun b => Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) (σ b)) : Set K') := by
      rw [hpc]
      refine ⟨1, G.one, ?_⟩
      rw [map_one, one_mul, Fintype.prod_eq_single a]
      · simp
      · intro b hb; simp [Pi.single_apply, hb]
    exact this
  have h1 := hτ' _ _ hva
  have e1 := prod_one_add_X_pow_cast_eq_mul (R := K') σ hN' (fun s => (-Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) s).toNat)
  have e2 := prod_one_add_X_pow_cast_eq_mul (R := K') σ hN' (fun s => (Sum.elim (0 : Fin j → ℤ) (Pi.single a (1 : ℤ)) s).toNat)
  beta_reduce at e1 e2
  rw [e1, e2] at h1
  have p1 : ∀ b : ι, (-((Pi.single a 1 : ι → ℤ) b)).toNat = 0 := by
    intro b; by_cases hb : b = a
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  have p2 : (∏ b : ι, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr b)) : MvPowerSeries (Fin tor'.N) K') ^
      ((Pi.single a 1 : ι → ℤ) b).toNat) = 1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)) := by
    rw [Fintype.prod_eq_single a]
    · simp
    · intro b hb; simp [Pi.single_apply, hb]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero,
    Finset.prod_const_one, one_mul, p1, mul_one, p2] at h1
  exact h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced

end CubeVariableExpansion

section SubstRename

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {L : Type u} [Field L]

theorem eq_embDomain_inr_of_fst_eq_zero {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) (h : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0) :
    d = Finsupp.embDomain (Function.Embedding.inr) (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext s
  cases s with
  | inl a =>
    rw [Finsupp.embDomain_of_notMem_range]
    · rw [← Finsupp.fst_sumFinsuppEquivProdFinsupp, h]; rfl
    · rintro ⟨x, hx⟩; simp at hx
  | inr a =>
    show d (Sum.inr a) = Finsupp.embDomain Function.Embedding.inr _ (Function.Embedding.inr a)
    rw [Finsupp.embDomain_apply_self]; rfl

theorem eq_embDomain_inl_of_snd_eq_zero {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) (h : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    d = Finsupp.embDomain (Function.Embedding.inl) (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
  ext s
  cases s with
  | inr a =>
    rw [Finsupp.embDomain_of_notMem_range]
    · rw [← Finsupp.snd_sumFinsuppEquivProdFinsupp, h]; rfl
    · rintro ⟨x, hx⟩; simp at hx
  | inl a =>
    show d (Sum.inl a) = Finsupp.embDomain Function.Embedding.inl _ (Function.Embedding.inl a)
    rw [Finsupp.embDomain_apply_self]; rfl

theorem compExpansion_of_forall_coeff_eq_C {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L)
    (h : ∀ e, τ₁ (coeff e (τ₂ f)) = C (coeff e (τ₂ f))) :
    compExpansion τ₁ τ₂ f = rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂) (τ₂ f) := by
  classical
  ext d
  rw [coeff_compExpansion, h, coeff_C]
  split_ifs with h0
  · conv_rhs => rw [eq_embDomain_inr_of_fst_eq_zero d h0]
    rw [coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero_of_not_exists_embDomain]
    rintro ⟨d₀, rfl⟩
    apply h0
    ext a
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨x, hx⟩; simp at hx

theorem compExpansion_of_eq_C {k : Type u} [Field k] [Algebra k L] {σ₁ σ₂ : Type} (τ₁ : L →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (h : τ₂ f = C f) :
    compExpansion τ₁ τ₂ f = rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ f) := by
  classical
  ext d
  rw [coeff_compExpansion, h, coeff_C]
  split_ifs with h0
  · conv_rhs => rw [eq_embDomain_inl_of_snd_eq_zero d h0]
    rw [coeff_embDomain_rename]
  · rw [map_zero, coeff_zero, coeff_rename_eq_zero_of_not_exists_embDomain]
    rintro ⟨d₀, rfl⟩
    apply h0
    ext a
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨x, hx⟩; simp at hx

theorem eq_embDomain_equivMapDomain_symm {σ τ : Type} (e : σ ≃ τ) (d : τ →₀ ℕ) :
    d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
  ext t; rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
  simp

theorem comp_equivMapDomain_sumComm_eq_rename {σ₁ σ₂ : Type} (F : MvPowerSeries (σ₂ ⊕ σ₁) L) :
    (fun d => F (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d)) =
      rename (Equiv.sumComm σ₂ σ₁).toEmbedding F := by
  ext d
  show coeff (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) F = coeff d (rename _ F)
  conv_rhs => rw [eq_embDomain_equivMapDomain_symm (Equiv.sumComm σ₂ σ₁) d]
  rw [coeff_embDomain_rename]
  rfl

theorem subst_rename {σ τ ρ : Type} (e : σ → τ) [Filter.TendstoCofinite e] {a : τ → MvPowerSeries ρ L}
    (ha : HasSubst a) (F : MvPowerSeries σ L) : subst a (rename e F) = subst (fun s => a (e s)) F := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp e) ha]
  congr 1
  funext s
  exact subst_X ha (e s)
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem subst_rename_mapCoeffs (i : K →ₐ[k] K') {σ τ : Type} (S : σ → τ) [Filter.TendstoCofinite S]
    {a : σ → MvPowerSeries σ K} {a' : τ → MvPowerSeries τ K'} (ha : HasSubst a) (ha' : HasSubst a')
    (h : ∀ s, a' (S s) = rename S (mapCoeffs i (a s))) (F : MvPowerSeries σ K) :
    subst a' (rename S (mapCoeffs i F)) = rename S (mapCoeffs i (subst a F)) := by
  rw [subst_rename S ha', mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst ha, rename_eq_subst,
    subst_comp_subst_apply (ha.map _) (HasSubst.X_comp S)]
  congr 1
  funext s
  rw [h, mapCoeffs_eq_map, rename_eq_subst]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced

end SubstRename
