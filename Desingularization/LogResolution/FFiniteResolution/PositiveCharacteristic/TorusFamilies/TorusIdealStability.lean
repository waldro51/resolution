module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

section CoefficientPreservation

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_mul {L : Subalgebra k K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (L : Set K) F) (hG : HasCoeffsIn (L : Set K) G) : HasCoeffsIn (L : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hF _) (hG _)

lemma hasCoeffsIn_one (L : Subalgebra k K) : HasCoeffsIn (L : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact L.one_mem
  · exact L.zero_mem

lemma hasCoeffsIn_pow {L : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (L : Set K) F) (n : ℕ) :
    HasCoeffsIn (L : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one L
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

lemma hasCoeffsIn_map_algebraMap (L : Subalgebra k K) (U : MvPowerSeries σ k) :
    HasCoeffsIn (L : Set K) (MvPowerSeries.map (algebraMap k K) U) := by
  intro d
  rw [coeff_map]
  exact L.algebraMap_mem _

lemma exists_expansion_eq_C_mul_map_of_mem_component {j : ℕ} {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) (l : Fin j → ℤ) (f : K)
    (hf : f ∈ G.pc l) : ∃ U : MvPowerSeries (Fin p.N) k, p.τ f = C f * MvPowerSeries.map (algebraMap k K) U := by
  obtain ⟨_, _, h, hτ⟩ := hp
  have e := hτ l f hf
  let Pk : MvPowerSeries (Fin p.N) k := ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat
  let Qk : MvPowerSeries (Fin p.N) k := ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat
  have hP : MvPowerSeries.map (algebraMap k K) Pk = ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat := by
    simp [Pk]
  have hQ : MvPowerSeries.map (algebraMap k K) Qk = ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat := by
    simp [Qk]
  have hc : constantCoeff Pk ≠ 0 := by simp [Pk]
  refine ⟨Qk * Pk⁻¹, ?_⟩
  have h1 : MvPowerSeries.map (algebraMap k K) Pk * MvPowerSeries.map (algebraMap k K) Pk⁻¹ = 1 := by
    rw [← map_mul, MvPowerSeries.mul_inv_cancel _ hc, map_one]
  calc p.τ f = p.τ f * (MvPowerSeries.map (algebraMap k K) Pk * MvPowerSeries.map (algebraMap k K) Pk⁻¹) := by
        rw [h1, mul_one]
    _ = (p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat) *
          MvPowerSeries.map (algebraMap k K) Pk⁻¹ := by rw [hP, mul_assoc]
    _ = C f * MvPowerSeries.map (algebraMap k K) (Qk * Pk⁻¹) := by rw [e, map_mul, hQ, mul_assoc]
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

def PreservesRangeAndScales (i : K →ₐ[k] K') (μ : K') (τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') : Prop :=
  (∀ g, HasCoeffsIn (i.range : Set K') (τ (i g))) ∧ ∃ U, HasCoeffsIn (i.range : Set K') U ∧ τ μ = C μ * U

lemma hasCoeffsIn_weightIdeal_expansion {i : K →ₐ[k] K'} {μ : K'} {τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K'} (hA : PreservesRangeAndScales i μ τ)
    {R : Subalgebra k K'} (hR : Preserves τ (R : Set K')) (l : ℕ) {f : K'} (hf : f ∈ R) (g : K)
    (hfg : f = i g * μ ^ l) : HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l R) (τ f) := by
  obtain ⟨hg, U, hU, hμ⟩ := hA
  intro d
  have hin : coeff d (τ f) ∈ R := hR f hf d
  have e : τ f = C (μ ^ l) * (τ (i g) * U ^ l) := by
    rw [hfg, map_mul, map_pow, hμ, mul_pow, ← map_pow]; ring
  have h2 : coeff d (τ (i g) * U ^ l) ∈ (i.range : Set K') := hasCoeffsIn_mul (hg g) (hasCoeffsIn_pow hU l) d
  obtain ⟨h, hh⟩ := (AlgHom.mem_range i).mp h2
  apply Submodule.subset_span
  refine ⟨hin, h, ?_⟩
  rw [e, coeff_C_mul, ← hh]; ring

lemma preserves_weightIdeal (hK : PreservationProperties k) {i : K →ₐ[k] K'} {μ : K'} {τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K'} (hA : PreservesRangeAndScales i μ τ)
    {R : Subalgebra k K'} (hR : Preserves τ (R : Set K')) (l : ℕ) : Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l R) := by
  intro f hf
  exact hK.kspan τ (S := {f | f ∈ R ∧ ∃ g, f = i g * μ ^ l}) hR
    (fun f hf => hasCoeffsIn_weightIdeal_expansion hA hR l hf.1 hf.2.choose hf.2.choose_spec) f hf

lemma preserves_torificIdeal (hK : PreservationProperties k) {i : K →ₐ[k] K'} {μ : K'} {τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K'} (hA : PreservesRangeAndScales i μ τ)
    {R : Subalgebra k K'} (hR : Preserves τ (R : Set K')) (M : ℕ) : Preserves τ (torificIdeal i μ M R) := by
  classical
  intro f hf
  refine hK.kspan τ hR ?_ f hf
  rintro _ ⟨a, ha, rfl⟩ d
  rw [map_prod, coeff_prod]
  show _ ∈ ((Submodule.span R _ : Submodule R K') : Set K')
  refine Submodule.sum_mem _ fun x _ => Submodule.subset_span
    ⟨fun l => coeff (x l) (τ (a l)), fun l => preserves_weightIdeal hK hA hR l.1 (a l) (ha l) (x l), rfl⟩

lemma hasCoeffsIn_range_of_components (hS : PowerSeriesMapProperties k) (i : K →ₐ[k] K') (τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K')
    (h0 : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (G : TorusGrading k K j)
    (hG : ∀ l, ∀ a ∈ G.pc l, HasCoeffsIn (i.range : Set K') (τ (i a))) :
    ∀ g, HasCoeffsIn (i.range : Set K') (τ (i g)) := by
  have hS' : ∀ x ∈ ⨆ l, G.pc l, HasCoeffsIn (i.range : Set K') (τ (i x)) := fun x hx =>
    Submodule.iSup_induction _ (motive := fun x => HasCoeffsIn (i.range : Set K') (τ (i x))) hx hG
      (by intro d; simp) (fun x y hx hy d => by
        rw [map_add, map_add, map_add]; exact Subalgebra.add_mem _ (hx d) (hy d))
  intro g
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac g
  have hib : i b ≠ 0 := (map_ne_zero i).mpr hb0
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv (R := i.range) (hS' b hb)
    ⟨by rw [h0]; exact AlgHom.mem_range_self i b, by rw [h0]; exact hib,
      by rw [h0, ← map_inv₀]; exact AlgHom.mem_range_self i _⟩
  have e : τ (i b⁻¹) = (τ (i b))⁻¹ := by
    have h1 : τ (i b) * τ (i b⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb0, map_one, map_one]
    calc τ (i b⁻¹) = (τ (i b))⁻¹ * (τ (i b) * τ (i b⁻¹)) := by
          rw [← mul_assoc, mul_comm _ (τ (i b)), hmul, one_mul]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, map_mul, e]
  exact hasCoeffsIn_mul (hS' a ha) hinv
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals

end CoefficientPreservation

section TorificIdealProducts

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma prod_mem_prod_submodule {ι : Type*} {R : Subalgebra k K} (s : Finset ι) (I : ι → Submodule R K) (a : ι → K)
    (h : ∀ l ∈ s, a l ∈ I l) : ∏ l ∈ s, a l ∈ ∏ l ∈ s, I l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact Submodule.mul_mem_mul (h j (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

lemma prod_mem_spanIn_prod {ι : Type*} [Fintype ι] {R : Subalgebra k K} (S : ι → Set K) (a : ι → K)
    (h : ∀ l, a l ∈ spanIn R (S l)) :
    ∏ l, a l ∈ spanIn R {x | ∃ t : ι → K, (∀ l, t l ∈ S l) ∧ x = ∏ l, t l} := by
  have h1 := prod_mem_prod_submodule Finset.univ (fun l => Submodule.span R (S l)) a (fun l _ => h l)
  rw [Submodule.prod_span] at h1
  show _ ∈ ((Submodule.span R _ : Submodule R K) : Set K)
  refine Submodule.span_mono (fun x hx => ?_) h1
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).mp hx
  exact ⟨g, fun l => hg (Finset.mem_univ l), rfl⟩

lemma preserves_spanIn_mul_of_isUnitMultiple (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {R : Subalgebra k K}
    {ξ : K} {I T : Set K} (hR : Preserves τ (R : Set K)) (hI : I = spanIn R {ξ}) (hsc : IsUnitMultiple (R : Set K) τ ξ)
    (hT : Preserves τ (spanIn R T)) :
    Preserves τ (spanIn R {f | ∃ a ∈ I, ∃ b ∈ spanIn R T, f = a * b}) := by
  intro f hf
  refine hK.kspan τ hR ?_ f hf
  rintro _ ⟨a, ha, b, hb, rfl⟩ d
  rw [hI] at ha
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨u, hu, -, hτ⟩ := hsc
  have e : τ ((r • ξ) * b) = C ξ * ((τ (r : K) * u) * τ b) := by
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_mul, hτ]; ring
  rw [e, coeff_C_mul]
  apply Submodule.subset_span
  refine ⟨ξ, ?_, _, hS.coefIn_mul (hasCoeffsIn_mul (hR _ r.2) hu) (hT b hb) d, rfl⟩
  rw [hI]; exact Submodule.subset_span (Set.mem_singleton ξ)
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma torificIdeal_eq_spanIn_prod {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {R : Subalgebra k K'} (S : Fin M → Set K')
    (hS : ∀ l : Fin M, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l.1 R = spanIn R (S l)) :
    torificIdeal i μ M R = spanIn R {x | ∃ t : Fin M → K', (∀ l, t l ∈ S l) ∧ x = ∏ l, t l} := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R K') : Set K') ⊆ ((Submodule.span R _ : Submodule R K') : Set K')
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact prod_mem_spanIn_prod S a (fun l => by rw [← hS l]; exact ha l)
  · show ((Submodule.span R _ : Submodule R K') : Set K') ⊆ ((Submodule.span R _ : Submodule R K') : Set K')
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.subset_span ⟨t, fun l => by rw [hS l]; exact Submodule.subset_span (ht l), rfl⟩

lemma prod_mul_pow_mem_torificIdeal {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {R : Subalgebra k K'} (hμ : μ ∈ R) :
    ∏ l : Fin M, (i 1 * μ ^ l.1) ∈ torificIdeal i μ M R :=
  Submodule.subset_span ⟨_, fun l => Submodule.subset_span
    ⟨R.mul_mem (by rw [map_one]; exact R.one_mem) (R.pow_mem hμ _), 1, rfl⟩, rfl⟩

lemma mem_radicalIn_torificIdeal_of_pow_mem {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {R : Subalgebra k K'} (hμ : μ ∈ R) {f : K'} (hf : f ∈ R)
    {n : ℕ} (hn : f ^ n ∈ spanIn R {μ}) : f ∈ radicalIn R (torificIdeal i μ M R) := by
  refine ⟨hf, n * ∑ l : Fin M, l.1, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have e : f ^ (n * ∑ l : Fin M, l.1) = ((r ^ (∑ l : Fin M, l.1) : R) : K') * ∏ l : Fin M, (i 1 * μ ^ l.1) := by
    rw [pow_mul, ← hr, Subalgebra.smul_def, smul_eq_mul, mul_pow]
    simp [Finset.prod_pow_eq_pow_sum]
  have hx : ((r ^ (∑ l : Fin M, l.1) : R) : K') * ∏ l : Fin M, (i 1 * μ ^ l.1) ∈ torificIdeal i μ M R := by
    have := Submodule.smul_mem (Submodule.span R _) (r ^ (∑ l : Fin M, l.1)) (prod_mul_pow_mem_torificIdeal (M := M) (i := i) hμ)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  rw [e]
  exact Submodule.subset_span hx

lemma preservesRangeAndScales_of_inducesFixingVariables {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (a : ι) {p : LocalPresentation k K} {p' : LocalPresentation k K'}
    (h : InducesFixingVariables i v p p') : PreservesRangeAndScales i (v a) p'.τ := by
  obtain ⟨⟨_, _, _, hc⟩, hv'⟩ := h
  refine ⟨fun g d => ?_, 1, hasCoeffsIn_one _, by rw [hv' a, mul_one]⟩
  obtain ⟨hf, e⟩ := hc ⟨g, Algebra.mem_top⟩ d
  change coeff d (p'.τ (i g)) = _ at e
  rw [e]
  exact (AlgHom.mem_range i).mpr ⟨_, rfl⟩
end

section
variable {k : Type u} [Field k]

lemma preservesRangeAndScales_torus_of_isCubeOneVariable (hS : PowerSeriesMapProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N) :
    PreservesRangeAndScales i μ B.c.tor.τ := by
  obtain ⟨σ, hw⟩ := hc.wt
  refine ⟨hasCoeffsIn_range_of_components hS i B.c.tor.τ B.c.tor.id0 A.F.G fun l a ha => ?_, ?_⟩
  · have h1 := hw l (fun _ => 0) a ha
    have h2 : i a ∈ B.F.G.pc (fun b => Sum.elim l (fun _ => 0) (σ b)) := by convert h1 using 1; simp
    obtain ⟨U, hU⟩ := exists_expansion_eq_C_mul_map_of_mem_component B.c.isTor _ _ h2
    intro d
    rw [hU, coeff_C_mul, coeff_map]
    exact Subalgebra.mul_mem _ (AlgHom.mem_range_self i a) (Subalgebra.algebraMap_mem _ _)
  · have h1 := hw 0 (fun _ => 1) 1 A.F.G.one
    have h2 : μ ∈ B.F.G.pc (fun b => Sum.elim 0 (fun _ => 1) (σ b)) := by convert h1 using 1; simp
    obtain ⟨U, hU⟩ := exists_expansion_eq_C_mul_map_of_mem_component B.c.isTor _ _ h2
    exact ⟨_, hasCoeffsIn_map_algebraMap _ U, hU⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals

end TorificIdealProducts

section NormalizedBlowupEquivariance

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

lemma exists_dominates_of_mem_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K}
    {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates R' R ∧ BirationalSubalgebras.IsLocalSubalgebra R' := by
  obtain ⟨R, hR, j, -, -, A, -, hA, hd⟩ := h
  exact ⟨R, hR, hd, (hB.spec_iff.mp hA).1⟩

lemma exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

lemma isOpenIn_self {k K : Type u} [Field k] [Field K] [Algebra k K] (hV : VarietyProperties k) {W : BirationalSpace k K}
    (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma liesOver_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (W : BirationalSpace k K) (J : IdealSheaf k K) :
    LiesOver (normalizedBlowup W J) W := fun _ h => let ⟨R, hR, hd, _⟩ := exists_dominates_of_mem_normalizedBlowup hB h; ⟨R, hR, hd⟩

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_dominates_of_mem_wall (hB : SubalgebraSpecProperties k) (hCF : CubeProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K} (hc : IsCubeOneVariable A B i μ N) {R' : Subalgebra k B.K}
    (hR' : R' ∈ wall A B i μ M a b Ξ) :
    ∃ R0 ∈ B.space, Dominates R' R0 ∧ BirationalSubalgebras.IsLocalSubalgebra R' ∧ μ ∈ R' ∧ μ ≠ 0 := by
  obtain ⟨R0, hR0, hd, hl⟩ := exists_dominates_of_mem_normalizedBlowup hB hR'.1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hm := (hv ()).2 R0 hR0
  exact ⟨R0, hR0, hd, hl, hd.1 hm.1, hm.2.1⟩

lemma isEquivariant_normalizedBlowup (hChF : ChainProperties k) {B : LocalizedFrame k} {Ξ : IdealSheaf k B.K} (hΞ : B.IsStable Ξ) : IsEquivariant B.c (normalizedBlowup B.space Ξ) :=
  (hChF.isEquivariant_and_blowup_of_isStable B.c B.F.var B.F.inv ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩).2

lemma preservesRangeAndScales_of_isMember (hS : PowerSeriesMapProperties k) (hChF : ChainProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeOneVariable A B i μ N) {R' R0 : Subalgebra k B.K} (hR0 : R0 ∈ B.space) (hd : Dominates R' R0)
    (hl : BirationalSubalgebras.IsLocalSubalgebra R') {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) : PreservesRangeAndScales i μ p.τ := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact preservesRangeAndScales_torus_of_isCubeOneVariable hS hc
  · rw [hChF.at_dom m B.F.var hR0 hl hd] at hpm
    obtain ⟨mA, -, hP⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts hm
    obtain ⟨pA, -, hind⟩ := (hP R0 hR0).1 p hpm
    exact preservesRangeAndScales_of_inducesFixingVariables i (fun _ : Unit => μ) () hind

lemma preserves_torificIdeal_of_mem_wall (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hCF : CubeProperties k) (hChF : ChainProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (hΞ : B.IsStable Ξ) {R' : Subalgebra k B.K} (hR' : R' ∈ wall A B i μ M a b Ξ)
    {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) : Preserves p.τ (torificIdeal i μ M R') := by
  obtain ⟨R0, hR0, hd, hl, -, -⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
  exact preserves_torificIdeal hK (preservesRangeAndScales_of_isMember hS hChF hc hR0 hd hl hp) (isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) M

lemma exists_generator_isUnitMultiple_of_mem_normalizedBlowup (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hStab : StabilityProperties k) (hTor : TorusPresentationProperties k) (hChF : ChainProperties k) {B : LocalizedFrame k} {Ξ : IdealSheaf k B.K} (hΞ : B.IsStable Ξ)
    {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ) {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) :
    ∃ g, pullback B.space Ξ R' = spanIn R' {g} ∧ IsUnitMultiple (R' : Set B.K) p.τ g := by
  have hvar := hNormalizedBlowupProperties.var B.F.var hΞ.1.1
  obtain ⟨g, hg⟩ := hvar.2.2.1 R' hR'
  have hInvN : IsStable B.c (normalizedBlowup B.space Ξ) (pullback B.space Ξ) :=
    (hStab.pullI B.c B.F.var B.F.inv hvar.1 (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) (liesOver_normalizedBlowup hB _ _)
      (isEquivariant_normalizedBlowup hChF hΞ)).1 ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩
  obtain ⟨E, hE, hRE, -⟩ := hV.pt hvar.1 hR'
  have hpt := hB.pt ⟨E, hE, hRE⟩
  obtain ⟨hsub, -, T, -, ⟨t, htT, ht0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self hV hvar.1) hInvN.1 hR'
  have hgmem : g ∈ pullback B.space Ξ R' := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  have hgR : g ∈ R' := hsub hgmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    have htm : t ∈ pullback B.space Ξ R' := by rw [hT]; exact Submodule.subset_span htT
    rw [hg] at htm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp htm
    exact ht0 (by rw [← hr, smul_zero])
  refine ⟨g, hg, hK.princ p.τ p.id0 hpt.2.1 hgR hg0 ?_⟩
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk := (hTor.invIdl_iff B.c.isTor (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) hInvN.1).mp hInvN.2.1 R' hR'
    intro d
    have h1 := hk g hgmem d
    rw [hg] at h1
    exact (hIcl.span (R := R') (I := spanIn R' {g})).2.2.1 (Submodule.subset_span h1)
  · have h1 := hInvN.2.2 m hm R' hR' p hpm g hgmem
    rwa [hg] at h1

lemma preserves_mulIdeal_pullback_torificIdeal (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    (hIcl : IntegralClosureProperties k) (hStab : StabilityProperties k) (hTor : TorusPresentationProperties k) (hCF : CubeProperties k) (hChF : ChainProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (hΞ : B.IsStable Ξ) {R' : Subalgebra k B.K} (hR' : R' ∈ wall A B i μ M a b Ξ)
    {p : LocalPresentation k B.K} (hp : IsMember B.c R' p) : Preserves p.τ (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M) R') := by
  obtain ⟨g, hg, hsc⟩ := exists_generator_isUnitMultiple_of_mem_normalizedBlowup hK hB hV hNormalizedBlowupProperties hIdealSheafProperties hIcl hStab hTor hChF hΞ hR'.1 hp
  exact preserves_spanIn_mul_of_isUnitMultiple hK hS (T := {f | ∃ a : Fin M → B.K, (∀ l : Fin M, a l ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l.1 R') ∧ f = ∏ l, a l})
    (isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) hg hsc (preserves_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals

end NormalizedBlowupEquivariance

section WeightIdealGeneration

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

lemma weightIdeal_eq_spanIn_hasWeight {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (μ : K') (l : ℕ) (R : Subalgebra k K') :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l R = spanIn R {f | f ∈ R ∧ HasWeight i μ (l : ℤ) f} := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal
  congr 1
  ext f
  simp [HasWeight, zpow_natCast]

lemma isGradedSubalgebra_bot {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) :
    G.IsGradedSubalgebra (⊥ : Subalgebra k K) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra k K).algebraMap_mem c

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isWeightInvariant_of_isGradedSubalgebra {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra k K'} (hE : G.IsGradedSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span k {g | g ∈ E ∧ IsWeightHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  rw [← SetLike.mem_coe, hGpc l] at h1
  exact h1

lemma isInvariant_weight_of_isInvariant (hGrad : GradedSubalgebraProperties k) {j : ℕ} (G0 : TorusGrading k K' j) {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasWeight i μ e x) {E : Subalgebra k K'} (hE : G0.IsGradedSubalgebra E) :
    G.IsGradedSubalgebra E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  have hmem : c L ∈ G.pc (fun _ => e) := by
    rw [← SetLike.mem_coe, hGpc]
    exact he
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e) (Submodule.mem_inf.mpr ⟨hmem, (hc L).2⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals

end WeightIdealGeneration

section TorificIdealCoherence

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma isCoherentIdeal_torificIdeal_wall (hB : SubalgebraSpecProperties k) (hIdealSheaf : IdealSheafProperties k) (hGrad : GradedSubalgebraProperties k) (hCF : CubeProperties k) (hMu : WeightGradingExists k)
    (hGL : InvariantChartDescends k) (hWO : WallIsOpenInvariant k) (hWP : WallIdealsPrincipal k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (ha : A.IsStable a) (hb : A.IsStable b) (hΞ : B.IsStable Ξ) :
    IsCoherentIdeal (wall A B i μ M a b Ξ) (torificIdeal i μ M) := by
  apply hIdealSheaf.loc
  intro R' hR'
  obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
  obtain ⟨E, hE, hEinv, hRE, hEW⟩ := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).2 R' hR'
  obtain ⟨G, hGpc, hGhom⟩ := hMu A B i μ N hc
  have hGE : G.IsGradedSubalgebra E := isInvariant_weight_of_isInvariant hGrad B.F.G G hGpc hGhom hEinv
  obtain ⟨f, g, hf0, hg0, -, -, hu, -, -⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  obtain ⟨u, hu_def⟩ : ∃ u, u = μ ^ M * i (g / f) := ⟨_, rfl⟩
  have huR : IsUnitIn R' u := by rw [hu_def, map_div₀, ← mul_div_assoc]; exact hu
  have huG : u ∈ G.pc (fun _ => (M : ℤ)) := by
    rw [← SetLike.mem_coe, hGpc]
    exact ⟨g / f, by rw [hu_def, zpow_natCast, mul_comm]⟩
  have huG' : u⁻¹ ∈ G.pc (-(fun _ => (M : ℤ))) := G.inv _ _ huG
  have hBuinv : G.IsGradedSubalgebra (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ {u, u⁻¹})) :=
    hGrad.adjoin (isGradedSubalgebra_bot G) (by
      rintro x (rfl | rfl)
      · exact ⟨_, huG⟩
      · exact ⟨_, huG'⟩)
  have hBufg : (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ {u, u⁻¹})).FG := by
    classical
    refine ⟨{u, u⁻¹}, le_antisymm ?_ ?_⟩
    · apply Algebra.adjoin_mono
      intro x hx
      right
      simpa using hx
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro x hx
        exact (bot_le : (⊥ : Subalgebra k B.K) ≤ _) hx
      · intro x hx
        apply Algebra.subset_adjoin
        simpa using hx
  have hBuR : Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ {u, u⁻¹}) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k B.K) ≤ R') hx)
      (by rintro x (rfl | rfl); exacts [huR.1, huR.2.2]))
  obtain ⟨h, hhE, hhG, hhR, hBuh⟩ := hGrad.spread hGE hBuinv hBufg hRE hBuR
  have hh0 : h ≠ 0 := hhR.2.1
  obtain ⟨hE'ch, hE'spec⟩ := hB.away_chart hE hhE hh0
  have hRE' : R' ∈ spec (localizationAway E h) := by rw [hE'spec]; exact ⟨hRE, hhR⟩
  have hGE' : G.IsGradedSubalgebra (localizationAway E h) := hGrad.adjoin hGE (by
    rintro x rfl
    obtain ⟨l, hl⟩ := hhG
    exact ⟨-l, G.inv _ _ hl⟩)
  have hInvMu : IsWeightInvariant i μ (localizationAway E h) := isWeightInvariant_of_isGradedSubalgebra G hGpc hGE'
  have huE' : IsUnitIn (localizationAway E h) (μ ^ M * i (g / f)) := by
    rw [← hu_def]
    exact ⟨hBuh (Algebra.subset_adjoin (Or.inr (Or.inl rfl))), huR.2.1,
      hBuh (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))⟩
  have htr : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen
    rwa [Set.range_const] at this
  obtain ⟨-, hSl, -, -⟩ := hGL A.K B.K i μ (localizationAway E h) M (g / f) htr hgen hM hE'ch hInvMu huE'
  choose S hSfin hSsub hSwt hSspan using hSl
  have hwt : ∀ R ∈ spec (localizationAway E h), ∀ l : Fin M, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l.1 R = spanIn R (S (l.1 : ℤ)) :=
    fun R hR l => by rw [weightIdeal_eq_spanIn_hasWeight]; exact hSspan _ R hR
  have hne : ∀ l : Fin M, ∃ s ∈ S (l.1 : ℤ), s ≠ 0 := by
    intro l
    by_contra hcon
    push Not at hcon
    have hmem : μ ^ l.1 ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l.1 R' :=
      Submodule.subset_span ⟨R'.pow_mem hμR _, 1, by rw [map_one, one_mul]⟩
    rw [hwt R' hRE' l] at hmem
    have hbot : Submodule.span R' (S (l.1 : ℤ)) = ⊥ := Submodule.span_eq_bot.mpr hcon
    have h2 : μ ^ l.1 ∈ Submodule.span R' (S (l.1 : ℤ)) := hmem
    rw [hbot] at h2
    exact pow_ne_zero _ hμ0 ((Submodule.mem_bot _).mp h2)
  choose t ht ht0 using hne
  let Sp : Set B.K := {x | ∃ t : Fin M → B.K, (∀ l, t l ∈ S (l.1 : ℤ)) ∧ x = ∏ l, t l}
  have hGen : IsGeneratedOn (localizationAway E h) (torificIdeal i μ M) Sp := by
    refine ⟨?_, fun R hR => torificIdeal_eq_spanIn_prod (fun l : Fin M => S (l.1 : ℤ)) (hwt R hR)⟩
    rintro _ ⟨t', ht', rfl⟩
    exact Subalgebra.prod_mem _ fun l _ => hSsub _ (ht' l)
  have hmem : ∏ l, t l ∈ Sp := ⟨t, ht, rfl⟩
  have hnz : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => ht0 l
  exact ⟨localizationAway E h, Sp, hE'ch, hRE', hGen, _, hmem, hnz⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals

end TorificIdealCoherence

section TorusIdealStability

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusIdealStableOnWall (hMu : WeightGradingExists k) (hGL : InvariantChartDescends k) (hWO : WallIsOpenInvariant k) (hWP : WallIdealsPrincipal k)
    (hCF : CubeProperties k) (hChF : ChainProperties k) (hStab : StabilityProperties k) (hK : PreservationProperties k) (hTor : TorusPresentationProperties k)
    (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGrad : GradedSubalgebraProperties k) (hIdealSheaf : IdealSheafProperties k) (hNormalizedBlowup : NormalizedBlowupProperties k)
    (hS : PowerSeriesMapProperties k) (hIcl : IntegralClosureProperties k) : TorusIdealStableOnWall k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWOab := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWW : IsOpenIn (wall A B i μ M a b Ξ) (wall A B i μ M a b Ξ) := ⟨subset_refl _, hWOab.1.2⟩
  have hOver : LiesOver (wall A B i μ M a b Ξ) B.space := fun R' h => liesOver_normalizedBlowup hB _ _ R' h.1
  have hIT := isCoherentIdeal_torificIdeal_wall hB hIdealSheaf hGrad hCF hMu hGL hWO hWP hc hM ha hb hΞ
  have hPΞ := hIdealSheaf.pull_idl (J := Ξ) B.F.var hWW hOver hΞ.1.1
  have hIM : IsCoherentIdeal (wall A B i μ M a b Ξ) (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M)) :=
    (hIdealSheaf.ops hPΞ.1 hIT).1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hprI := (hv ()).1
  have hcosμ : IsCosupportedIn B.space (principalIdeal μ) B.F.π := fun R hR x hx => by
    obtain ⟨hxR, n, hn⟩ := ((hv ()).2 R hR).2.2 hx
    exact ⟨hxR, n, Submodule.subset_span hn⟩
  have hPμ := hIdealSheaf.pull_idl (J := principalIdeal μ) B.F.var hWW hOver hprI.1.1
  have hTorificCosupported : IsCosupportedIn (wall A B i μ M a b Ξ) (torificIdeal i μ M) B.boundaryIdeal := by
    intro R' hR' x hx
    obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
    obtain ⟨hxR, n, hn⟩ := hPμ.2.1 B.F.π hcosμ R' hR' hx
    refine mem_radicalIn_torificIdeal_of_pow_mem hμR hxR (n := n) ?_
    have hsub : spanIn R' (pullback B.space (principalIdeal μ) R') ⊆ spanIn R' {μ} := by
      show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
        ((Submodule.span R' _ : Submodule R' B.K) : Set B.K)
      rw [SetLike.coe_subset_coe]
      refine Submodule.span_le.mpr ?_
      show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
        ((Submodule.span R' _ : Submodule R' B.K) : Set B.K)
      rw [SetLike.coe_subset_coe]
      refine Submodule.span_le.mpr ?_
      rintro f ⟨R, -, hdom, hf⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hf
      exact Submodule.mem_span_singleton.mpr ⟨⟨r, hdom.1 r.2⟩, rfl⟩
    exact hsub hn
  have hcosΞ : IsCosupportedIn B.space Ξ B.F.π := fun R hR x hx =>
    hΞ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_refl _⟩, hx⟩)
  have hCΞ := hPΞ.2.1 B.F.π hcosΞ
  have hCM := (hIdealSheaf.ops_cos hWW hPΞ.1 hIT hCΞ).1 hTorificCosupported
  exact ⟨⟨hIT, fun R' hR' p hp => preserves_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp⟩,
    ⟨hIM, fun R' hR' p hp =>
      preserves_mulIdeal_pullback_torificIdeal hK hS hB hV hNormalizedBlowup hIdealSheaf hIcl hStab hTor hCF hChF hc hΞ hR' hp⟩,
    hTorificCosupported, hCM⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end TorusIdealStability
