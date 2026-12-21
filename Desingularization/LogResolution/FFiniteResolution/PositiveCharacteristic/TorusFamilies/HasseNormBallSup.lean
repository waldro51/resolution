module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

@[expose] public section

section SupremumBounds

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem sSup_eq_of_upperBounds_eq {S T : Set ℝ} (h : upperBounds S = upperBounds T) : sSup S = sSup T := by
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · by_cases hb : BddAbove S
      · have hb' : BddAbove T := by
          obtain ⟨M, hM⟩ := hb
          exact ⟨M, h ▸ hM⟩
        have hT' : IsLUB S (sSup T) := by
          unfold IsLUB; rw [h]; exact isLUB_csSup hT hb'
        exact (isLUB_csSup hS hb).unique hT'
      · have hb' : ¬ BddAbove T := by
          rintro ⟨M, hM⟩
          exact hb ⟨M, h.symm ▸ hM⟩
        rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb']
    · exfalso
      rw [Set.not_nonempty_iff_eq_empty] at hT
      obtain ⟨t, ht⟩ := hS
      have : t - 1 ∈ upperBounds S := by rw [h, hT]; simp
      linarith [this ht]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    by_cases hT : T.Nonempty
    · exfalso
      obtain ⟨t, ht⟩ := hT
      have : t - 1 ∈ upperBounds T := by rw [← h, hS]; simp
      linarith [this ht]
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      rw [hS, hT]

theorem sSup_eq_of_nonneg_upperBounds_iff {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty) (hS0 : ∀ t ∈ S, 0 ≤ t)
    (hT0 : ∀ t ∈ T, 0 ≤ t) (h : ∀ M, 0 ≤ M → (M ∈ upperBounds S ↔ M ∈ upperBounds T)) : sSup S = sSup T := by
  apply sSup_eq_of_upperBounds_eq
  ext M
  by_cases hM : 0 ≤ M
  · exact h M hM
  · replace hM := not_le.1 hM
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht⟩ := hT
    constructor
    · intro hu; exfalso; linarith [hu hs, hS0 s hs]
    · intro hu; exfalso; linarith [hu ht, hT0 t ht]

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset (R : Subalgebra k K) {G : Set K} (hG : G ⊆ R) : spanIn R G ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hG h
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact Subalgebra.mul_mem _ a.2 hx

theorem mem_spanIn_of_mem (R : Subalgebra k K) {G : Set K} {x : K} (h : x ∈ G) : x ∈ spanIn R G :=
  Submodule.subset_span h

theorem toFun_le_of_mem_spanIn {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) {G : Set K} (hG : G ⊆ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ g ∈ G, w.v g ≤ M) : ∀ x ∈ spanIn R G, w.v x ≤ M := by
  intro x hx
  have hxR := spanIn_subset R hG hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hM x h
  | zero => rw [toFun_zero]; exact hM0
  | add x y hx' hy' hx hy =>
    have hx1 := spanIn_subset R hG hx'
    have hy1 := spanIn_subset R hG hy'
    exact (w.add x (hw.1 hx1) y (hw.1 hy1)).trans (max_le (hx hx1) (hy hy1))
  | smul a x hx' hx =>
    have hx1 := spanIn_subset R hG hx'
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hw.1 a.2) _ (hw.1 hx1)]
    have ha := (hw.2 a a.2).1
    calc w.v a * w.v x ≤ 1 * M := mul_le_mul ha (hx hx1) (w.nonneg _) zero_le_one
      _ = M := one_mul M

theorem toFun_mul_le_of_mem_spanIn {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) {G : Set K} (hG : G ⊆ R) {M c : ℝ}
    (hM0 : 0 ≤ M) (hc : 0 ≤ c) (hM : ∀ g ∈ G, w.v g * c ≤ M) : ∀ x ∈ spanIn R G, w.v x * c ≤ M := by
  rcases hc.eq_or_lt with h0 | hpos
  · intro x _; rw [← h0, mul_zero]; exact hM0
  · have h := toFun_le_of_mem_spanIn hw hG (div_nonneg hM0 hc) (fun g hg => (le_div_iff₀ hpos).2 (hM g hg))
    intro x hx
    exact (le_div_iff₀ hpos).1 (h x hx)

theorem pullback_subset (W : BirationalSpace k K) (J : IdealSheaf k K) (hJ : ∀ R₀ ∈ W, J R₀ ⊆ R₀) (R : Subalgebra k K) : pullback W J R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (hJ R₀ hR₀ hf)

theorem ideal_subset_of_isCoherentIdeal (hV : VarietyProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) :
    ∀ R ∈ W, J R ⊆ R := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  rw [hJS R hRA]
  exact spanIn_subset R hSR

theorem isPoint_of_mem_of_isNormalSeparatedVariety (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem pullback_congr (W : BirationalSpace k K) {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : pullback W I = pullback W J := by
  funext R'
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem eq_of_isRestriction {i : K →ₐ[k] K'} {u : SeminormPoint k K'} {w w' : SeminormPoint k K} (h : BallAppending.IsRestriction i u w)
    (h' : BallAppending.IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hR : R = R' := h1.trans h1'.symm
  have hv : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst hR; subst hv; rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq

end SupremumBounds

section WeightedTaylorCoeffExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem add_mem_and_toFun_mul_le {u : SeminormPoint k K'} {R' : Subalgebra k K'} (hu : u.HasCenterOn R') {c M : ℝ} (hc : 0 ≤ c) {x y : K'}
    (hx : x ∈ R' ∧ u.v x * c ≤ M) (hy : y ∈ R' ∧ u.v y * c ≤ M) : x + y ∈ R' ∧ u.v (x + y) * c ≤ M := by
  refine ⟨Subalgebra.add_mem _ hx.1 hy.1, ?_⟩
  have h := u.add x (hu.1 hx.1) y (hu.1 hy.1)
  calc u.v (x + y) * c ≤ max (u.v x) (u.v y) * c := mul_le_mul_of_nonneg_right h hc
    _ = max (u.v x * c) (u.v y * c) := max_mul_of_nonneg _ _ hc
    _ ≤ M := max_le hx.2 hy.2

theorem degree_le_of_mem_antidiagonal {σ : Type} [DecidableEq σ] {d : σ →₀ ℕ} {p : (σ →₀ ℕ) × (σ →₀ ℕ)}
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : Finsupp.degree p.2 ≤ Finsupp.degree d := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  exact Finsupp.degree_mono le_add_self

theorem extension_weightedTaylorCoeff_le_of_le (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') {y : Subalgebra k K} {R' : Subalgebra k K'} {w : SeminormPoint k K} {u : SeminormPoint k K'}
    (hr : BallAppending.IsRestriction i u w) (hu : u.HasCenterOn R') (hyR : ∀ a ∈ y, i a ∈ R') {σ σ' : Type} [Finite σ]
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K') (hk : ∀ f ∈ y, HasCoeffsIn y (τ f))
    (hk' : ∀ f ∈ R', HasCoeffsIn R' (τ' f)) (c : σ → MvPowerSeries σ' K') (hc : HasZeroConstantCoeffIn (R' : Set K') c)
    (hs : ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f))) {P : Set K} (hP : P ⊆ y) {φ : ℕ → ℝ} (hφ : Antitone φ)
    (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ f ∈ P, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M) :
    ∀ f' ∈ spanIn R' (i '' P), ∀ d', u.v (coeff d' (τ' f')) * φ (Finsupp.degree d') ≤ M := by
  classical
  have base : ∀ f ∈ P, ∀ d', coeff d' (τ' (i f)) ∈ R' ∧ u.v (coeff d' (τ' (i f))) * φ (Finsupp.degree d') ≤ M := by
    intro f hf d'
    rw [hs f]
    have hmem := hBallTranslationProperties.deg c (mapCoeffs i (τ f)) hc d'
    set G : Set K' := {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d (mapCoeffs i (τ f))}
    have hG : G ⊆ R' := by
      rintro g ⟨d, -, rfl⟩
      rw [coeff_mapCoeffs]
      exact hyR _ (hk f (hP hf) d)
    refine ⟨spanIn_subset R' hG hmem, toFun_mul_le_of_mem_spanIn hu hG hM (hφ0 _) ?_ _ hmem⟩
    rintro g ⟨d, hd, rfl⟩
    rw [coeff_mapCoeffs, ← hr.2]
    exact (mul_le_mul_of_nonneg_left (hφ hd) (w.nonneg _)).trans (hB f hf d)
  intro f' hf'
  suffices h : ∀ d', coeff d' (τ' f') ∈ R' ∧ u.v (coeff d' (τ' f')) * φ (Finsupp.degree d') ≤ M from
    fun d' => (h d').2
  change f' ∈ Submodule.span R' (i '' P) at hf'
  induction hf' using Submodule.span_induction with
  | mem x h =>
    obtain ⟨f, hf, rfl⟩ := h
    exact base f hf
  | zero =>
    intro d'
    rw [map_zero, map_zero, toFun_zero, zero_mul]
    exact ⟨Subalgebra.zero_mem _, hM⟩
  | add x z _ _ hx hz =>
    intro d'
    rw [map_add, map_add]
    exact add_mem_and_toFun_mul_le hu (hφ0 _) (hx d') (hz d')
  | smul a x _ hx =>
    intro d'
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, coeff_mul]
    apply Finset.sum_induction _ (fun z => z ∈ R' ∧ u.v z * φ (Finsupp.degree d') ≤ M)
      (fun _ _ h1 h2 => add_mem_and_toFun_mul_le hu (hφ0 _) h1 h2) ⟨Subalgebra.zero_mem _, by rw [toFun_zero, zero_mul]; exact hM⟩
    intro p hp
    have ha : coeff p.1 (τ' a) ∈ R' := hk' a a.2 p.1
    have hb := hx p.2
    refine ⟨Subalgebra.mul_mem _ ha hb.1, ?_⟩
    rw [u.mul _ (hu.1 ha) _ (hu.1 hb.1)]
    have h1 : u.v (coeff p.1 (τ' a)) ≤ 1 := (hu.2 _ ha).1
    have h2 : φ (Finsupp.degree d') ≤ φ (Finsupp.degree p.2) := hφ (degree_le_of_mem_antidiagonal hp)
    calc u.v (coeff p.1 (τ' a)) * u.v (coeff p.2 (τ' x)) * φ (Finsupp.degree d')
        ≤ 1 * u.v (coeff p.2 (τ' x)) * φ (Finsupp.degree p.2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (u.nonneg _)) h2 (hφ0 _)
          exact mul_nonneg zero_le_one (u.nonneg _)
      _ ≤ M := by rw [one_mul]; exact hb.2

theorem weightedTaylorCoeff_le_of_extension_le (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') {y : Subalgebra k K} {R' : Subalgebra k K'} {w : SeminormPoint k K} {u : SeminormPoint k K'}
    (hr : BallAppending.IsRestriction i u w) (hu : u.HasCenterOn R') (hyR : ∀ a ∈ y, i a ∈ R') {σ σ' : Type} [Finite σ']
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K')
    (hk' : ∀ f ∈ R', HasCoeffsIn R' (τ' f)) (c : σ' → MvPowerSeries σ K') (hc : HasZeroConstantCoeffIn (R' : Set K') c)
    (hs : ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f))) {P : Set K} (hP : P ⊆ y) {φ : ℕ → ℝ} (hφ : Antitone φ)
    (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ f' ∈ spanIn R' (i '' P), ∀ d', u.v (coeff d' (τ' f')) * φ (Finsupp.degree d') ≤ M) :
    ∀ f ∈ P, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M := by
  intro f hf d
  have hfR : i f ∈ R' := hyR f (hP hf)
  have hmem := hBallTranslationProperties.deg c (τ' (i f)) hc d
  rw [← hs f, coeff_mapCoeffs] at hmem
  set G : Set K' := {g | ∃ d', Finsupp.degree d' ≤ Finsupp.degree d ∧ g = coeff d' (τ' (i f))}
  have hG : G ⊆ R' := by
    rintro g ⟨d', -, rfl⟩
    exact hk' _ hfR d'
  rw [hr.2]
  refine toFun_mul_le_of_mem_spanIn hu hG hM (hφ0 _) ?_ _ hmem
  rintro g ⟨d', hd, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hφ hd) (u.nonneg _)).trans
    (hB (i f) (mem_spanIn_of_mem R' ⟨f, hf, rfl⟩) d')

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq

end WeightedTaylorCoeffExtension

section LogTaylorTranslationExistence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_spanIn (i : K →ₐ[k] K') (y : Subalgebra k K) (x : Subalgebra k K') (G : Set K) (Q : Set K')
    (hy : ∀ a ∈ y, i a ∈ x) (hG : ∀ g ∈ G, i g ∈ spanIn x Q) : ∀ f ∈ spanIn y G, i f ∈ spanIn x Q := by
  intro f hf
  change f ∈ Submodule.span y G at hf
  change i f ∈ Submodule.span x Q
  induction hf using Submodule.span_induction with
  | mem g h => exact hG g h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a g _ hg =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have : (⟨i a, hy a a.2⟩ : x) • i g ∈ Submodule.span x Q := Submodule.smul_mem _ _ hg
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem spanIn_image_spanIn (i : K →ₐ[k] K') (y : Subalgebra k K) (x : Subalgebra k K') (G : Set K)
    (hy : ∀ a ∈ y, i a ∈ x) : spanIn x (i '' spanIn y G) = spanIn x (i '' G) := by
  apply Set.Subset.antisymm
  · intro z hz
    change z ∈ Submodule.span x (i '' spanIn y G) at hz
    change z ∈ Submodule.span x (i '' G)
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨f, hf, rfl⟩
    exact map_mem_spanIn i y x G (i '' G) hy (fun g hg => mem_spanIn_of_mem x ⟨g, hg, rfl⟩) f hf
  · intro z hz
    change z ∈ Submodule.span x (i '' G) at hz
    change z ∈ Submodule.span x (i '' spanIn y G)
    refine (Submodule.span_mono ?_) hz
    exact Set.image_mono (fun g hg => mem_spanIn_of_mem y hg)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTaylorTranslation (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (π : IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (L : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (h1 : IsLogTaylorTranslation L 1 τ) : ∀ f ∈ R, HasCoeffsIn R (τ f) := by
  obtain ⟨τ₀, h00, h01, hk⟩ := (hT K π R hR L).1 1
  have heq : τ = τ₀ := (hT K π R hR L).2 τ τ₀ h0 h00 (fun a => by rw [h1.1 a, h01.1 a])
    (fun a => by rw [h1.2.1 a, h01.2.1 a]) (fun a => by rw [h1.2.2 a, h01.2.2 a])
  subst heq
  exact hk (Subalgebra.one_mem _)

theorem exists_isLogTaylorTranslation (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (π : IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (L : LogCoordinates R (π R)) :
    ∃ τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K, (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation L 1 τ := by
  obtain ⟨τ₀, h00, h01, -⟩ := (hT K π R hR L).1 1
  exact ⟨τ₀, h00, h01⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq

end LogTaylorTranslationExistence

section TaylorCoeffWeightedBound

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_centers_of_isCube (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : GlobalPresentations.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : GlobalPresentations.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenter A.F s w) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J) {R' : Subalgebra k B.K}
    (hR' : IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u R') :
    ∃ y g, IsCenterOnBlowup A.F s w y ∧ IsLogRegular (pullback A.F.X A.F.π) y ∧ (∀ R, IsCenterOnBlowup A.F s w R → R = y) ∧ IsPoint y ∧ IsPoint R' ∧
      g ∈ y ∧ g ≠ 0 ∧ pullback A.F.X A.F.π y = spanIn y {g} ∧ R' ∈ spec (cubeChartOfGenerator i y g v N) ∧ Dominates R' (y.map i) ∧
      (∀ a ∈ y, i a ∈ R') ∧ pullback B.F.X B.F.π R' = spanIn R' {i g} ∧
      pullback B.F.X (pullbackIdeal i A.space J) R' = spanIn R' (i '' pullback A.F.X J y) ∧ pullback A.F.X J y ⊆ y := by
  have hX := hc.X_eq
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hR'n : R' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by rw [← hX]; exact hR'.1
  obtain ⟨y, hy, hdom, huniq, ⟨g, hg, hg0, hπy, hspec⟩, hpull⟩ := hCubeBlowupLiesOver i ι v N A.F qv A.pp s hs R' hR'n
  obtain ⟨w₀, -, hr₀, -, -, hcn⟩ := hQF A B i ι v N hc u hu
  rw [eq_of_isRestriction hr₀ hr] at hcn
  have hcen : ∀ R, IsCenterOnBlowup A.F s w R → R = y := fun R hR => huniq R hR.1 (hcn s hs R R' hR hR')
  obtain ⟨R₀, hR₀, hgood⟩ := hGd
  have := hcen R₀ hR₀
  subst this
  have hyR : ∀ a ∈ R₀, i a ∈ R' := fun a ha => hdom.1 (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
  have hvarY := (hN.var A.F.var hs.1).1
  have hQPa := hQP i ι v N A.F qv A.pp
  have hidl' : IsCoherentIdeal B.F.X (pullbackIdeal i A.space s) := by rw [hX]; exact (hQPa.2 s hs.1).1
  have hvarB := (hN.var B.F.var hidl').1
  refine ⟨R₀, g, hR₀, hgood, hcen, isPoint_of_mem_of_isNormalSeparatedVariety hV hvarY hR₀.1, isPoint_of_mem_of_isNormalSeparatedVariety hV hvarB hR'.1, hg, hg0, hπy, hspec, hdom, hyR,
    ?_, ?_, pullback_subset _ _ (ideal_subset_of_isCoherentIdeal hV A.F.var hJ) _⟩
  · rw [pullback_congr B.F.X hc.π_eq, hX, hpull A.F.π, hπy, spanIn_image_spanIn i R₀ R' {g} hyR, Set.image_singleton]
  · rw [hX]; exact hpull J

def TaylorCoeffWeightedBound {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (w : GlobalPresentations.SeminormPoint k K)
    (φ : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ R, IsCenterOnBlowup F s w R → ∀ (L : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K), (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation L 1 τ →
    ∀ f ∈ pullback F.X J R, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M

theorem taylorCoeffWeightedBound_pullbackIdeal (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k)
    (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hBallTranslationProperties : BallTranslationProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : GlobalPresentations.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : GlobalPresentations.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenter A.F s w) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M) (h : TaylorCoeffWeightedBound A.F s J w φ M) :
    TaylorCoeffWeightedBound B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u φ M := by
  intro R' hR' L' τ' h0' h1' f' hf' d'
  obtain ⟨y, g, hy, hgood, -, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    exists_centers_of_isCube hV hN hCubeBlowupLiesOver hQF hQP hc hs hu hr hGd J hJ hR'
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L⟩ := hgood
  obtain ⟨τ, h0, h1⟩ := exists_isLogTaylorTranslation hT _ y hpy L
  obtain ⟨⟨c, hcc, hsub⟩, -⟩ := hCubeTaylorMapsSubstitution i ι v N y (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk := hasCoeffsIn_of_isLogTaylorTranslation hT _ y hpy L τ h0 h1
  have hk' := hasCoeffsIn_of_isLogTaylorTranslation hT _ R' hpR' L' τ' h0' h1'
  rw [hJ'] at hf'
  exact extension_weightedTaylorCoeff_le_of_le hBallTranslationProperties i hr hR'.2 hyR τ τ' hk hk' c hcc hsub hPy hφ hφ0 hM (h y hy L τ h0 h1) f' hf' d'

theorem taylorCoeffWeightedBound_of_pullbackIdeal (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k) (hCubeTubeGoodOfGood : CubeTubeGoodOfGood k)
    (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hBallTranslationProperties : BallTranslationProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : GlobalPresentations.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : GlobalPresentations.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenter A.F s w) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M)
    (h : TaylorCoeffWeightedBound B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u φ M) : TaylorCoeffWeightedBound A.F s J w φ M := by
  intro R hR L τ h0 h1 f hf d
  obtain ⟨R', hR', hgood'⟩ := hCubeTubeGoodOfGood A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨y, g, -, -, hcen, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    exists_centers_of_isCube hV hN hCubeBlowupLiesOver hQF hQP hc hs hu hr hGd J hJ hR'
  have := hcen R hR
  subst this
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L'⟩ := hgood'
  obtain ⟨τ', h0', h1'⟩ := exists_isLogTaylorTranslation hT _ R' hpR' L'
  obtain ⟨-, ⟨c, hcc, hsub⟩⟩ := hCubeTaylorMapsSubstitution i ι v N R (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk' := hasCoeffsIn_of_isLogTaylorTranslation hT _ R' hpR' L' τ' h0' h1'
  refine weightedTaylorCoeff_le_of_extension_le hBallTranslationProperties i hr hR'.2 hyR τ τ' hk' c hcc hsub hPy hφ hφ0 hM ?_ f hf d
  intro f' hf' d'
  rw [← hJ'] at hf'
  exact h R' hR' L' τ' h0' h1' f' hf' d'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq

end TaylorCoeffWeightedBound

section HasseNormBallSup

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k]

noncomputable def truncationWeight (n : ℕ) : ℕ → ℝ := fun e => if e ≤ n then 1 else 0

theorem truncationWeight_antitone (n : ℕ) : Antitone (truncationWeight n) := by
  intro a b hab
  unfold truncationWeight
  by_cases hb : b ≤ n
  · rw [if_pos hb, if_pos (hab.trans hb)]
  · rw [if_neg hb]
    split_ifs <;> norm_num

theorem truncationWeight_nonneg (n e : ℕ) : 0 ≤ truncationWeight n e := by
  unfold truncationWeight
  split_ifs <;> norm_num

theorem antitone_pow_of_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Antitone (fun e : ℕ => r ^ e) :=
  fun _ _ hab => pow_le_pow_of_le_one h0 h1 hab

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem mem_upperBounds_truncatedTaylorCoeffs_iff (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) {M : ℝ} (hM : 0 ≤ M) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} ↔ TaylorCoeffWeightedBound F s J w (truncationWeight n) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    by_cases hd : Finsupp.degree d ≤ n
    · rw [truncationWeight, if_pos hd, mul_one]
      exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    · rw [truncationWeight, if_neg hd, mul_zero]
      exact hM
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
    have h := hB R hR L τ h0 h1 f hf d
    rwa [truncationWeight, if_pos hd, mul_one] at h

theorem mem_upperBounds_powWeightedTaylorCoeffs_iff (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (r : ℝ) (w : GlobalPresentations.SeminormPoint k K) (M : ℝ) :
    M ∈ upperBounds {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d} ↔ TaylorCoeffWeightedBound F s J w (fun e => r ^ e) M := by
  constructor
  · intro hub R hR L τ h0 h1 f hf d
    exact hub ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  · rintro hB t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
    exact hB R hR L τ h0 h1 f hf d

theorem zero_mem_pullback (W : BirationalSpace k K) (J : IdealSheaf k K) (R : Subalgebra k K) : (0 : K) ∈ pullback W J R :=
  Submodule.zero_mem (Submodule.span R _)

theorem truncatedTaylorCoeffs_nonempty (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K}
    (hR : IsCenterOnBlowup F s w R) (hg : IsLogRegular (pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_isLogTaylorTranslation hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pullback _ _ _, 0, by simp, rfl⟩

theorem powWeightedTaylorCoeffs_nonempty (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (r : ℝ) (w : GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K}
    (hR : IsCenterOnBlowup F s w R) (hg : IsLogRegular (pullback F.X F.π) R) (hp : IsPoint R) :
    {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}.Nonempty := by
  obtain ⟨L⟩ := hg
  obtain ⟨τ, h0, h1⟩ := exists_isLogTaylorTranslation hT _ R hp L
  exact ⟨_, R, hR, L, τ, h0, h1, 0, zero_mem_pullback _ _ _, 0, rfl⟩

theorem truncatedTaylorCoeffs_nonneg (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, hd, rfl⟩
  exact w.nonneg _

theorem powWeightedTaylorCoeffs_nonneg (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) {r : ℝ} (hr : 0 ≤ r) (w : GlobalPresentations.SeminormPoint k K) :
    ∀ t ∈ {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
      ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}, 0 ≤ t := by
  rintro t ⟨R, hR, L, τ, h0, h1, f, hf, d, rfl⟩
  exact mul_nonneg (w.nonneg _) (pow_nonneg hr _)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeHasseNormBallSupEq_of_taylorMapExistsUniqueAtPoint (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k)
    (hCubeTubeGoodOfGood : CubeTubeGoodOfGood k) (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hBallTranslationProperties : BallTranslationProperties k) : CubeHasseNormBallSupEq k := by
  intro A B i ι _ v N hc s hs u hu w hr hGd J hJ
  obtain ⟨R, hR, hgood⟩ := hGd
  have hGd : IsLogRegularAtCenter A.F s w := ⟨R, hR, hgood⟩
  have hpR : IsPoint R := isPoint_of_mem_of_isNormalSeparatedVariety hV (hN.var A.F.var hs.1).1 hR.1
  obtain ⟨R', hR', hgood'⟩ := hCubeTubeGoodOfGood A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨-, -, -, -, -, -, hpR', -⟩ := exists_centers_of_isCube hV hN hCubeBlowupLiesOver hQF hQP hc hs hu hr hGd J hJ.1 hR'
  have hiff : ∀ φ : ℕ → ℝ, Antitone φ → (∀ e, 0 ≤ φ e) → ∀ M, 0 ≤ M →
      (TaylorCoeffWeightedBound B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u φ M ↔ TaylorCoeffWeightedBound A.F s J w φ M) := fun φ hφ hφ0 M hM =>
    ⟨taylorCoeffWeightedBound_of_pullbackIdeal hV hN hCubeBlowupLiesOver hQF hQP hCubeTaylorMapsSubstitution hCubeTubeGoodOfGood hT hBallTranslationProperties hc hs hu hr hGd J hJ.1 hφ hφ0 hM,
      taylorCoeffWeightedBound_pullbackIdeal hV hN hCubeBlowupLiesOver hQF hQP hCubeTaylorMapsSubstitution hT hBallTranslationProperties hc hs hu hr hGd J hJ.1 hφ hφ0 hM⟩
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · show sSup _ = sSup _
    refine sSup_eq_of_nonneg_upperBounds_iff (truncatedTaylorCoeffs_nonempty hT B.F _ _ n u hR' hgood' hpR') (truncatedTaylorCoeffs_nonempty hT A.F s J n w hR hgood hpR)
      (truncatedTaylorCoeffs_nonneg B.F _ _ n u) (truncatedTaylorCoeffs_nonneg A.F s J n w) (fun M hM => ?_)
    exact (mem_upperBounds_truncatedTaylorCoeffs_iff B.F _ _ n u hM).trans
      ((hiff _ (truncationWeight_antitone n) (truncationWeight_nonneg n) M hM).trans (mem_upperBounds_truncatedTaylorCoeffs_iff A.F s J n w hM).symm)
  · show sSup _ = sSup _
    refine sSup_eq_of_nonneg_upperBounds_iff (powWeightedTaylorCoeffs_nonempty hT B.F _ _ r u hR' hgood' hpR') (powWeightedTaylorCoeffs_nonempty hT A.F s J r w hR hgood hpR)
      (powWeightedTaylorCoeffs_nonneg B.F _ _ hr0 u) (powWeightedTaylorCoeffs_nonneg A.F s J hr0 w) (fun M hM => ?_)
    exact (mem_upperBounds_powWeightedTaylorCoeffs_iff B.F _ _ r u M).trans
      ((hiff _ (antitone_pow_of_le_one hr0 hr1) (fun e => pow_nonneg hr0 e) M hM).trans (mem_upperBounds_powWeightedTaylorCoeffs_iff A.F s J r w M).symm)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end HasseNormBallSup
