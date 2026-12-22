module

public import Desingularization.LogResolution.IsometricExtensions.LinearTaylorCoefficient
public import Desingularization.LogResolution.IsometricExtensions.JacobianConstantCoeff
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
public import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds

@[expose] public section

section FlattenFiberCoeff

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

lemma combineExponents_eq_zero_iff (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : combineExponents hj J I = 0 ↔ J = 0 ∧ I = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← baseExponent_combineExponents hj J I, h]; ext m; rfl
    · rw [← verticalExponent_combineExponents hj J I, h]; ext m; rfl
  · rintro ⟨rfl, rfl⟩
    simp [combineExponents]

lemma fiberCoeff_one (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (1 : MvPowerSeries (Fin n) P) I = if I = 0 then 1 else 0 := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_one]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_one]
    simp only [combineExponents_eq_zero_iff, and_true]
  · rw [if_neg hI, map_zero, if_neg]
    intro h; exact hI ((combineExponents_eq_zero_iff hj J I).1 h).2

lemma fiberCoeff_zero (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : DeckTransformations.fiberCoeff hj (0 : MvPowerSeries (Fin n) P) I = 0 := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_neg (f : MvPowerSeries (Fin n) P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (-f) I = -DeckTransformations.fiberCoeff hj f I := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_rename (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (rename (baseEmbedding hj) f) I = if I = 0 then f else 0 := by
  ext J
  rw [coeff_fiberCoeff]
  split_ifs with h
  · subst h
    rw [combineExponents_zero, coeff_embDomain_rename]
  · rw [coeff_rename_of_not_isBaseExponent hj, map_zero]
    intro hB
    apply h
    ext l
    have := hB l.1 l.2
    rw [combineExponents_apply_frameIndex] at this
    simp [this]

lemma fiberCoeff_formalPartialDeriv_frameIndex (f : MvPowerSeries (Fin n) P) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    DeckTransformations.fiberCoeff hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l.1 f) 0 = DeckTransformations.fiberCoeff hj f (Finsupp.single l 1) := by
  ext J
  rw [coeff_fiberCoeff, coeff_fiberCoeff, coeff_formalPartialDeriv]
  have h1 : (combineExponents hj J 0) l.1 = 0 := by rw [combineExponents_apply_frameIndex]; rfl
  rw [h1, zero_add, Nat.cast_one, one_mul]
  congr 1
  rw [show Finsupp.single l.1 1 = combineExponents hj 0 (Finsupp.single l 1) by
    ext m
    by_cases hm : (m : ℕ) < j
    · have : m = Fin.castLE hj ⟨m, hm⟩ := rfl
      rw [this, combineExponents_apply_castLE, Finsupp.single_apply, if_neg]
      · rfl
      · intro h; have := congrArg Fin.val h; simp at this; have := l.2; omega
    · have : m = (⟨m, not_lt.1 hm⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
      rw [this, combineExponents_apply_frameIndex, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩, combineExponents_add, add_zero, zero_add]

lemma fiberCoeff_formalPartialDeriv_base (f : MvPowerSeries (Fin n) P) (b : Fin j) :
    DeckTransformations.fiberCoeff hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (Fin.castLE hj b) f) 0 = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (DeckTransformations.fiberCoeff hj f 0) := by
  ext J
  rw [coeff_fiberCoeff, coeff_formalPartialDeriv, coeff_formalPartialDeriv, coeff_fiberCoeff, combineExponents_apply_castLE]
  congr 2
  rw [show Finsupp.single (Fin.castLE hj b) 1 = combineExponents hj (Finsupp.single b 1) 0 by
    rw [combineExponents_zero, Finsupp.embDomain_single]; rfl, combineExponents_add, add_zero]

end

section
variable {n j : ℕ} (hj : j ≤ n) {P Q : Type u} [NormedField P] [CommRing Q]

lemma baseExponent_zero : baseExponent hj (0 : Fin n →₀ ℕ) = 0 := by ext m; rfl
lemma verticalExponent_zero : verticalExponent j (0 : Fin n →₀ ℕ) = 0 := by ext m; rfl

lemma coeff_rename_baseEmbedding_of_isBaseExponent (f : MvPowerSeries (Fin j) Q) {K : Fin n →₀ ℕ} (hK : IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = coeff (baseExponent hj K) f := by
  conv_lhs => rw [← embDomain_baseExponent hj hK]
  exact coeff_embDomain_rename _ _ _

lemma coeff_rename_baseEmbedding_eq_zero_of_not_isBaseExponent (f : MvPowerSeries (Fin j) Q) {K : Fin n →₀ ℕ} (hK : ¬ IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = 0 :=
  coeff_rename_eq_zero _ _ (fun h => hK ((mem_range_mapDomain_iff_isBaseExponent hj K).1 h))

variable (R : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (φ : R →+* MvPowerSeries (Fin j) Q)

def fiberCoeffSubring : Subring (MvPowerSeries (Fin n) P) where
  carrier := {f | ∀ I, DeckTransformations.fiberCoeff hj f I ∈ R}
  mul_mem' := by
    intro f g hf hg I
    show DeckTransformations.fiberCoeff hj (f * g) I ∈ R
    rw [fiberCoeff_mul_eq_sum_antidiagonal]
    exact Subring.sum_mem _ fun x _ => R.mul_mem (hf _) (hg _)
  one_mem' := by
    intro I
    show DeckTransformations.fiberCoeff hj 1 I ∈ R
    rw [fiberCoeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := by
    intro f g hf hg I
    show DeckTransformations.fiberCoeff hj (f + g) I ∈ R
    rw [fiberCoeff_add]; exact R.add_mem (hf I) (hg I)
  zero_mem' := by
    intro I
    show DeckTransformations.fiberCoeff hj 0 I ∈ R
    rw [fiberCoeff_zero]; exact R.zero_mem
  neg_mem' := by
    intro f hf I
    show DeckTransformations.fiberCoeff hj (-f) I ∈ R
    rw [fiberCoeff_neg]; exact R.neg_mem (hf I)

variable {R}

noncomputable def fiberCoeff (f : fiberCoeffSubring hj R) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : R := ⟨Desingularization.LogResolution.DeckTransformations.fiberCoeff hj f I, f.2 I⟩

noncomputable def flatten (f : fiberCoeffSubring hj R) : MvPowerSeries (Fin n) Q :=
  fun K => coeff (baseExponent hj K) (φ (fiberCoeff hj f (verticalExponent j K)))

lemma coeff_flatten (f : fiberCoeffSubring hj R) (K : Fin n →₀ ℕ) :
    coeff K (flatten hj φ f) = coeff (baseExponent hj K) (φ (fiberCoeff hj f (verticalExponent j K))) := rfl

lemma fiberCoeff_mul (f g : fiberCoeffSubring hj R) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, fiberCoeff hj f x.1 * fiberCoeff hj g x.2 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finset_sum]
  simp only [fiberCoeff, Subring.coe_mul]
  rw [fiberCoeff_mul_eq_sum_antidiagonal]

noncomputable def flattenRingHom : fiberCoeffSubring hj R →+* MvPowerSeries (Fin n) Q where
  toFun := flatten hj φ
  map_one' := by
    classical
    ext K
    rw [coeff_flatten, coeff_one]
    have h1 : fiberCoeff hj (1 : fiberCoeffSubring hj R) (verticalExponent j K) = if verticalExponent j K = 0 then 1 else 0 := by
      apply Subtype.ext
      simp only [fiberCoeff]
      rw [show ((1 : fiberCoeffSubring hj R) : MvPowerSeries (Fin n) P) = 1 from rfl, fiberCoeff_one]
      split_ifs <;> rfl
    rw [h1]
    by_cases hv : verticalExponent j K = 0
    · rw [if_pos hv, map_one, coeff_one]
      congr 1
      apply propext
      constructor
      · intro hu; rw [← combineExponents_baseExponent_verticalExponent hj K, hu, hv]; simp [combineExponents]
      · intro hK; rw [hK]; exact baseExponent_zero hj
    · rw [if_neg hv, map_zero, map_zero, if_neg]
      intro hK; apply hv; rw [hK]; exact verticalExponent_zero
  map_mul' f g := by
    ext K
    rw [coeff_flatten, coeff_mul, sum_antidiagonal_eq_sum_base_vertical hj K
      (fun a b => coeff a (flatten hj φ f) * coeff b (flatten hj φ g)), fiberCoeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, coeff_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [coeff_flatten, coeff_flatten, baseExponent_combineExponents, verticalExponent_combineExponents, baseExponent_combineExponents, verticalExponent_combineExponents]
  map_zero' := by
    ext K
    rw [coeff_flatten]
    have : fiberCoeff hj (0 : fiberCoeffSubring hj R) (verticalExponent j K) = 0 := Subtype.ext (fiberCoeff_zero hj _)
    rw [this, map_zero, map_zero, map_zero]
  map_add' f g := by
    ext K
    rw [map_add, coeff_flatten, coeff_flatten, coeff_flatten]
    have : fiberCoeff hj (f + g) (verticalExponent j K) = fiberCoeff hj f (verticalExponent j K) + fiberCoeff hj g (verticalExponent j K) :=
      Subtype.ext (fiberCoeff_add hj _ _ _)
    rw [this, map_add, map_add]

lemma flattenRingHom_apply (f : fiberCoeffSubring hj R) : flattenRingHom hj φ f = flatten hj φ f := rfl

lemma rename_mem_fiberCoeffSubring {β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : β ∈ R) : rename (baseEmbedding hj) β ∈ fiberCoeffSubring hj R := by
  intro I
  show DeckTransformations.fiberCoeff hj _ I ∈ R
  rw [fiberCoeff_rename]; split_ifs
  · exact hβ
  · exact R.zero_mem

lemma flattenRingHom_rename {β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : β ∈ R) :
    flattenRingHom hj φ ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj hβ⟩ = rename (baseEmbedding hj) (φ ⟨β, hβ⟩) := by
  ext K
  rw [flattenRingHom_apply, coeff_flatten]
  by_cases hK : IsBaseExponent (j := j) K
  · rw [coeff_rename_baseEmbedding_of_isBaseExponent hj _ hK]
    have hv : verticalExponent j K = 0 := by ext l; exact hK l.1 l.2
    congr 2
    apply Subtype.ext
    simp only [fiberCoeff]
    rw [hv, fiberCoeff_rename, if_pos rfl]
  · rw [coeff_rename_baseEmbedding_eq_zero_of_not_isBaseExponent hj _ hK]
    have hv : verticalExponent j K ≠ 0 := by
      intro hv; apply hK; intro x hx
      have := congrArg (fun I => I ⟨x, hx⟩) hv
      simpa [verticalExponent_apply] using this
    have : fiberCoeff hj ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj hβ⟩ (verticalExponent j K) = 0 := by
      apply Subtype.ext
      simp only [fiberCoeff]
      rw [fiberCoeff_rename, if_neg hv]; rfl
    rw [this, map_zero, map_zero]

lemma coeff_single_flattenRingHom_base (f : fiberCoeffSubring hj R) (b : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj b) 1) (flattenRingHom hj φ f) =
      coeff (Finsupp.single b 1) (φ (fiberCoeff hj f 0)) := by
  rw [flattenRingHom_apply, coeff_flatten]
  have h1 : baseExponent hj (Finsupp.single (Fin.castLE hj b) 1) = Finsupp.single b 1 := baseExponent_single hj b 1
  have h2 : verticalExponent j (Finsupp.single (Fin.castLE hj b) 1) = 0 := by
    ext l
    rw [verticalExponent_apply, Finsupp.single_apply, if_neg]
    · rfl
    · intro h; have := congrArg Fin.val h; have := l.2; simp at *; omega
  rw [h1, h2]

lemma coeff_single_flattenRingHom_frameIndex (f : fiberCoeffSubring hj R) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    coeff (Finsupp.single l.1 1) (flattenRingHom hj φ f) =
      constantCoeff (φ (fiberCoeff hj f (Finsupp.single l 1))) := by
  rw [flattenRingHom_apply, coeff_flatten, ← coeff_zero_eq_constantCoeff_apply]
  have h1 : baseExponent hj (Finsupp.single l.1 1) = 0 := by
    ext m
    rw [baseExponent_apply, Finsupp.single_apply, if_neg]
    · rfl
    · intro h; have := congrArg Fin.val h; have := l.2; have := m.2; simp at *; omega
  have h2 : verticalExponent j (Finsupp.single l.1 1) = Finsupp.single l 1 := by
    ext l'
    rw [verticalExponent_apply, Finsupp.single_apply, Finsupp.single_apply]
    congr 1
    exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  rw [h1, h2]

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end FlattenFiberCoeff

section GenericTaylorMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] {L : Type u} [Field L] [Algebra k L]
  {n j : ℕ} (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] [Algebra k Q]

noncomputable abbrev boundedSubring : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.O.toSubring

noncomputable def coeffTaylorMap (ξ : G.E →+* Q) : boundedSubring G →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
  ((map ξ).comp G.taylor).comp (G.ψ.comp
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl })

lemma coeffTaylorMap_apply (ξ : G.E →+* Q) (x : boundedSubring G) : coeffTaylorMap G ξ x = map ξ (G.taylor (G.ψ ⟨x.1, x.2⟩)) := rfl

lemma hasBoundedCoeffs_fiberCoeff {f : MvPowerSeries (Fin n) P} {C : ℝ} (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.fiberCoeff hj f I) := ⟨C, fun J => by rw [coeff_fiberCoeff]; exact hf _⟩

lemma supNorm_fiberCoeff_le {f : MvPowerSeries (Fin n) P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (DeckTransformations.fiberCoeff hj f I) ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC fun J => by rw [coeff_fiberCoeff]; exact hf _

variable (η : L →ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hctr : IsContractingPolydisc ⊥ η Φ)
include hctr

lemma mem_fiberCoeffSubring (h : L) : Φ h ∈ fiberCoeffSubring hj (boundedSubring G) := fun I =>
  (G.O_eq _).2 (hasBoundedCoeffs_fiberCoeff hj (hctr.contr h) I)

variable (ξ : G.E →+* Q)
  (hξk : ∀ c : k, ξ (G.ψ (algebraMap P G.O (algebraMap k P c))) = algebraMap k Q c)

noncomputable def genericTaylorMap (hac : IsAlgClosed P) : L →ₐ[k] MvPowerSeries (Fin n) Q :=
  { toRingHom := (flattenRingHom hj (coeffTaylorMap G ξ)).comp (Φ.toRingHom.codRestrict (fiberCoeffSubring hj (boundedSubring G)) (mem_fiberCoeffSubring hj G η Φ hctr))
    commutes' := by
      intro c
      have h1 : Φ (algebraMap k L c) = rename (baseEmbedding hj) (C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, rename_C]
      have hC : (C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ boundedSubring G := (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      have h2 : (Φ.toRingHom.codRestrict (fiberCoeffSubring hj (boundedSubring G)) (mem_fiberCoeffSubring hj G η Φ hctr)) (algebraMap k L c) =
          ⟨rename (baseEmbedding hj) (C (algebraMap k P c)), rename_mem_fiberCoeffSubring hj hC⟩ := Subtype.ext h1
      have h3 : (⟨(C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hC⟩ : G.O) =
          algebraMap P G.O (algebraMap k P c) :=
        Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C _ _ _).symm
      show flattenRingHom hj (coeffTaylorMap G ξ) _ = _
      rw [h2, flattenRingHom_rename hj (coeffTaylorMap G ξ) hC, coeffTaylorMap_apply]
      show rename (baseEmbedding hj) (map ξ (G.taylor (G.ψ ⟨(C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hC⟩))) = _
      rw [h3, taylor_embedding_algebraMap hac, map_C, hξk, rename_C, MvPowerSeries.algebraMap_apply] }

lemma genericTaylorMap_apply (hac : IsAlgClosed P) (h : L) :
    genericTaylorMap hj G η Φ hctr ξ hξk hac h = flattenRingHom hj (coeffTaylorMap G ξ) ⟨Φ h, mem_fiberCoeffSubring hj G η Φ hctr h⟩ := rfl

lemma coeff_genericTaylorMap (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    coeff K (genericTaylorMap hj G η Φ hctr ξ hξk hac h) = ξ (coeff (baseExponent hj K)
      (G.taylor (G.ψ ⟨DeckTransformations.fiberCoeff hj (Φ h) (verticalExponent j K), mem_fiberCoeffSubring hj G η Φ hctr h (verticalExponent j K)⟩))) := by
  rw [genericTaylorMap_apply, flattenRingHom_apply, coeff_flatten, coeffTaylorMap_apply, coeff_map]; rfl

lemma genericTaylorMap_rename (hac : IsAlgClosed P) (h : L) (β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβ : β ∈ G.O)
    (hh : Φ h = rename (baseEmbedding hj) β) :
    genericTaylorMap hj G η Φ hctr ξ hξk hac h = rename (baseEmbedding hj) (map ξ (G.taylor (G.ψ ⟨β, hβ⟩))) := by
  rw [genericTaylorMap_apply]
  have : (⟨Φ h, mem_fiberCoeffSubring hj G η Φ hctr h⟩ : fiberCoeffSubring hj (boundedSubring G)) =
      ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj (R := boundedSubring G) hβ⟩ := Subtype.ext hh
  rw [this, flattenRingHom_rename hj (coeffTaylorMap G ξ) hβ, coeffTaylorMap_apply]

variable (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
include hξ

lemma norm_coeff_genericTaylorMap_le (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    ‖coeff K (genericTaylorMap hj G η Φ hctr ξ hξk hac h)‖ ≤ ‖η h‖ := by
  rw [coeff_genericTaylorMap, hξ]
  refine (G.norm_coeff_taylor_le _ _).trans ?_
  rw [G.iso]
  exact supNorm_fiberCoeff_le hj (norm_nonneg _) (hctr.contr h) _

lemma norm_constantCoeff_genericTaylorMap (hac : IsAlgClosed P) (h : L) :
    ‖constantCoeff (genericTaylorMap hj G η Φ hctr ξ hξk hac h)‖ = ‖η h‖ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_genericTaylorMap, hξ, baseExponent_zero, coeff_zero_eq_constantCoeff_apply,
    G.constantCoeff_taylor, G.iso]
  apply le_antisymm (supNorm_fiberCoeff_le hj (norm_nonneg _) (hctr.contr h) _)
  have h0 : coeff 0 (DeckTransformations.fiberCoeff hj (Φ h) (verticalExponent j 0)) = η h := by
    rw [coeff_fiberCoeff, verticalExponent_zero, show combineExponents hj (0 : Fin j →₀ ℕ) 0 = 0 by simp [combineExponents],
      coeff_zero_eq_constantCoeff_apply, hctr.const]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj (hctr.contr h) (verticalExponent j 0)) 0
  rw [h0] at this
  exact this

omit hξ in
lemma killCompl_formalPartialDeriv_mem_boundedSubalgebra (h : L) (c : Fin n) : killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h)) ∈ G.O := by
  refine (G.O_eq _).2 ⟨‖η h‖, fun J => ?_⟩
  rw [coeff_killCompl, coeff_formalPartialDeriv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)).trans
    (hctr.contr h _)

omit hξ in
lemma coeff_single_genericTaylorMap (hac : IsAlgClosed P) (h : L) (c : Fin n) :
    coeff (Finsupp.single c 1) (genericTaylorMap hj G η Φ hctr ξ hξk hac h) =
      ξ (G.ψ ⟨killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h)), killCompl_formalPartialDeriv_mem_boundedSubalgebra hj G η Φ hctr h c⟩) := by
  by_cases hc : (c : ℕ) < j
  · have hcb : c = Fin.castLE hj ⟨c, hc⟩ := rfl
    have hmem0 := mem_fiberCoeffSubring hj G η Φ hctr h 0
    have hpd : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (⟨c, hc⟩ : Fin j) (DeckTransformations.fiberCoeff hj (Φ h) 0) ∈ G.O := by
      rw [← fiberCoeff_formalPartialDeriv_base, fiberCoeff_zero_eq_killCompl, ← hcb]; exact killCompl_formalPartialDeriv_mem_boundedSubalgebra hj G η Φ hctr h c
    rw [genericTaylorMap_apply]
    conv_lhs => rw [hcb]
    rw [coeff_single_flattenRingHom_base, coeffTaylorMap_apply, coeff_map]
    erw [coeff_single_taylor_embedding hac G ⟨DeckTransformations.fiberCoeff hj (Φ h) 0, hmem0⟩ ⟨c, hc⟩ hpd]
    congr 2
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (⟨c, hc⟩ : Fin j) (DeckTransformations.fiberCoeff hj (Φ h) 0) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h))
    rw [← fiberCoeff_formalPartialDeriv_base, fiberCoeff_zero_eq_killCompl, ← hcb]
  · set l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j := ⟨c, not_lt.1 hc⟩
    have hcl : c = l.1 := rfl
    rw [genericTaylorMap_apply]
    conv_lhs => rw [hcl]
    rw [coeff_single_flattenRingHom_frameIndex, coeffTaylorMap_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor]
    congr 2
    apply Subtype.ext
    show DeckTransformations.fiberCoeff hj (Φ h) (Finsupp.single l 1) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h))
    rw [← fiberCoeff_formalPartialDeriv_frameIndex, fiberCoeff_zero_eq_killCompl]

noncomputable def linearTermMatrix (t' : Fin n → L) : Matrix (Fin n) (Fin n) G.O :=
  Matrix.of fun a c => ⟨killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ (t' a))), killCompl_formalPartialDeriv_mem_boundedSubalgebra hj G η Φ hctr (t' a) c⟩

omit hξ in
lemma jacobianAtOrigin_genericTaylorMap (hac : IsAlgClosed P) (t' : Fin n → L) :
    jacobianAtOrigin (fun a => genericTaylorMap hj G η Φ hctr ξ hξk hac (t' a)) = ξ (G.ψ (linearTermMatrix hj G η Φ hctr t').det) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a c
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, linearTermMatrix]
  exact coeff_single_genericTaylorMap hj G η Φ hctr ξ hξk hac (t' a) c

omit hξ in
lemma coe_det_linearTermMatrix (t' : Fin n → L) :
    ((linearTermMatrix hj G η Φ hctr t').det : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Φ (t' a)) := by
  have h1 : ((linearTermMatrix hj G η Φ hctr t').det : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = G.O.val (linearTermMatrix hj G η Φ hctr t').det := rfl
  rw [h1, AlgHom.map_det]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [AlgHom.map_det]
  rfl

lemma norm_jacobianAtOrigin_le_genericTaylorMap (hac : IsAlgClosed P) (t' : Fin n → L) :
    ‖jacobianAtOrigin (fun a => Φ (t' a))‖ ≤ ‖jacobianAtOrigin (fun a => genericTaylorMap hj G η Φ hctr ξ hξk hac (t' a))‖ := by
  rw [jacobianAtOrigin_genericTaylorMap, hξ, G.iso, coe_det_linearTermMatrix]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Φ (t' a))) := by
    rw [← coe_det_linearTermMatrix hj G η Φ hctr t']; exact (G.O_eq _).1 (linearTermMatrix hj G η Φ hctr t').det.2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_jacobian] at this
  exact this

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end GenericTaylorMap

section PolydiscAutomorphismOfFiberSystem

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ}

theorem exists_polydiscAutomorphism_comp_eq_map_of_isFiberSystem (hV : FiberSystemBaseChangeAndVolume k p) (hH : FiberSystemHomogeneous k)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n j : ℕ} (hj : j ≤ n) (t' : Fin n → L)
    (hsep : IsRelativePBasis (⊥ : IntermediateField k L) t') (η : L →ₐ[k] P)
    (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hfib : IsFiberSystem ⊥ t' η Φ) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (b : Fin j → L) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (β m))
    (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m)).det ≠ 0)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (hac : IsAlgClosed Q)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ x, ‖g x‖ = ‖x‖) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧
      (∀ m, constantCoeff (τ m) = a m) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (β m)) = map (g : Q →+* Q) (map i (β m))) ∧
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i (β m))‖ =
        ‖(Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m)).det‖ := by
  classical
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hsph
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := isLargeValuedField_of_isometry hP i hi hac hsph honto
  let iA : P →ₐ[k] Q := { i with commutes' := fun c => rfl }
  have hiA : IsIsometric (iA : P → Q) := hi
  obtain ⟨Ψ', hΨ'eq, hΨ'fib⟩ := (hV L P n ⊥ t' η Φ hP hsep hfib hSm).1 Q iA hiA
  obtain ⟨-, hpt⟩ := hH L Q n ⊥ t' (iA.comp η) Ψ' hQ hsep hΨ'fib
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η iA hi hSm)
  set a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0 with ha'
  have ha'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
    intro l
    simp only [ha']
    split_ifs
    · exact ha _
    · simp
  obtain ⟨g, τ, Ψa, hg, -, hτ, hτc, hτΨ, -, -⟩ := hpt a' ha'D
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hg
  set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (β m) with hβQ
  have hβQb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := by
    intro m
    obtain ⟨C, hC⟩ := hβb m
    refine ⟨C, fun I => ?_⟩
    simp only [hβQ, coeff_map, hi]
    exact hC I
  have hΨb : ∀ m, Ψ' (b m) = rename (baseEmbedding hj) (βQ m) := fun m => by
    rw [hΨ'eq, hβ, hβQ, rename_map]; rfl
  have hcmp : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) (βQ m)) =
      rename (baseEmbedding hj) (map (g : Q →+* Q) (βQ m)) := fun m => by
    have := hτΨ (b m)
    rw [hΨb] at this
    rw [this]
    simp only [hβQ, rename_map]
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun l => killCompl (baseEmbedding hj) (τ (baseEmbedding hj l)) with hτ'
  have hτ'c : ∀ l, constantCoeff (τ' l) = a l := by
    intro l
    rw [hτ', constantCoeff_killCompl, hτc]
    simp only [ha']
    rw [dif_pos (show ((baseEmbedding hj l : Fin n) : ℕ) < j from l.2)]; rfl
  set T : Matrix (Fin n) (Fin n) Q := Matrix.of fun l c => coeff (Finsupp.single c 1) (τ l) with hT
  have hTint : ∀ l c, ‖T l c‖ ≤ 1 := fun l c => (hτ.1 l).1 _
  have hdT : ‖T.det‖ = 1 := by rw [hT, ← constantCoeff_jacobian]; exact hτ.2
  set Dβ : Matrix (Fin j) (Fin j) P := Matrix.of fun m l => coeff (Finsupp.single l 1) (β m) with hDβ
  set A : Matrix (Fin j) (Fin j) Q := Matrix.of fun m l => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (βQ m)) with hA
  set B : Matrix (Fin j) (Fin j) Q := Matrix.of fun m l => g (coeff (Finsupp.single l 1) (βQ m)) with hB
  have hBdet : B.det = ((g : Q →+* Q).comp i) Dβ.det := by
    rw [RingHom.map_det]
    congr 1
    try (ext m l; simp [hB, hDβ, hβQ, coeff_map])
  have hBne : B.det ≠ 0 := by
    rw [hBdet]; exact (map_ne_zero _).2 hlin
  have hτint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) := fun m => (hτ.1 m).1
  have hτlt : ∀ m, ‖constantCoeff (τ m)‖ < 1 := fun m => (hτ.1 m).2
  have hca : (fun m => constantCoeff (τ (baseEmbedding hj m))) = a := by
    funext m
    rw [hτc]; simp only [ha']; rw [dif_pos (show ((baseEmbedding hj m : Fin n) : ℕ) < j from m.2)]; rfl
  have H : ∀ m (c : Fin n), ∑ l, A m l * T (baseEmbedding hj l) c =
      if h : (c : ℕ) < j then B m ⟨c, h⟩ else 0 := by
    intro m c
    have h1 := coeff_single_one_comp_rename hj τ hτint hτlt (hβQb m) c
    rw [hca, hcmp m, coeff_single_rename_baseEmbedding] at h1
    simp only [hA, hT, Matrix.of_apply]
    rw [← h1]
    simp only [hB, Matrix.of_apply]
    split_ifs <;> simp [coeff_map]
  obtain ⟨hu, hdet⟩ := det_mul_det_submatrix_eq_of_block_triangular hj A B T hTint hdT hBne H
  refine ⟨g.toRingEquiv, τ', hgiso, ⟨fun l => ⟨fun I => ?_, ?_⟩, ?_⟩, hτ'c, fun m => ?_, ?_⟩
  · rw [hτ', coeff_killCompl]; exact hτint _ _
  · rw [hτ'c]; exact ha l
  · rw [constantCoeff_jacobian]
    convert hu using 3
    ext a' b'
    simp only [Matrix.of_apply, Matrix.submatrix_apply, hT, hτ']
    exact coeff_single_killCompl_baseEmbedding hj _ _
  · have := congrArg (killCompl (baseEmbedding hj)) (hcmp m)
    rw [killCompl_comp_rename, killCompl_rename] at this
    exact this
  · rw [evalTsum_jacobian _ hβQb ha]
    have h2 : ‖A.det‖ * ‖(T.submatrix (baseEmbedding hj) (baseEmbedding hj)).det‖ = ‖B.det‖ := by rw [← norm_mul, hdet]
    rw [hu, mul_one] at h2
    show ‖A.det‖ = _
    rw [h2, hBdet, RingHom.comp_apply]
    erw [hgiso]
    rw [hi]

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

end PolydiscAutomorphismOfFiberSystem

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ}

theorem exists_isConjugatePair_taylor_of_isFiberSystem [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] (hV : FiberSystemBaseChangeAndVolume k p) (hU : IsometryExtends.{u})
    (hBE : ExistsBigIsometricExtension k)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n j : ℕ} (hj : j ≤ n) (t' : Fin n → L)
    (hsep : IsRelativePBasis (⊥ : IntermediateField k L) t') (η : L →ₐ[k] P)
    (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hfib : IsFiberSystem ⊥ t' η Φ) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (b : Fin j → L) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det ≠ 0) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
      (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧
      (∀ m, constantCoeff (τ m) = 0) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
        (fun m => map ξ (G.taylor (G.ψ (β m)))) ∅ ∅ := by
  classical
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hac : IsAlgClosed P := hP.ac
  letI : Algebra k G.E := ((G.ψ.comp (algebraMap P G.O)).comp (algebraMap k P)).toAlgebra
  have hψC : ∀ x : P, ‖G.ψ (algebraMap P G.O x)‖ = ‖x‖ := by
    intro x
    rw [G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) x) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k G.E c‖ = 1 := fun c hc => by
    show ‖G.ψ (algebraMap P G.O (algebraMap k P c))‖ = 1
    rw [hψC]; exact hP.triv c hc
  obtain ⟨Q, _, _, _, ξA, hQ, hξA, hcard⟩ :=
    hBE G.E htriv (max Cardinal.aleph0 (Cardinal.mk L))
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  set ξ : G.E →+* Q := (ξA : G.E →+* Q) with hξdef
  have hξ : ∀ x, ‖ξ x‖ = ‖x‖ := hξA
  have hξk : ∀ c : k, ξ (G.ψ (algebraMap P G.O (algebraMap k P c))) = algebraMap k Q c :=
    fun c => ξA.commutes c
  set i : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hidef
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    rw [hidef, RingHom.comp_apply, RingHom.comp_apply, hξ, hψC]
  let iA : P →ₐ[k] Q := { i with commutes' := hξk }
  have hctr := hfib.ctr
  set Φ₁ := genericTaylorMap hj G η Φ hctr ξ hξk hac with hΦ₁
  let η₁ : L →ₐ[k] Q :=
    { (constantCoeff : MvPowerSeries (Fin n) Q →+* Q).comp Φ₁.toRingHom with
      commutes' := fun c => by
        show constantCoeff (Φ₁ (algebraMap k L c)) = _
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  have hη₁ : ∀ h, η₁ h = constantCoeff (Φ₁ h) := fun h => rfl
  have hη₁n : ∀ h, ‖η₁ h‖ = ‖η h‖ := fun h => norm_constantCoeff_genericTaylorMap hj G η Φ hctr ξ hξk hξ hac h
  have hctr1 : IsContractingPolydisc ⊥ η₁ Φ₁ := by
    refine ⟨fun h => rfl, fun h I => ?_, fun x hx => ?_⟩
    · rw [hη₁n]; exact norm_coeff_genericTaylorMap_le hj G η Φ hctr ξ hξk hξ hac h I
    · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
      rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  set f0 : L →+* Q := i.comp (η : L →+* P) with hf0
  let e := RingEquiv.ofBijective f0.rangeRestrictField f0.rangeRestrictField_bijective
  have he : ∀ h, ((e h : f0.fieldRange) : Q) = i (η h) := fun h => rfl
  let σ : f0.fieldRange →+* Q := (η₁ : L →+* Q).comp (e.symm : f0.fieldRange →+* L)
  have hσ : ∀ x, ‖σ x‖ = ‖(x : Q)‖ := by
    intro x
    obtain ⟨h, rfl⟩ := e.surjective x
    show ‖η₁ (e.symm (e h))‖ = _
    rw [e.symm_apply_apply, he, hη₁n, hi]
  have hcardM : Cardinal.mk f0.fieldRange ≤ Cardinal.mk L :=
    Cardinal.mk_le_of_surjective f0.rangeRestrictField_bijective.2
  obtain ⟨g, hgiso, hgσ⟩ := hU Q ⟨hQ.ac, hQ.sph, hQ.onto⟩ f0.fieldRange σ hσ
    (Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) hcard,
      lt_of_le_of_lt (hcardM.trans (le_max_right _ _)) hcard⟩)
  have hgη : ∀ h, g (i (η h)) = η₁ h := by
    intro h
    have := hgσ (e h)
    rw [he] at this
    rw [this]
    show η₁ (e.symm (e h)) = _
    rw [e.symm_apply_apply]
  have hgk : ∀ c : k, g (algebraMap k Q c) = algebraMap k Q c := by
    intro c
    have h1 : algebraMap k Q c = i (η (algebraMap k L c)) := by
      rw [AlgHom.commutes]; exact (hξk c).symm
    conv_lhs => rw [h1]
    rw [hgη, AlgHom.commutes]
  let gA : Q ≃ₐ[k] Q := { g with commutes' := hgk }
  let i' : P →ₐ[k] Q := (gA : Q →ₐ[k] Q).comp iA
  have hi' : IsIsometric (i' : P → Q) := fun x => by
    show ‖g (i x)‖ = ‖x‖
    rw [hgiso, hi]
  have hη₁eq : i'.comp η = η₁ := AlgHom.ext fun h => hgη h
  obtain ⟨Ψ, hΨeq, hΨfib⟩ := (hV L P n ⊥ t' η Φ hP hsep hfib hSm).1 Q i' hi'
  rw [hη₁eq] at hΨfib
  have hSm₁ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η₁) := by
    rw [← hη₁eq]; exact Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η i' hi' hSm
  have hVQ := (hV L Q n ⊥ t' η₁ Ψ hQ hsep hΨfib hSm₁).2.2.1 Φ₁ hctr1
  have hlinΨ : ‖jacobianAtOrigin (fun a => Ψ (t' a))‖ = ‖jacobianAtOrigin (fun a => Φ (t' a))‖ := by
    have : (fun a => Ψ (t' a)) = fun a => map (i' : P →+* Q) (Φ (t' a)) := funext fun a => hΨeq _
    rw [this, GenericTaylorFiberSystem.jacobianAtOrigin_map]
    exact hi' _
  have hge := norm_jacobianAtOrigin_le_genericTaylorMap hj G η Φ hctr ξ hξk hξ hac t'
  have hΦ₁fib : IsFiberSystem ⊥ t' η₁ Φ₁ := hVQ.2 (by rw [hlinΨ]; exact hge)
  have hctrΨ : IsContractingPolydisc ⊥ ((AlgHom.id k Q).comp η₁) Ψ := by
    rw [AlgHom.id_comp]; exact hΨfib.ctr
  obtain ⟨τ, hτ, hτeq⟩ := hΦ₁fib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n) Ψ hctrΨ
  have hτeq' : ∀ h, Ψ h = subst τ (Φ₁ h) := by
    intro h
    rw [hτeq h]
    congr 1
  have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hlinτ : ‖jacobianAtOrigin τ‖ = 1 := by
    have h1 : jacobianAtOrigin (fun a => Ψ (t' a)) = jacobianAtOrigin (fun a => Φ₁ (t' a)) * jacobianAtOrigin τ := by
      rw [← GenericTaylorFiberSystem.jacobianAtOrigin_subst hτ0]
      congr 1; funext a; exact hτeq' _
    have hne : jacobianAtOrigin (fun a => Ψ (t' a)) ≠ 0 := hΨfib.et
    have hpos : 0 < ‖jacobianAtOrigin (fun a => Ψ (t' a))‖ := norm_pos_iff.2 hne
    have hle1 : ‖jacobianAtOrigin τ‖ ≤ 1 := norm_det_le_one_of_norm_le_one _ fun a b => (hτ a).1 _
    have hle2 := hVQ.1
    rw [h1, norm_mul] at hpos
    have h3 : ‖jacobianAtOrigin (fun a => Ψ (t' a))‖ = ‖jacobianAtOrigin (fun a => Φ₁ (t' a))‖ * ‖jacobianAtOrigin τ‖ := by rw [h1, norm_mul]
    have h4 : 0 < ‖jacobianAtOrigin (fun a => Φ₁ (t' a))‖ := by
      rcases (norm_nonneg (jacobianAtOrigin fun a => Φ₁ (t' a))).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    nlinarith [norm_nonneg (jacobianAtOrigin τ)]
  set β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map ξ (G.taylor (G.ψ (β m))) with hβ'
  have hβ'b : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) := fun m => ⟨‖G.ψ (β m)‖, fun J => by
    rw [hβ', coeff_map, hξ]; exact G.norm_coeff_taylor_le _ _⟩
  have hΦ₁b : ∀ m, Φ₁ (b m) = rename (baseEmbedding hj) (β' m) := by
    intro m
    rw [hΦ₁, genericTaylorMap_rename hj G η Φ hctr ξ hξk hac (b m) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β m).2 (hβ m)]
  have hΨb : ∀ m, Ψ (b m) = rename (baseEmbedding hj) (map (i' : P →+* Q) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    intro m; rw [hΨeq, hβ, rename_map]
  have hcmp : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) (β' m)) =
      rename (baseEmbedding hj) (map (i' : P →+* Q) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    intro m
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, ← hΦ₁b, ← hτeq', hΨb]
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun l => killCompl (baseEmbedding hj) (τ (baseEmbedding hj l)) with hτ'
  set T : Matrix (Fin n) (Fin n) Q := Matrix.of fun l c => coeff (Finsupp.single c 1) (τ l) with hT
  have hTint : ∀ l c, ‖T l c‖ ≤ 1 := fun l c => (hτ l).1 _
  have hdT : ‖T.det‖ = 1 := hlinτ
  set Dβ : Matrix (Fin j) (Fin j) P :=
    Matrix.of fun m l => coeff (Finsupp.single l 1) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hDβ
  set A : Matrix (Fin j) (Fin j) Q :=
    Matrix.of fun m l => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ (baseEmbedding hj m))) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β' m)) with hA
  set B : Matrix (Fin j) (Fin j) Q :=
    Matrix.of fun m l => (i' : P →+* Q) (coeff (Finsupp.single l 1) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) with hB
  have hBdet : B.det = (i' : P →+* Q) Dβ.det := by
    rw [RingHom.map_det]; rfl
  have hBne : B.det ≠ 0 := by rw [hBdet]; exact (map_ne_zero _).2 hlin
  have H : ∀ m (c : Fin n), ∑ l, A m l * T (baseEmbedding hj l) c =
      if h : (c : ℕ) < j then B m ⟨c, h⟩ else 0 := by
    intro m c
    have h1 := coeff_single_one_comp_rename hj τ (fun l => (hτ l).1)
      (fun l => by rw [hτ0, norm_zero]; exact zero_lt_one) (hβ'b m) c
    rw [hcmp m, coeff_single_rename_baseEmbedding] at h1
    simp only [hA, hT, Matrix.of_apply]
    rw [← h1]
    simp only [hB, Matrix.of_apply]
    split_ifs <;> simp [coeff_map]
  obtain ⟨hu, -⟩ := det_mul_det_submatrix_eq_of_block_triangular hj A B T hTint hdT hBne H
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, g, τ', hQ, hξ, fun m => ?_,
    hgiso, ⟨fun l => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_, fun δ hδ => absurd hδ (Set.notMem_empty _),
    fun δ hδ => absurd hδ (Set.notMem_empty _)⟩
  · rw [hτ', constantCoeff_killCompl, hτ0]
  · rw [hτ', coeff_killCompl]; exact (hτ _).1 _
  · rw [hτ', constantCoeff_killCompl, hτ0, norm_zero]; exact zero_lt_one
  · rw [constantCoeff_jacobian]
    convert hu using 3
    ext a' b'
    simp only [Matrix.of_apply, Matrix.submatrix_apply, hT, hτ']
    exact coeff_single_killCompl_baseEmbedding hj _ _
  · have := congrArg (killCompl (baseEmbedding hj)) (hcmp m)
    rw [killCompl_comp_rename, killCompl_rename] at this
    rw [this]
    ext J
    simp only [coeff_map]
    rfl

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
