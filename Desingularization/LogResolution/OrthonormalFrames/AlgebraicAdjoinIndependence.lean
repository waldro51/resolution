import Desingularization.LogResolution.OrthonormalFrames.BallResidue

section SeparableBallResidue

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBallInclusion : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* P where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

lemma unitBallInclusion_apply (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : unitBallInclusion a = (a : P) := rfl

lemma ballResidue_mem_residueSubfield_of_isSeparable {K' L : Subfield P}
    (hprim : ∀ x ∈ L, ∀ g : Polynomial P, (∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) →
      ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ K', ‖x - c‖ < 1)
    (z : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (hz : (z : P) ∈ L) (hs : IsSeparable (residueSubfield K') (ballResidue z)) : ballResidue z ∈ residueSubfield K' := by
  classical
  set f := minpoly (residueSubfield K') (ballResidue z) with hf
  have hc : ∀ i, ∃ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P, (a : P) ∈ K' ∧ ballResidue a = (f.coeff i : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
    fun i => (f.coeff i).2
  choose a haK ha using hc
  let gO : Polynomial (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (a i)
  have hcoef : ∀ i, gO.coeff i = if i ∈ Finset.range (f.natDegree + 1) then a i else 0 := by
    intro i
    simp only [gO, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hgO : gO.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) =
      f.map (algebraMap (residueSubfield K') (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hcoef]
    split_ifs with hi
    · exact ha i
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
      simp only [Finset.mem_range, not_lt] at hi
      omega
  let g : Polynomial P := gO.map unitBallInclusion
  have hgc : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, norm_coe_le_one _⟩
    rw [hcoef]; split_ifs
    · exact haK i
    · exact K'.zero_mem
  have hev : ∀ q : Polynomial (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), (q.map unitBallInclusion).eval (z : P) = ((q.eval z : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) := by
    intro q
    rw [Polynomial.eval_map, show (z : P) = unitBallInclusion z from rfl, Polynomial.eval₂_at_apply]; rfl
  have hres : ∀ q : Polynomial (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P),
      ballResidue (q.eval z) = (q.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))).eval (ballResidue z) := by
    intro q
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have h1 : ‖g.eval (z : P)‖ < 1 := by
    rw [hev, ← ballResidue_eq_zero_iff, hres, hgO, Polynomial.eval_map_algebraMap, hf, minpoly.aeval]
  have h2 : ‖(Polynomial.derivative g).eval (z : P)‖ = 1 := by
    rw [Polynomial.derivative_map, hev, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one]
    change ballResidue _ ≠ 0
    rw [hres, ← Polynomial.derivative_map, hgO, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨c, hcK, hzc⟩ := hprim _ hz g hgc (norm_coe_le_one z) h1 h2
  have hc1 : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - (z : P)) (z : P)
    rw [sub_add_cancel, norm_sub_rev] at this
    exact this.trans (max_le hzc.le (norm_coe_le_one z))
  have : ballResidue z = ballResidue (⟨c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hc1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := (ballResidue_eq_iff _ _).2 hzc
  rw [this]; exact ballResidue_mem_residueSubfield _ hcK

end Desingularization.LogResolution.DeckTransformations.BallResidues

end SeparableBallResidue

section RadicialResidue

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues

variable {κ : Type u} [Field κ]

lemma exists_isSeparable_pow_of_isAlgebraic {p : ℕ} [Fact p.Prime] (k₀ : Subfield κ) [CharP k₀ p] {t : κ}
    (ht : IsAlgebraic k₀ t) : ∃ n : ℕ, IsSeparable k₀ (t ^ p ^ n) := by
  have hirr := minpoly.irreducible ht.isIntegral
  obtain ⟨n, g, hg, hfg⟩ := Polynomial.exists_separable_of_irreducible p hirr
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have h0 : Polynomial.aeval (t ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hfg, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd _ _ h0)

lemma mem_of_radicialMemFrobeniusAdjoinIsConstant {p : ℕ} [CharP κ p] (hMemBotOfRadicialFrobenius : RadicialMemFrobeniusAdjoinIsConstant.{u} p) (k₀ : Subfield κ) {M : ℕ}
    (xb : Fin M → κ) (t : κ) (ht : t ∈ IntermediateField.adjoin k₀ (Set.range xb))
    (hrad : ∃ e : ℕ, t ^ p ^ e ∈ k₀)
    (hN : ∀ N : ℕ, ∃ (r : ℕ) (β α : Fin r → κ), (∀ s, β s ∈ k₀) ∧
      (∀ s, α s ∈ IntermediateField.adjoin k₀ (Set.range xb)) ∧ t = ∑ s, β s * α s ^ p ^ N) :
    t ∈ k₀ := by
  set A := IntermediateField.adjoin k₀ (Set.range xb)
  have : CharP k₀ p := ((algebraMap k₀ κ).charP_iff_charP p).2 inferInstance
  have : Algebra.EssFiniteType k₀ A := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range xb))
  have key := hMemBotOfRadicialFrobenius k₀ A ⟨t, ht⟩ ?_ ?_
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 key
    have hct : (c : κ) = t := congrArg Subtype.val hc
    rw [← hct]
    exact c.2
  · obtain ⟨e, he⟩ := hrad
    exact ⟨e, IntermediateField.mem_bot.2 ⟨⟨_, he⟩, Subtype.ext rfl⟩⟩
  · intro N
    obtain ⟨r, β, α, hβ, hα, heq⟩ := hN N
    have hsum : (⟨t, ht⟩ : A) =
        ∑ s, algebraMap k₀ A ⟨β s, hβ s⟩ * (⟨α s, hα s⟩ : A) ^ p ^ N := by
      apply Subtype.ext
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
        IntermediateField.coe_pow]
      exact heq
    rw [hsum]
    exact sum_mem fun s _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)

end Desingularization.LogResolution.DeckTransformations.BallResidues

end RadicialResidue

section AlgebraicAdjoinIndependence

open Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma not_algebraicIndependent_of_isAlgebraic_adjoin {E : Type u} [Field E] (K' : Subfield E) {m : ℕ} (z : Fin m → E)
    (W : Option (Fin m) → E) (hW : ∀ i, IsAlgebraic (IntermediateField.adjoin K' (range z)) (W i)) :
    ¬ AlgebraicIndependent K' W := by
  intro hind
  have hcl : range W ⊆ (AlgebraicIndependent.matroid K' E).closure (range z) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K' (range z))
      (IntermediateField.adjoin K' (range z)) E).2 (hW i)
  have hI : (AlgebraicIndependent.matroid K' E).Indep (range W) := hind.to_subtype_range
  have h1 := hI.encard_le_eRk_of_subset hcl
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := (AlgebraicIndependent.matroid K' E).eRk_le_encard (range z)
  have h3 : (m : ℕ∞) + 1 ≤ (range W).encard := by
    have := hind.injective.encard_range; simpa using this
  have h4 : (range z).encard ≤ m := by
    have := Set.encard_image_le z (Set.univ : Set (Fin m))
    rw [Set.image_univ, Set.encard_univ] at this
    simpa using this
  have h5 := h3.trans (h1.trans (h2.trans h4))
  have h6 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast h5
  exact absurd (Nat.cast_le.1 h6) (by omega)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  (η : K →ₐ[k] P) (B₀ : IntermediateField k K) (K' : Subfield P) {m : ℕ} (y : Fin m → K)

lemma apply_mem_adjoin_of_mem_adjoin (hB : ∀ h ∈ B₀, η h ∈ K') (c : K)
    (hc : c ∈ IntermediateField.adjoin B₀ (range y)) :
    η c ∈ IntermediateField.adjoin K' (range fun i => η (y i)) := by
  let F0 := IntermediateField.adjoin K' (range fun i => η (y i))
  let Sf : Subfield K := F0.toSubfield.comap η.toRingHom
  have hle : (IntermediateField.adjoin B₀ (range y)).toSubfield ≤ Sf := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨b, rfl⟩
      change η b.1 ∈ F0
      exact F0.algebraMap_mem ⟨η b.1, hB _ b.2⟩
    · rintro _ ⟨i, rfl⟩
      change η (y i) ∈ F0
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  exact hle hc

lemma isAlgebraic_apply (hB : ∀ h ∈ B₀, η h ∈ K')
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) (g : K) :
    IsAlgebraic (IntermediateField.adjoin K' (range fun i => η (y i))) (η g) := by
  set B' := IntermediateField.adjoin B₀ (range y)
  set F0 := IntermediateField.adjoin K' (range fun i => η (y i))
  let φ : B' →+* F0 := (η.toRingHom.comp (algebraMap B' K)).codRestrict F0
    (fun c => apply_mem_adjoin_of_mem_adjoin η B₀ K' y hB c.1 c.2)
  have hint := (hy g).isIntegral
  set f := minpoly B' g
  have hmon : (f.map φ).Monic := (minpoly.monic hint).map φ
  refine ⟨f.map φ, hmon.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap F0 P).comp φ = η.toRingHom.comp (algebraMap B' K) := by
    ext c; rfl
  rw [hcomp, show η g = η.toRingHom g from rfl, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

lemma isAlgebraic_sum_mul_apply (hB : ∀ h ∈ B₀, η h ∈ K')
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g)
    {n : ℕ} (c : Fin n → K') (h : Fin n → K) :
    IsAlgebraic (IntermediateField.adjoin K' (range fun i => η (y i))) (∑ i, (c i : P) * η (h i)) := by
  set F0 := IntermediateField.adjoin K' (range fun i => η (y i))
  rw [isAlgebraic_iff_isIntegral]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ ?_
  · have : (c i : P) = algebraMap F0 P ⟨(c i : P), F0.algebraMap_mem (c i)⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  · exact (isAlgebraic_apply η B₀ K' y hB hy (h i)).isIntegral

end

end Desingularization.LogResolution.DeckTransformations.BallResidues

end AlgebraicAdjoinIndependence
