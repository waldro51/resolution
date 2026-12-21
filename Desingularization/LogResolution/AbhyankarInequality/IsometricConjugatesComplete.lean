module

public import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public section

section ClosureInCompletion

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.IsometricConjugates
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  (E : IntermediateField k Ω)

noncomputable def closureInCompletion : Subfield (ValuationCompletion w) := (E.toSubfield.map (toCompletion w)).topologicalClosure

theorem toCompletion_mem_closureInCompletion (x : Ω) (hx : x ∈ E) : toCompletion w x ∈ closureInCompletion w E :=
  Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)

theorem exists_sub_lt_of_toCompletion_mem {c : Ω} (hc : toCompletion w c ∈ closureInCompletion w E) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ e ∈ E, w (c - e) < ε := by
  intro ε hε
  have hc' : toCompletion w c ∈ closure ((E.toSubfield.map (toCompletion w) : Subfield (ValuationCompletion w)) : Set (ValuationCompletion w)) := hc
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hc' ε (by exact_mod_cast hε)
  obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hy
  refine ⟨e, he, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_toCompletion] at hd
  exact_mod_cast hd

noncomputable def toClosureInCompletion : E →+* closureInCompletion w E :=
  ((toCompletion w).comp (algebraMap E Ω)).codRestrict (closureInCompletion w E) (fun x => toCompletion_mem_closureInCompletion w E x x.2)

theorem algebraMap_comp_toClosureInCompletion :
    (algebraMap (closureInCompletion w E) (ValuationCompletion w)).comp (toClosureInCompletion w E) = (toCompletion w).comp (algebraMap E Ω) := by
  ext x; rfl

theorem aeval_toCompletion_map (P : E[X]) (x : Ω) : aeval (toCompletion w x) (P.map (toClosureInCompletion w E)) = toCompletion w (aeval x P) := by
  rw [aeval_def, eval₂_map, algebraMap_comp_toClosureInCompletion, ← hom_eval₂, ← aeval_def]

theorem minpoly_toCompletion_eq_map [IsAlgClosed Ω] (hE : Desingularization.henselization w E = (E : Set Ω)) {a : Ω} (ha : IsSeparable E a) :
    minpoly (closureInCompletion w E) (toCompletion w a) = (minpoly E a).map (toClosureInCompletion w E) := by
  have hai : IsIntegral E a := ha.isIntegral
  have hfm : (minpoly E a).Monic := minpoly.monic hai
  have hroot : aeval (toCompletion w a) ((minpoly E a).map (toClosureInCompletion w E)) = 0 := by
    rw [aeval_toCompletion_map, minpoly.aeval, map_zero]
  have hβ : IsIntegral (closureInCompletion w E) (toCompletion w a) := ⟨_, hfm.map _, hroot⟩
  have hgf : minpoly (closureInCompletion w E) (toCompletion w a) ∣ (minpoly E a).map (toClosureInCompletion w E) := minpoly.dvd _ _ hroot
  have hgm : (minpoly (closureInCompletion w E) (toCompletion w a)).Monic := minpoly.monic hβ
  set g := minpoly (closureInCompletion w E) (toCompletion w a) with hg
  set f := minpoly E a with hf
  let ψ : separableClosure E Ω →+* ValuationCompletion w := (toCompletion w).comp (algebraMap _ Ω)
  set gK := g.map (algebraMap (closureInCompletion w E) (ValuationCompletion w)) with hgK
  have hfK : (f.map (toClosureInCompletion w E)).map (algebraMap (closureInCompletion w E) (ValuationCompletion w)) =
      (f.map (algebraMap E Ω)).map (toCompletion w) := by
    rw [Polynomial.map_map, Polynomial.map_map, algebraMap_comp_toClosureInCompletion]
  have hsplΩ : (f.map (algebraMap E Ω)).Splits := IsAlgClosed.splits _
  have hdvdK : gK ∣ (f.map (algebraMap E Ω)).map (toCompletion w) := hfK ▸ Polynomial.map_dvd _ hgf
  have hne : (f.map (algebraMap E Ω)).map (toCompletion w) ≠ 0 := by
    rw [Polynomial.map_map]; exact (hfm.map _).ne_zero
  have hsplK : gK.Splits := (hsplΩ.map (toCompletion w)).of_dvd hne hdvdK
  have hlift : gK ∈ lifts ψ := by
    rw [hsplK.eq_prod_roots_of_monic (hgm.map _), lifts_iff_liftsRing]
    refine Subring.multiset_prod_mem _ _ ?_
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hq
    have hs' : s ∈ ((f.map (algebraMap E Ω)).map (toCompletion w)).roots := by
      have h1 := (mem_roots (hgm.map _).ne_zero).1 hs
      obtain ⟨q', hq'⟩ := hdvdK
      rw [mem_roots hne, IsRoot.def, hq', eval_mul, h1.eq_zero, zero_mul]
    rw [hsplΩ.roots_map] at hs'
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hs'
    have hrf : aeval r f = 0 := by
      rw [mem_roots (hfm.map _).ne_zero, IsRoot.def, eval_map_algebraMap] at hr; exact hr
    have hrsep : r ∈ separableClosure E Ω := by
      rw [mem_separableClosure_iff, IsSeparable,
        ← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hrf hfm]
      exact ha
    have : toCompletion w r = ψ ⟨r, hrsep⟩ := rfl
    rw [this]
    exact sub_mem ((lifts_iff_liftsRing ψ _).1 (X_mem_lifts ψ))
      ((lifts_iff_liftsRing ψ _).1 (C_mem_lifts ψ _))
  have hcoef : ∀ n, gK.coeff n ∈ Set.range ((algebraMap (closureInCompletion w E) (ValuationCompletion w)).comp (toClosureInCompletion w E)) := by
    intro n
    obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts _).1 hlift n
    have hrE : (r : Ω) ∈ Desingularization.henselization w E := by
      refine ⟨(mem_separableClosure_iff).1 r.2, exists_sub_lt_of_toCompletion_mem w E ?_⟩
      have : toCompletion w r = gK.coeff n := hr
      rw [this, hgK, coeff_map]; exact (g.coeff n).2
    rw [hE] at hrE
    exact ⟨⟨r, hrE⟩, by rw [algebraMap_comp_toClosureInCompletion]; exact hr⟩
  obtain ⟨H, hH⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hcoef)
  have hHg : H.map (toClosureInCompletion w E) = g := by
    apply Polynomial.map_injective (algebraMap (closureInCompletion w E) (ValuationCompletion w))
      (algebraMap (closureInCompletion w E) (ValuationCompletion w)).injective
    rw [Polynomial.map_map, hH]
  have hHa : aeval a H = 0 := by
    apply (toCompletion w).injective
    rw [← aeval_toCompletion_map, hHg, hg, minpoly.aeval, map_zero]
  have hfH : f ∣ H := minpoly.dvd _ _ hHa
  have h2 : f.map (toClosureInCompletion w E) ∣ g := hHg ▸ Polynomial.map_dvd _ hfH
  exact eq_of_monic_of_associated hgm (hfm.map _) (associated_of_dvd_dvd hgf h2)

end Desingularization.LogResolution.Henselization.IsometricConjugates

end ClosureInCompletion

section IsometricConjugatesComplete

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.IsometricConjugates
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  (E : IntermediateField k Ω)

theorem completeSpace_closureInCompletion : CompleteSpace (closureInCompletion w E) :=
  (Subfield.isClosed_topologicalClosure _).completeSpace_coe

theorem valuation_eq_of_minpoly_eq (x0 : Ω) (hx0 : x0 ∈ E) (h1 : 1 < w x0) {a b : Ω}
    (hai : IsIntegral (closureInCompletion w E) (toCompletion w a)) (hbi : IsIntegral (closureInCompletion w E) (toCompletion w b))
    (hab : minpoly (closureInCompletion w E) (toCompletion w a) = minpoly (closureInCompletion w E) (toCompletion w b)) : w a = w b := by
  let _ : NontriviallyNormedField (closureInCompletion w E) :=
    { (inferInstance : NormedField (closureInCompletion w E)) with
      non_trivial := ⟨⟨toCompletion w x0, toCompletion_mem_closureInCompletion w E x0 hx0⟩, by
        show 1 < ‖toCompletion w x0‖
        rw [norm_toCompletion]; exact_mod_cast h1⟩ }
  have := completeSpace_closureInCompletion w E
  let L := algebraicClosure (closureInCompletion w E) (ValuationCompletion w)
  let nabs : AbsoluteValue L ℝ :=
    { toFun x := ‖(x : ValuationCompletion w)‖
      map_mul' x y := by simp
      nonneg' x := norm_nonneg _
      eq_zero' x := by simp
      add_le' x y := by simpa using norm_add_le (x : ValuationCompletion w) y }
  have hext : ∀ x : closureInCompletion w E, nabs (algebraMap (closureInCompletion w E) L x) = ‖x‖ := fun x => rfl
  have key : ∀ y : Ω, IsIntegral (closureInCompletion w E) (toCompletion w y) →
      (w y : ℝ) = spectralValue (minpoly (closureInCompletion w E) (toCompletion w y)) := by
    intro y hy
    have hmem : toCompletion w y ∈ L := (mem_algebraicClosure_iff').2 hy
    have h2 := spectralNorm_unique_field_norm_ext hext ⟨toCompletion w y, hmem⟩
    have e : minpoly (closureInCompletion w E) (⟨toCompletion w y, hmem⟩ : L) = minpoly (closureInCompletion w E) (toCompletion w y) :=
      (minpoly.algebraMap_eq (algebraMap L (ValuationCompletion w)).injective _).symm
    have h3 : nabs ⟨toCompletion w y, hmem⟩ = w y := norm_toCompletion w y
    rw [← h3, h2, spectralNorm, e]
  have ha := key a hai
  have hb := key b hbi
  rw [hab, ← hb] at ha
  exact_mod_cast ha

theorem hasIsometricConjugates_of_henselization_eq [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hE : Desingularization.henselization w E = (E : Set Ω)) : HasIsometricConjugates w E := by
  by_cases htriv : ∀ c ∈ E, c ≠ 0 → w c = 1
  · exact hasIsometricConjugates_of_valuation_eq_one htriv
  push Not at htriv
  obtain ⟨c, hc, hc0, hc1⟩ := htriv
  obtain ⟨x0, hx0, h1⟩ : ∃ x0 ∈ E, 1 < w x0 := by
    rcases lt_or_gt_of_ne hc1 with h | h
    · refine ⟨c⁻¹, inv_mem hc, ?_⟩
      have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
      rw [map_inv₀]; exact (one_lt_inv₀ hpos).2 h
    · exact ⟨c, hc, h⟩
  apply hasIsometricConjugates_of_isSeparable p
  intro a b ha hb
  have hai := ha.isIntegral
  have hbm : minpoly E b = minpoly E a :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hb (minpoly.monic hai)).symm
  have hbs : IsSeparable E b := by rw [IsSeparable, hbm]; exact ha
  have hma := minpoly_toCompletion_eq_map w E hE ha
  have hmb := minpoly_toCompletion_eq_map w E hE hbs
  rw [hbm] at hmb
  have hint : ∀ y : Ω, minpoly (closureInCompletion w E) (toCompletion w y) = (minpoly E a).map (toClosureInCompletion w E) →
      IsIntegral (closureInCompletion w E) (toCompletion w y) := by
    intro y hy
    by_contra h
    rw [minpoly.eq_zero h] at hy
    exact ((minpoly.monic hai).map (toClosureInCompletion w E)).ne_zero hy.symm
  exact (valuation_eq_of_minpoly_eq w E x0 hx0 h1 (hint a hma) (hint b hmb) (hma.trans hmb.symm)).symm

end Desingularization.LogResolution.Henselization.IsometricConjugates

end IsometricConjugatesComplete
