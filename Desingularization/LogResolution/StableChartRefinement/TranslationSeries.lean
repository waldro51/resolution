module

public import Desingularization.LogResolution.StableChartRefinement.TranslationCoeffUniqueness

@[expose] public section

open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
namespace TranslationSeries

noncomputable def translationSeries {G F : IntermediateField k Ω} (h : G ≤ F) (A : FormalFlow F) : G →+* PowerSeries Ω :=
  (PowerSeries.map F.val.toRingHom).comp (A.τ.toRingHom.comp (inclusion h).toRingHom)

lemma coeff_translationSeries {G F : IntermediateField k Ω} (h : G ≤ F) (A : FormalFlow F) (f : G) (e : ℕ) :
    PowerSeries.coeff e (translationSeries h A f) = A.coeff e (inclusion h f) := by
  simp [translationSeries, FormalFlow.coeff, axisCoeff, PowerSeries.coeff_map]

lemma translationSeries_eq_iff {G F₁ F₂ : IntermediateField k Ω} (h₁ : G ≤ F₁) (h₂ : G ≤ F₂) (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂)
    (f : G) : translationSeries h₁ A₁ f = translationSeries h₂ A₂ f ↔ ∀ e, A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f) := by
  rw [PowerSeries.ext_iff]; simp only [coeff_translationSeries]

noncomputable def agreementField (L G F₁ F₂ : IntermediateField k Ω) (hLG : L ≤ G) (h₁ : G ≤ F₁) (h₂ : G ≤ F₂)
    (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂) (hL : ∀ f : G, (f : Ω) ∈ L → translationSeries h₁ A₁ f = translationSeries h₂ A₂ f) :
    IntermediateField k Ω :=
  ((RingHom.eqLocusField (translationSeries h₁ A₁) (translationSeries h₂ A₂)).map G.val.toRingHom).toIntermediateField
    (fun c => ⟨⟨_, hLG (L.algebraMap_mem c)⟩, hL _ (L.algebraMap_mem c), rfl⟩)

end TranslationSeries

open Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc.TranslationSeries in
theorem translationCoeffsUniqueOnAdjoin : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω) := by
  intro L G F₁ F₂ m b hG h₁ h₂ A₁ A₂ hL hb f e
  have hLG : L ≤ G := hG ▸ le_sup_left
  have hL' : ∀ f : G, (f : Ω) ∈ L → translationSeries h₁ A₁ f = translationSeries h₂ A₂ f := fun f hf =>
    (translationSeries_eq_iff h₁ h₂ A₁ A₂ f).2 (fun e => hL f e hf)
  have hle : G ≤ agreementField L G F₁ F₂ hLG h₁ h₂ A₁ A₂ hL' := by
    refine hG.le.trans (sup_le (fun x hx => ⟨⟨x, hLG hx⟩, hL' _ hx, rfl⟩) ?_)
    rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨i, rfl⟩
    have hxG : b i ∈ G := hG ▸ (le_sup_right : adjoin k (Set.range b) ≤ adjoinTuple L b) (subset_adjoin k _ ⟨i, rfl⟩)
    refine ⟨⟨b i, hxG⟩, ?_, rfl⟩
    obtain ⟨e1, e2⟩ := hb ⟨b i, hxG⟩ ⟨i, rfl⟩
    change PowerSeries.map F₁.val.toRingHom (A₁.τ (inclusion h₁ ⟨b i, hxG⟩)) =
      PowerSeries.map F₂.val.toRingHom (A₂.τ (inclusion h₂ ⟨b i, hxG⟩))
    rw [e1, e2, PowerSeries.map_C, PowerSeries.map_C] <;> rfl
  obtain ⟨g, hg, hgf⟩ := hle f.2
  have : g = f := Subtype.ext hgf
  subst g
  exact (translationSeries_eq_iff h₁ h₂ A₁ A₂ f).1 hg e

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
