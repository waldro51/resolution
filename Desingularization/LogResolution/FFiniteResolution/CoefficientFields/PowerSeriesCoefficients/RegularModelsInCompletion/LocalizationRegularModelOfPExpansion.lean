module

public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.CompletionRegularWithCoordinates
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems

@[expose] public section

section FiniteSubalgebraPExpansion

open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PExpansionSubalgebra

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem mem_closureSubfield_of_mem (L : Set Ω) {x : Ω} (hx : x ∈ L) : x ∈ closureSubfield w L :=
  Subfield.subset_closure (fun ε hε => ⟨x, hx, by rw [sub_self, map_zero]; exact hε⟩)

theorem exists_fg_subalgebra_pExpansion_of_mul_pow {κ : Subfield Ω} (K : IntermediateField κ Ω) (hFF : ThickLocalUniformization.IsFFinite κ p) (A₀ A : Subalgebra κ K)
    (hfr : ∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) (hA0A : A₀ ≤ A) (hAfg : A.FG) {n : ℕ} (t : Fin n → K)
    (htA : ∀ i, t i ∈ A) (hPIndep : PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (fun i => (t i : Ω)))
    (hSpK : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin p (K : Set Ω) (fun i => (t i : Ω)))
    (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1) (hCompletionSubClosure : adicCompletion w S ⊆ (closureSubfield w (K : Set Ω) : Set Ω))
    (hAS : ∀ f ∈ A, (f : Ω) ∈ adicCompletion w S) (hSp : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w S) (fun i => (t i : Ω)))
    (j : K) (hjA : j ∈ A) (hj0 : j ≠ 0)
    (hB1 : ∀ a ∈ A, ∃ b : (Fin n → Fin p) → K, (∀ I, b I ∈ A) ∧
      (j : Ω) ^ p * a = ∑ I, (∏ i, (t i : Ω) ^ (I i : ℕ)) * (b I : Ω) ^ p) :
    ∃ A'' : Subalgebra κ K, A''.FG ∧ A ≤ A'' ∧ (∀ f ∈ A'', (f : Ω) ∈ adicCompletion w S) ∧
      (∀ f ∈ A'', ∃ s : ℕ, j ^ s * f ∈ A) ∧
      ∀ f ∈ A'', ∃ a : (Fin n → Fin p) → K, (∀ I, a I ∈ A'') ∧
        (f : Ω) = ∑ I, (∏ i, (t i : Ω) ^ (I i : ℕ)) * (a I : Ω) ^ p := by
  set F := closureSubfield w (K : Set Ω) with hFdef
  have hKF : ∀ x : K, (x : Ω) ∈ F := fun x => mem_closureSubfield_of_mem w _ x.2
  have hκF : κ ≤ F := fun c hc => hKF (algebraMap κ K ⟨c, hc⟩)
  let _ : Algebra κ F := (Subfield.inclusion hκF).toAlgebra
  let φ : K →ₐ[κ] F :=
    { toFun := fun x => ⟨x, hKF x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hφ : ∀ x : K, ((φ x : F) : Ω) = x := fun _ => rfl
  have hφi : Function.Injective φ := fun a b h =>
    Subtype.ext (show (a : Ω) = b from congrArg (fun z : F => (z : Ω)) h)
  let SF : Subalgebra κ F :=
    { carrier := {f | (f : Ω) ∈ adicCompletion w S}
      mul_mem' := fun ha hb => mul_mem_adicCompletion w S hw ha hb
      add_mem' := fun ha hb => add_mem_adicCompletion w S ha hb
      algebraMap_mem' := fun c => hAS (algebraMap κ K c) (A.algebraMap_mem c) }
  have hcoeF : ∀ (a : (Fin n → Fin p) → F),
      ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => φ (t i)) I * a I ^ p : F) : Ω) =
        ∑ I, (∏ i, (t i : Ω) ^ (I i : ℕ)) * (a I : Ω) ^ p := by
    intro a
    simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
    push_cast
    rfl
  obtain ⟨A'F, hfg, hle1, hle2, hden, hspan⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.existsFGPBasisSubalgebraBetween p κ F (fun i => φ (t i)) (A.map φ) SF
    (φ j) hFF (hAfg.map φ)
    (by
      intro a ha I
      have h0 := congrArg Subtype.val ha
      rw [hcoeF] at h0
      exact Subtype.ext (hPIndep (fun I => (a I : Ω)) (fun I => (a I).2) (h0.trans rfl) I))
    (fun i => ⟨t i, htA i, rfl⟩)
    (by
      intro f hf
      have hle : IntermediateField.adjoin κ ((A.map φ : Subalgebra κ F) : Set F) ≤ φ.fieldRange := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, -, rfl⟩
        exact ⟨a, rfl⟩
      obtain ⟨g, rfl⟩ := hle hf
      obtain ⟨a, haK, hga⟩ := hSpK (g : Ω) g.2
      refine ⟨fun I => φ ⟨a I, haK I⟩, fun I => ?_, ?_⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hfr ⟨a I, haK I⟩
        show φ ⟨a I, haK I⟩ ∈ _
        rw [hxy, map_div₀]
        exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ ⟨x, hA0A hx, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨y, hA0A hy, rfl⟩)
      · apply Subtype.ext
        rw [hcoeF]
        exact hga)
    ⟨j, hjA, rfl⟩ (fun h => hj0 (hφi (by rw [h, map_zero])))
    (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hbA, hb⟩ := hB1 a ha
      refine ⟨fun I => φ (b I), fun I => ⟨b I, hbA I, rfl⟩, ?_⟩
      apply Subtype.ext
      rw [hcoeF]
      push_cast
      exact hb)
    (by rintro _ ⟨a, ha, rfl⟩; exact hAS a ha)
    (by
      intro f hf
      obtain ⟨a, haS, hfa⟩ := hSp (f : Ω) hf
      refine ⟨fun I => ⟨a I, hCompletionSubClosure (haS I)⟩, fun I => haS I, ?_⟩
      apply Subtype.ext
      rw [hcoeF]
      exact hfa)
  have hrange : ∀ x ∈ A'F, ∃ y : K, φ y = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hden x hx
    obtain ⟨a, -, ha⟩ := hr
    have ha' : φ a = φ j ^ r * x := ha
    refine ⟨a / j ^ r, ?_⟩
    rw [map_div₀, map_pow, ha', mul_div_cancel_left₀ _ (pow_ne_zero _ (fun h => hj0 (hφi (by rw [h, map_zero]))))]
  refine ⟨A'F.comap φ, ?_, fun a ha => hle1 ⟨a, ha, rfl⟩, fun f hf => hle2 hf, ?_, ?_⟩
  · refine Subalgebra.fg_of_fg_map _ φ hφi ?_
    have : (A'F.comap φ).map φ = A'F := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        obtain ⟨y, rfl⟩ := hrange x hx
        exact ⟨y, hx, rfl⟩
    rw [this]; exact hfg
  · intro f hf
    obtain ⟨r, a, haA, ha⟩ := hden (φ f) hf
    refine ⟨r, ?_⟩
    have ha' : φ a = φ j ^ r * φ f := ha
    have : a = j ^ r * f := hφi (by rw [ha', map_mul, map_pow])
    rw [← this]; exact haA
  · intro f hf
    obtain ⟨a, haA, hfa⟩ := hspan (φ f) hf
    choose b hb using fun I => hrange (a I) (haA I)
    refine ⟨b, fun I => ?_, ?_⟩
    · show φ (b I) ∈ A'F
      rw [hb I]; exact haA I
    · have h1 := congrArg Subtype.val hfa
      rw [hcoeF] at h1
      rw [show (f : Ω) = ((φ f : F) : Ω) from rfl, h1]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← hb I]
      rfl

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PExpansionSubalgebra

end FiniteSubalgebraPExpansion

section LocalizationRegularModelOfPExpansion

open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def LocalizationIsRegularModelOfPExpansion : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      CompletionIsRegularInClosure p w K d →
      ∀ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0 →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K)) (A'' : Subalgebra κ K),
        A''.FG → A ≤ A'' → (∀ f ∈ A'', (f : Ω) ∈ adicCompletion w d.R.toSubring) → (∀ f ∈ A'', ∃ s : ℕ, j ^ s * f ∈ A) →
        (∀ f ∈ A'', ∃ a : (Fin (d.r + d.c + d.s) → Fin p) → K, (∀ I, a I ∈ A'') ∧
          (f : Ω) = ∑ I, (∏ i, (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) i) ^ (I i : ℕ)) * (a I : Ω) ^ p) →
          (∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A'', ∃ h ∈ A'', w (h : Ω) = 1 ∧ f = g / h) ∧
          ∃ (hu0 : ∀ i, u0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
            (y : Fin d.c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) =>
                (⟨u0 (Fin.castAdd d.c (Fin.cast hr.symm i)), hu0 _⟩ :
                  MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)) y)

variable {p Ω w}

theorem coe_fin_append {κ : Subfield Ω} {K : IntermediateField κ Ω} {a b : ℕ} (u : Fin a → K) (v : Fin b → K) :
    (fun i => ((Fin.append u v i : K) : Ω)) = Fin.append (fun i => (u i : Ω)) (fun i => (v i : Ω)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem existsSubalgebraLocalizing_of_localizationIsRegularModel (h3 : LocalizationIsRegularModelOfPExpansion p Ω w) : ExistsSubalgebraLocalizingToRegularModel p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr
  have hout' := hout
  obtain ⟨hAfg, hA0A, -, -, -, hAS, -, hu0A, hW0A, -, -, -, hSp, hPIndep, hSpK, hjA, hj0, -, hB1⟩ := hout'
  have hc : ∀ i, ((Fin.append u0 W0 i : K) : Ω) = Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) i :=
    fun i => congrFun (coe_fin_append (Ω := Ω) (K := K) u0 W0) i
  obtain ⟨A'', h1, h2, h3', h4, h5⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PExpansionSubalgebra.exists_fg_subalgebra_pExpansion_of_mul_pow w K hκ A₀ A hfr hA0A hAfg
    (Fin.append u0 W0) (fun i => Fin.addCases (fun i => by simpa using hu0A i) (fun i => by simpa using hW0A i) i)
    (by simp only [hc]; exact hPIndep) (by simp only [hc]; exact hSpK) d.R.toSubring (regularLocalChartData_valuation_le_one d) hF.2.2.2.2.2.2.2 hAS
    (by simp only [hc]; exact hSp) j hjA hj0 (by simp only [hc]; exact hB1)
  have h5' := h5
  simp only [hc] at h5'
  obtain ⟨hloc, hreg⟩ := h3 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr A''
    h1 h2 h3' h4 h5'
  exact ⟨A'', h1, h2, h4, hloc, hreg⟩

theorem regularModelLocalization_of_localizationIsRegularModel (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithCoordsOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : LocalizationIsRegularModelOfPExpansion p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w :=
  regularModelLocalization_of_withCoords_of_existsSubalgebra hc h1 h2 (existsSubalgebraLocalizing_of_localizationIsRegularModel h3)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

end LocalizationRegularModelOfPExpansion
