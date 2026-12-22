module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HahnSeriesTranslationFamily
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
public import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
public import Desingularization.LogResolution.StableChartRefinement.FlowExtension

@[expose] public section

section InitialFamilyData

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization

namespace StartingFamily
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isCardinalSaturated_residueField_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : TranslationFamilies.IsCardinalSaturated k Ω (Cardinal.mk (IsLocalRing.ResidueField (normValuation Ω).valuationSubring)) :=
  ⟨hB.uncountable_residueField, fun L hL => hB.ext L (hB.isSmall_iff_card_lt_card_residueField.2 hL), fun L hL => hB.gauss L (hB.isSmall_iff_card_lt_card_residueField.2 hL)⟩

variable {g : Subfield Ω} {K : IntermediateField k Ω}

noncomputable def pointMap [Desingularization.LogResolution.IsPerfectPrimeField k] (hK : IsSmallFiniteTypeOverGround g K) (act : (K →ₐ[k] Ω) → (Fin 1 → Ω) → (K →ₐ[k] Ω)) (h : TranslationFamilies.IsActionByPresentedFunction g K act)
    (lk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : K, (f : Ω) ∈ g → ‖act P s f - P f‖ ≤ ρ) :
    ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1 where
  act := act
  gr := groundComapSubfield g K
  gr_ok := ⟨isFFiniteSubfield_groundComapSubfield hK.isFFiniteSubfield hK.mem_of_mem_ground, fun c hc => (hK.norm_le_one _ hc : ‖(c : Ω)‖₊ ≤ 1)⟩
  lnk P s hP hs := lk.imp fun _ hρ => ⟨hρ.1, fun c hc => hρ.2 P s hP hs c hc⟩
  hf f hf := by
    let φK : g →+* K := g.subtype.codRestrict K.toSubfield.toSubring fun c => hK.mem_of_mem_ground c c.2
    let φV : g →+* (Desingularization.restrict (normValuation Ω) K).integer := φK.codRestrict _ fun c => (hK.norm_le_one _ c.2 : ‖(c : Ω)‖₊ ≤ 1)
    letI : Algebra g K := φK.toAlgebra
    letI : Algebra g (Desingularization.restrict (normValuation Ω) K).integer := φV.toAlgebra
    obtain ⟨c, hc, G, hG, hv⟩ := h (fun _ => rfl) f hf
    exact ⟨c, hc, G, IsPresentedFunction.groundPolynomial_of_overField (κ := g) (v := Desingularization.restrict (normValuation Ω) K) (fun _ => rfl) (isFFiniteSubfield_groundComapSubfield hK.isFFiniteSubfield hK.mem_of_mem_ground)
      (fun c hc => show ‖(c : Ω)‖₊ ≤ 1 from hK.norm_le_one _ hc) (fun c => c.2) hG, hv⟩

variable {N : ℕ} {a : Fin N → Ω} {j₀ : Fin N}

def family (S : TranslationFamilies.TranslationFamily g K a j₀) : AutomorphismFamily g K a := ⟨S.γ, S.iso, S.map_tuple, S.hens_eq, S.linked⟩

theorem family_hasGroupLaw (S : TranslationFamilies.TranslationFamily g K a j₀) : (family S).HasGroupLaw :=
  ⟨fun _ => 0, fun _ => by simp, fun a' a'' _ Q₁ Q₂ Q₃ h1 h2 h3 => S.grp a' a'' Q₁ Q₂ Q₃ h1 h2 h3⟩

end StartingFamily

noncomputable def StartingFamily.startData {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] {g : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {j₀ : Fin N} (hK : IsSmallFiniteTypeOverGround g K) (S : TranslationFamilies.TranslationFamily g K a j₀) :
    EntireAdditiveFamilyData (StartingFamily.family S) j₀ where
  ℓ := StartingFamily.pointMap hK S.act S.hf (S.lk.imp fun _ h => ⟨h.1, fun P s hP hs f hf => (h.2 P s hP hs f hf).1⟩)
  ℓi := StartingFamily.pointMap hK S.acti S.hfi (S.lk.imp fun _ h => ⟨h.1, fun P s hP hs f hf => (h.2 P s hP hs f hf).2⟩)
  act_eq b a' Q Q' hQ h := by
    have := S.act_eq b a' Q Q' hQ h
    cases b <;> exact this
  gr := S.gr
  inv := S.inv
  add P s t hP hs ht := ⟨0, one_pos, fun f => by
    show ‖S.act P ![s + t] f - S.act (S.act P ![t]) ![s] f‖ ≤ _
    rw [S.add P s t hP hs ht]; simp⟩
  ne := S.ne
  grℓ := ⟨rfl, rfl⟩

end Desingularization.LogResolution.AdditiveWords

end InitialFamilyData

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization

universe u

theorem existsGaussStartVariable : PushedBall.ExistsGaussStartVariable.{u} := by
  intro k κ _ hP _ _ _ p _ _ hκ g K₀ jT T hK₀ hT hT0 hEa K hK hV _ hF hpc N a j₀ ha M hM hMs
  subst hK
  obtain ⟨hB, hc⟩ := hahnFieldIsLargeComplete k κ p hκ
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k (Desingularization.AbsorbingWords.RealHahnSeries κ)
  haveI := hP.perfect
  have hr : ∀ i, 0 < ‖T i‖₊ := fun i => nnnorm_pos.2 (hT0 i)
  have hF₀ : IsFull (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀ := (isFull_iff_isFull_adjoinTuple hK₀.1 hr hT).2 hF
  have hE₀ : HasLocalMonomialization g (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀ := by
    have h := hEa K₀.val (by rw [IntermediateField.fieldRange_val]; exact hF₀)
    rwa [IntermediateField.fieldRange_val,
      show Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround g K₀.val = g from movedGround_val hK₀.mem_of_mem_ground] at h
  obtain ⟨A, hA⟩ := hK₀.1
  obtain ⟨C, hC, -⟩ := hE₀ A hA ∅ (by simp)
  have hpos : 0 < C.c := by
    rw [← corank_eq_numParamCoords hC, ← corank_adjoinTuple_eq hC hr hT]
    exact hpc
  obtain ⟨u, r, h0, h1, hG, S, hu, hTi, -⟩ :=
    TranslationFamilies.exists_translationFamily q hk (StartingFamily.isCardinalSaturated_residueField_of_isLargeHahnField hB) g K₀ hE₀ hF₀ C hC ⟨0, hpos⟩ T _ hr hT a j₀ ha M hM
      (hB.isSmall_iff_card_lt_card_residueField.1 hMs)
  exact ⟨u, r, h0, h1, hG, StartingFamily.family S, ⟨StartingFamily.startData (hV.1.adjoinTuple hB.triv _) S⟩,
    StartingFamily.family_hasGroupLaw S, S.grTrivial, hu, hTi⟩

end Desingularization.LogResolution.AdditiveWords
