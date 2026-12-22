module

public import Desingularization.LogResolution.AdditivePolynomials.ReductionTriviality
public import Desingularization.LogResolution.AdditivePolynomials.NearIdentityCombination
public import Desingularization.LogResolution.AdditivePolynomials.ExpansionData
public import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties

@[expose] public section

section DeckActionSetup

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n}

def idExtension (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : BigIsometricExtension k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩

lemma map_idExtension_embedding (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (f : MvPowerSeries (Fin (n - j)) P) :
    map ((idExtension hbig).i : P →+* (idExtension hbig).Q) f = f := by
  ext I
  rw [coeff_map]
  rfl

lemma countable_deckGroupAction_group (U : FramedSeriesSetting k p η j) (D : DeckGroupAction U) : (D.Γ : Set (U.AA ≃+* U.AA)).Countable := by
  have hsub : (D.Γ : Set (U.AA ≃+* U.AA)) ⊆
      ⋃ i : ℕ, {δ | δ ∈ D.Γ ∧ D.d δ ≤ 1 - 1 / ((i : ℝ) + 2)} := by
    intro δ hδ
    obtain ⟨h0, h1⟩ := D.d_lt δ hδ
    obtain ⟨i, hi⟩ := exists_nat_gt (1 / (1 - D.d δ))
    refine Set.mem_iUnion.2 ⟨i, hδ, ?_⟩
    have hpos : 0 < 1 - D.d δ := by linarith
    have h2 : 1 / ((i : ℝ) + 2) ≤ 1 - D.d δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hi
      nlinarith
    linarith
  refine Set.Countable.mono hsub (Set.countable_iUnion fun i => (D.fin _ ?_).countable)
  have : (0 : ℝ) < 1 / ((i : ℝ) + 2) := by positivity
  linarith

noncomputable def setupOfDeckAction (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting)
    (hUF : U.BuiltFrom Y.T.toUltrametricSetting F) (hKj : Y.Kj = Y.T.K') (D : DeckGroupAction U) (hcls : DeckGroupAction.BlockClassesAreDecks U Y.Hj D) :
    ExpansionData k P η Y.S.M (n - j) where
  ex := Y.Hj.ex
  restr := Y.Hj.restr
  const := Y.Hj.const
  cls := Y.Hj.cls
  coord := Y.Hj.coord
  trans := fun z hz => by
    obtain ⟨g, hg, hgη, hgB⟩ := Y.Hj.trans (idExtension U.big) z hz
    refine ⟨g, hg, fun h => ?_, fun r c h => ?_⟩
    · have := hgη h; rw [map_idExtension_embedding] at this; exact this
    · have := hgB r c h; simp only [map_idExtension_embedding] at this; exact this
  K' := U.K'
  hval := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
    exact ⟨x, U.le₁ hx, hxr⟩
  sph := U.sph
  le_supNorm_of_orthogonal := fun r h A hA hort y a => by
    have hA' : ∀ a l, A a l ∈ Y.Kj := fun a l => by rw [hKj, ← hUF.K']; exact hA a l
    have := Y.hull_matrix_compatible r h (fun a l => ⟨A a l, hA' a l⟩) (fun y' a' => by
      have := hort (fun b => (y' b : P)) (fun b => by rw [hUF.K', ← hKj]; exact (y' b).2) a'
      exact this) y a
    exact this
  AA := U.AA
  K'_AA := fun x hx => U.aff.2.2.1 hx
  hL := U.hL
  Γ := D.Γ
  iso := D.iso
  apply_image_eq := D.fixes_embedding
  base := fun δ hδ y hy => (D.base δ hδ y hy).1
  cnt := countable_deckGroupAction_group U D
  cls1 := hcls.1
  cls2 := hcls.2.1
  cls3 := hcls.2.2
  N := U.N
  K'_N := fun x hx => U.le₂ (U.aff.2.2.1 hx)
  ηN := fun g => U.le₂ (U.hL g)
  small := U.small
  ac := U.big.ac
  sphP := U.big.sph
  onto := U.big.onto

variable (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting)
  (hUF : U.BuiltFrom Y.T.toUltrametricSetting F) (hKj : Y.Kj = Y.T.K') (D : DeckGroupAction U) (hcls : DeckGroupAction.BlockClassesAreDecks U Y.Hj D)

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end DeckActionSetup

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames

namespace GenericExpansion
namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

theorem exists_isSmallSubfield : ∃ A : Subfield P, S.IsSmallSubfield A := by
  have hc0 : ℵ₀ ≤ max #S.N ℵ₀ := le_max_right _ _
  have hT₀ : #((S.N : Set P) ∪ S.expansionCoeffSet : Set P) ≤ max #S.N ℵ₀ :=
    mk_union_le_of_le (le_max_left _ _) S.card_expansionCoeffSet_le hc0
  obtain ⟨A₀, hA₀T, -, -, hA₀c⟩ := exists_subfield_map_mem_card_le (RingEquiv.refl P) ((S.N : Set P) ∪ S.expansionCoeffSet)
  exact ⟨A₀, S.isSmallSubfield_of_card_le A₀ (fun x hx => hA₀T (Or.inl hx)) (fun x hx => hA₀T (Or.inr hx))
    (hA₀c.trans (max_le hT₀ hc0))⟩

theorem exists_norm_sum_mul_sub_sub_one_lt_one_of_ne_one [CompleteSpace P] (hU : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hne : δ ≠ 1) : ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  obtain ⟨A, hA⟩ := S.exists_isSmallSubfield
  refine S.exists_norm_sum_sub_one_lt_one_of_forall_eval_ne hA hδ fun u => ?_
  by_contra hcon
  push Not at hcon
  choose z₀ hz₀ hz₀r using fun i => exists_norm_le_one_residue_eq (u i)
  have hu : (fun l => residue (z₀ l)) = u := funext hz₀r
  exact hne (S.eq_one_of_eval_reduction_eq hU hδ hz₀ (by rw [hu]; exact hcon))

end ExpansionData
end GenericExpansion

theorem deckGroupOfBlockClassification_of_isometryExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) (htop : WholeLevelProperties k p) : DeckGroupOfBlockClassification k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hfr hsj Y hsF heF hkap _ _ _ F U hUF D hcls
  obtain ⟨hUF⟩ := hUF
  have hKj : Y.Kj = Y.T.K' := (htop K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap).1
  haveI : CompleteSpace P := Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs.completeSpace_of_sphericallyComplete U.big.sph
  refine ⟨D.iso, D.fixes_embedding, fun δ hδ => ⟨D.d δ, (D.d_lt δ hδ).2, fun y hy => D.base δ hδ y hy⟩,
    fun δ hδ hne => ?_⟩
  exact (GenericExpansion.setupOfDeckAction Y U F hUF hKj D hcls).exists_norm_sum_mul_sub_sub_one_lt_one_of_ne_one hU hδ hne

end Desingularization.LogResolution.AnalyticFrames
