module

public import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties
public import Desingularization.LogResolution.AdditivePolynomials.SupportedBelow
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section OriginFixingAutomorphism

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.InjectivePolydiscAutomorphism
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isAutFixingOrigin_of_injOn_polydisc [CharP P p] [CompleteSpace P] (hT : FiberSystems.TowerProperties.{u} p) (hM : FiberSystems.IsMaximalValuedField P)
    {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : FiberSystems.IsArtinSchreierTower p r w)
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) → a = a') :
    FiberSystems.IsAutFixingOrigin w := by
  have hac : IsAlgClosed P := hM.ac
  obtain ⟨-, -, -, hQ⟩ := hT j P hM r w ht
  obtain ⟨-, -, hcard⟩ := hQ P (RingHom.id P) (fun x => rfl)
  have h1 := hcard hac (fun _ => 0) (fun m => by simp)
  have e : ∀ m, map (RingHom.id P) (w m) = w m := fun m => by simp
  simp only [e] at h1
  have hle : {a : Fin j → P | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = (fun _ => (0 : P)) m}.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    exact hinj a b ha hb fun m => (hA m).trans (hB m).symm
  rw [h1] at hle
  have hp1 : p ^ r ≤ 1 := by exact_mod_cast hle
  have hr0 : r = 0 := by
    by_contra hr
    have := Nat.one_lt_pow hr (Fact.out : p.Prime).one_lt
    omega
  subst hr0
  cases ht with
  | base v hv => exact hv

theorem exists_hasBoundedCoeffs_eq_subst [CompleteSpace P] {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : FiberSystems.IsAutFixingOrigin w) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ∃ g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧ g = subst w g' := by
  obtain ⟨σ', hσ, hwσ, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hw.1
  obtain ⟨ρ, h0, h1, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw.1
  obtain ⟨ρ', h0', h1', hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  have hA2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left ρ ρ')
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_right ρ ρ')
  have hm0 : 0 ≤ max ρ ρ' := le_max_of_le_left h0
  have hm1 : max ρ ρ' < 1 := max_lt h1 h1'
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA2' hm0 hm1.le hg, ?_⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw.2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA2 hA2' hm0 hm1 hg]
  have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (σ' m)) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := funext hwσ
  rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

theorem hasBoundedCoeffs_of_baseToAll {n : ℕ} (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun d => by rw [← BlockHomogeneity.coeff_mapDomain_castLE_baseToAll hj g d]; exact hC _⟩

end Desingularization.LogResolution.AnalyticFrames.InjectivePolydiscAutomorphism

end OriginFixingAutomorphism

section WholeLevelProperties

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.InjectivePolydiscAutomorphism

theorem wholeLevelProperties_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : FiberSystems.TowerProperties.{u} p) : WholeLevelProperties k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj _ _ _ Y _ _ _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CompleteSpace Y.P₀ := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete Y.big₀.sph
  have hw0 : FiberSystems.IsAutFixingOrigin Y.w₀ := by
    obtain ⟨r, hr⟩ := Y.st₀.tow
    exact isAutFixingOrigin_of_injOn_polydisc hT ⟨Y.big₀.ac, Y.big₀.sph, Y.big₀.onto⟩ hr fun a a' ha ha' h =>
      (show Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a' from (Y.st₀.sep a a' ha ha').1 h).2
  have hw : FiberSystems.IsAutFixingOrigin Y.w := by
    obtain ⟨r, hr⟩ := Y.st.tow
    exact isAutFixingOrigin_of_injOn_polydisc hT ⟨Y.T.big.ac, Y.T.big.sph, Y.T.big.onto⟩ hr fun a a' ha ha' h =>
      (show Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a' from (Y.st.sep a a' ha ha').1 h).2
  refine ⟨?_, hw0.1, hw.1⟩
  rw [Y.Kj_eq]
  refine sup_eq_left.mpr (Subfield.closure_le.mpr ?_)
  rintro x ⟨f, g, hfg, rfl⟩
  have hfB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) := (Y.O_eq f).1 f.2
  have hgB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_baseToAll hj (hfg ▸ hfB)
  obtain ⟨g', hg', rfl⟩ := exists_hasBoundedCoeffs_eq_subst hw0 hgB
  exact Y.K'_O f g' hg' hfg

end Desingularization.LogResolution.AnalyticFrames

end WholeLevelProperties
