module

public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.OrthonormalFrames.RenameSumEmptyEquiv
public import Desingularization.LogResolution.IsometricExtensions.SeparatingBasisOfPowMem
public import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
public import Desingularization.LogResolution.OrthonormalFrames.FlagTaylorSeriesMap
public import Desingularization.LogResolution.ContractionFlows.RelativePBasisSeparability
public import Desingularization.LogResolution.OrthonormalFrames.SeriesRename

@[expose] public section

section IsometricPointEmbedding

open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

theorem exists_isIsometric_algEquiv_of_cardLtResidueField (hU : FiberSystems.IsometryExtends.{u}) (E : BigIsometricExtension k P) (ι : K →ₐ[k] P) (η : K →ₐ[k] E.Q)
    (hiso : ∀ h, ‖η h‖ = ‖ι h‖) (KK : Set E.Q) (hKK : ∀ h, η h ∈ KK) (hs : CardLtResidueField KK) :
    ∃ g : E.Q ≃ₐ[k] E.Q, FiberSystems.IsIsometric g ∧ ∀ h : K, g (E.i (ι h)) = η h := by
  set f : K →ₐ[k] E.Q := E.i.comp ι with hf
  let e := AlgEquiv.ofInjectiveField f
  let M : Subfield E.Q := f.fieldRange.toSubfield
  let σ : M →+* E.Q := (η.comp e.symm.toAlgHom).toRingHom
  have hσ : ∀ h : K, σ ⟨f h, ⟨h, rfl⟩⟩ = η h := by
    intro h
    show η (e.symm ⟨f h, _⟩) = η h
    congr 1
    apply e.injective
    simp only [AlgEquiv.apply_symm_apply]
    rfl
  have hsiso : ∀ x : M, ‖σ x‖ = ‖(x : E.Q)‖ := by
    intro x
    obtain ⟨h, hh⟩ := x.2
    have hx : x = ⟨f h, ⟨h, rfl⟩⟩ := Subtype.ext hh.symm
    rw [hx, hσ h, hiso h]
    simp [hf, E.iso]
  have hMaxi : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hcard : #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    have h1 : #M = #K := Cardinal.mk_congr e.toEquiv.symm
    have h2 : #K = #(Set.range η) := (Cardinal.mk_range_eq η η.injective).symm
    have h3 : #(Set.range η) ≤ #KK :=
      Cardinal.mk_le_mk_of_subset (by rintro _ ⟨h, rfl⟩; exact hKK h)
    exact lt_of_le_of_lt (h1 ▸ h2 ▸ h3) hs.1
  obtain ⟨g, hgi, hg⟩ := hU E.Q hMaxi M σ hsiso (Or.inl ⟨hs.2, hcard⟩)
  have hk : ∀ c : k, g (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    have hm : algebraMap k E.Q c = f (algebraMap k K c) := by simp [hf]
    have := hg ⟨f (algebraMap k K c), ⟨_, rfl⟩⟩
    rw [hm]; rw [this, hσ]; simp
  refine ⟨AlgEquiv.ofRingEquiv (f := g) hk, hgi, fun h => ?_⟩
  have := hg ⟨f h, ⟨h, rfl⟩⟩
  rw [hσ] at this
  exact this

section
variable {P : Type u} [NormedField P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

theorem hasBoundedCoeffs_seriesMap_and_supNorm_eq (S : TangentModelData p ι t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (S.Φ h) = ‖ι h‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨‖ι h‖, fun I => S.vc.contr h I⟩
  refine ⟨hb, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (S.vc.contr h)) ?_⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_zero_eq_constantCoeff_apply, S.vc.const] at this
  exact this

theorem norm_pointEmbedding_model (L : FieldTower S hj w E) (h : S.M) : ‖L.η h‖ = ‖ι h‖ := by
  obtain ⟨hb, hs⟩ := hasBoundedCoeffs_seriesMap_and_supNorm_eq S h
  let f : L.O := ⟨S.Φ h, (L.O_eq _).2 hb⟩
  rw [← L.ξ_L h f rfl, L.ξ_iso f]
  exact hs

theorem norm_pointEmbedding (hp : p ≠ 0) (L : FieldTower S hj w E) (h : K) : ‖L.η h‖ = ‖ι h‖ := by
  have h1 := norm_pointEmbedding_model L ⟨h ^ p ^ S.a, S.pow_mem h⟩
  simp only [map_pow, norm_pow] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero _ hp)).1 h1

theorem exists_isIsometric_algEquiv_pointEmbedding (hU : FiberSystems.IsometryExtends.{u}) (hp : p ≠ 0) (L : FieldTower S hj w E) :
    ∃ g : E.Q ≃ₐ[k] E.Q, FiberSystems.IsIsometric g ∧ ∀ h : K, g (E.i (ι h)) = L.η h :=
  exists_isIsometric_algEquiv_of_cardLtResidueField hU E ι L.η (norm_pointEmbedding hp L) L.KK
    (fun h => by rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩)
    L.small
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end IsometricPointEmbedding

section TaylorMapVirtualCoordinates

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma charP_subfield [CharP k p] (F : Subfield E.Q) : CharP F p :=
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  RingHom.charP F.subtype F.subtype_injective p

lemma norm_isometric_comp_embedding (g : E.Q ≃ₐ[k] E.Q) (hg : FiberSystems.IsIsometric g) (x : P) : ‖(g.toAlgHom.comp E.i) x‖ = ‖x‖ := by
  show ‖g (E.i x)‖ = ‖x‖
  rw [hg, E.iso]

lemma pointEmbedding_mem_completeField (L : FieldTower S₀ hj w₀ E) (h : K) : L.η h ∈ L.KK := by
  rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩

theorem exists_taylorMap_and_virtualCoordinates [Fact p.Prime] [CharP k p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hFG : FiberSystems.GenericTaylorFiberSystem.{u} k p)
    (hVol : FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p) (hVCF : FiberSystems.VirtualCoordinatesIsFiberSystem.{u} k p) (hU : FiberSystems.IsometryExtends.{u})
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι)) (ht : IsSeparatingBasis k t) (L : FieldTower S₀ hj w₀ E) (Y : TaylorCenterData L) :
    ∃ (ε : Fin n ⊕ Fin 0 → L.KK) (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
      (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε ∧ (∀ x, constantCoeff (tay x) = x) ∧
      (∀ m, tay (ε m) = C (ε m : E.Q) + X m) ∧ (∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) ∧
      Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p L.η Φ ∧
      (∀ h (hh : L.η h ∈ L.KK), tay ⟨L.η h, hh⟩ =
        subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Φ h)) ∧
      FiberSystems.IsFiberSystem (⊥ : IntermediateField k K) t L.η Φ ∧
      (∀ m, (ε (Sum.inl m) : E.Q) = Y.ε m) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP L.KK p := charP_subfield L.KK
  obtain ⟨g, hgi, hg⟩ := exists_isIsometric_algEquiv_pointEmbedding hU hp0 L
  have hR : FiberSystems.IsRelativePBasis (⊥ : IntermediateField k K) t := Desingularization.LogResolution.FiberSystems.GenericTaylorMap.isRelativePBasis_bot_of_isSeparatingBasis t ht
  have hF0 : FiberSystems.IsFiberSystem (⊥ : IntermediateField k K) t ι Y.ΦL := (hVCF K P n ι Y.ΦL Y.vc hsm).1 t ht
  have hΨ : ∀ h, Y.ΦL h ∈ L.O := fun h => (L.O_eq _).2 ⟨_, Y.vc.contr h⟩
  have hX : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := fun l => (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
  let ψ : L.O →+* L.KK := Y.ξL.codRestrict L.KK Y.ξL_mem
  have hψ : ∀ f, (ψ f : E.Q) = Y.ξL f := fun f => rfl
  let ε : Fin n ⊕ Fin 0 → L.KK := Sum.elim (fun l => ψ ⟨X l, hX l⟩) Fin.elim0
  have hεY : ∀ m, (ε (Sum.inl m) : E.Q) = Y.ε m := fun m => by
    show Y.ξL _ = _
    exact (Y.ε_eq m _ rfl).symm
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    have h1 := isOrthonormalPBasis_comp_equiv (sumEmptyEquiv n) Y.opb
    have h2 : Y.ε ∘ sumEmptyEquiv n = ε := by
      funext m
      rcases m with m | m
      · exact Subtype.ext (hεY m).symm
      · exact m.elim0
    rwa [h2] at h1
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap L.KK (Fin n ⊕ Fin 0) ε hopb
  have hψiso : ∀ f : L.O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := fun f => Y.ξL_iso f
  have hξC : ∀ c, (L.KK.subtype) (ψ (algebraMap P L.O c)) = E.i c := by
    intro c
    rw [Subfield.subtype_apply, hψ, Y.ξL_c (algebraMap P L.O c) (algebraMap P L.O c)]
    · exact L.ξ_C c
    · show (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c) = subst Y.c₀ (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c)
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        subst_C]
  have hgξ : ∀ h, g (E.i (ι h)) = (L.KK.subtype) (ψ ⟨Y.ΦL h, hΨ h⟩) := by
    intro h
    rw [hg h, Subfield.subtype_apply, hψ, Y.ξL_L h _ rfl]
  have hsub : FiberSystems.IsIsometric (L.KK.subtype) := fun x => rfl
  obtain ⟨-, -, hQ⟩ := hFG K P n ⊥ t ι Y.ΦL hP hR hF0 hsm L.O L.O_eq hΨ hX L.KK ψ 0 Fin.elim0 T0 hψiso
    hopb hT0
  obtain ⟨η₁, Φ, hη₁, hcoef, hfib⟩ := hQ E.Q L.KK.subtype E.i g E.big hsub hgi hξC hgξ
  have hη : η₁ = L.η := by
    ext h
    rw [hη₁ h, Subfield.subtype_apply, hψ, Y.ξL_L h _ rfl]
  subst hη
  let tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := (MvPowerSeries.map L.KK.subtype).comp T0
  have hmem : ∀ h, L.η h ∈ L.KK := pointEmbedding_mem_completeField L
  have hψη : ∀ h, ψ ⟨Y.ΦL h, hΨ h⟩ = ⟨L.η h, hmem h⟩ := fun h =>
    Subtype.ext (by rw [hψ, Y.ξL_L h _ rfl])
  have hΦ : ∀ h, Φ h = renameSumEmptyEquiv E.Q n (tay ⟨L.η h, hmem h⟩) := by
    intro h
    ext I
    rw [hcoef h I, coeff_renameSumEmptyEquiv, ← hψη h]
    rfl
  let φ : P →ₐ[k] E.Q := g.toAlgHom.comp E.i
  have hφη : φ.comp ι = L.η := by
    ext h
    show g (E.i (ι h)) = _
    rw [hgξ h, hψη h]
    rfl
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (φ.comp ι) ((seriesMapAlgHom φ).comp Y.ΦL) := isVirtualCoordinates_comp_of_norm_eq Y.vc φ (norm_isometric_comp_embedding g hgi)
  rw [hφη] at hvc'
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p L.η Φ := (hVol K E.Q n ⊥ t L.η Φ E.big hR hfib (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L)).2.2.2 rfl _ hvc'
  refine ⟨ε, tay, Φ, hopb, fun x => ?_, fun m => ?_, fun x I => ?_, hvc, fun h hh => ?_, hfib, hεY⟩
  · show constantCoeff (MvPowerSeries.map L.KK.subtype (T0 x)) = x
    rw [constantCoeff_map, hT0.const]
    rfl
  · show MvPowerSeries.map L.KK.subtype (T0 (ε m)) = _
    rw [hT0.gen, map_add, map_C, map_X]
    rfl
  · show ‖coeff I (MvPowerSeries.map L.KK.subtype (T0 x))‖ ≤ ‖x‖
    rw [coeff_map]
    exact hT0.le x I
  · rw [hΦ h, ← renameSumEmptyEquiv_symm_apply]
    exact ((renameSumEmptyEquiv E.Q n).symm_apply_apply _).symm
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end TaylorMapVirtualCoordinates

section TangentModelFiberSystem

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma pointEmbedding_mem_completedFirstVarsField (L : FieldTower S₀ hj w₀ E) (h : S₀.M) : L.η h ∈ L.KKj := by
  have := L.O_le ⟨S₀.Φ h, (L.O_eq _).2 ⟨_, S₀.vc.contr h⟩⟩
  rwa [L.ξ_L h _ rfl] at this

lemma hasseDeriv_eq_zero_of_varsSubset {σ : Type} [Fintype σ] {R : Type u} [NormedField R] {S : Set σ}
    {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (I : σ →₀ ℕ) (m : σ) (hm : m ∈ I.support) (hmS : m ∉ S) :
    hasseDeriv I f = 0 := by
  ext J
  show (∏ s, ((J s + I s).choose (I s) : R)) * coeff (J + I) f = 0
  by_cases h : coeff (J + I) f = 0
  · rw [h, mul_zero]
  · exfalso
    apply hmS
    apply hf _ h m
    rw [Finsupp.mem_support_iff] at hm ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

theorem exists_taylorMap_and_tangentModelData_isFiberSystem [Fact p.Prime] [CharP k p] [PerfectField k] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hFG : FiberSystems.GenericTaylorFiberSystem.{u} k p)
    (hVol : FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p) (hVCF : FiberSystems.VirtualCoordinatesIsFiberSystem.{u} k p) (hU : FiberSystems.IsometryExtends.{u}) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis.{u} k p)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι)) (ht : IsSeparatingBasis k t) (L : FieldTower S₀ hj w₀ E) :
    ∃ (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (S : TangentModelData p L.η t j),
      (∀ x, constantCoeff (tayj x) = x) ∧ (∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m) ∧
      (∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖) ∧
      (∀ (f g : L.O) I, (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g) ∧
      S.M = S₀.M ∧
      (∀ (h : S₀.M) (h' : S.M) I (f : L.O), (h' : K) = h → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I (S₀.Φ h) →
        coeff I (S.Φ h') = L.ξ f) ∧
      (∀ (h : S.M) (hh : L.η h ∈ L.KKj), S.Φ h = tayj ⟨L.η h, hh⟩) ∧
      ∃ y : Fin n → S.M, FiberSystems.IsRelativePBasis (⊥ : IntermediateField k S.M) y ∧
        FiberSystems.IsFiberSystem (⊥ : IntermediateField k S.M) y (L.η.comp S.M.val) S.Φ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP L.KKj p := charP_subfield L.KKj
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨g, hgi, hg⟩ := exists_isIsometric_algEquiv_pointEmbedding hU hp0 L
  obtain ⟨-, y, hy, -⟩ := hSep K n j S₀.a t S₀.M S₀.base_mem ht S₀.pow_mem
  let yM : Fin n → S₀.M :=
    Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S₀.base_mem m⟩ : S₀.M)) y ∘ ArtinSchreierFlows.BaseChangeConjugation.baseSumVerticalEquiv hj
  have hRM : FiberSystems.IsRelativePBasis (⊥ : IntermediateField k S₀.M) yM := ArtinSchreierFlows.BaseChangeConjugation.isRelativePBasis_comp_equiv hy _
  have hF0 : FiberSystems.IsFiberSystem (⊥ : IntermediateField k S₀.M) yM (ι.comp S₀.M.val) S₀.Φ :=
    (hVCF S₀.M P n _ S₀.Φ S₀.vc (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp ι S₀.M.val hsm)).1 yM (ArtinSchreierFlows.BaseChangeConjugation.isSeparatingBasis_of_isRelativePBasis_bot hRM)
  have hΨ : ∀ h, S₀.Φ h ∈ L.O := fun h => (L.O_eq _).2 ⟨_, S₀.vc.contr h⟩
  have hX : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := fun l => (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
  let ψ : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hψ : ∀ f, (ψ f : E.Q) = L.ξ f := fun f => rfl
  let ε : Fin n ⊕ Fin 0 → L.KKj := Sum.elim (fun l => ψ ⟨X l, hX l⟩) Fin.elim0
  have hεj : ∀ m, ε (Sum.inl m) = L.εj m := fun m => Subtype.ext (L.εj_eq m _ rfl).symm
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    have h1 := isOrthonormalPBasis_comp_equiv (sumEmptyEquiv n) L.opbKj
    have h2 : L.εj ∘ sumEmptyEquiv n = ε := by
      funext m
      rcases m with m | m
      · exact (hεj m).symm
      · exact m.elim0
    rwa [h2] at h1
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap L.KKj (Fin n ⊕ Fin 0) ε hopb
  have hψiso : ∀ f : L.O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := fun f => L.ξ_iso f
  have hξC : ∀ c, (L.KKj.subtype) (ψ (algebraMap P L.O c)) = E.i c := fun c => L.ξ_C c
  have hgξ : ∀ h : S₀.M, g (E.i ((ι.comp S₀.M.val) h)) = (L.KKj.subtype) (ψ ⟨S₀.Φ h, hΨ h⟩) := by
    intro h
    rw [AlgHom.comp_apply, hg, Subfield.subtype_apply, hψ, L.ξ_L h _ rfl]
    rfl
  have hsub : FiberSystems.IsIsometric (L.KKj.subtype) := fun x => rfl
  obtain ⟨-, -, hQ⟩ := hFG S₀.M P n ⊥ yM _ S₀.Φ hP hRM hF0 (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp ι S₀.M.val hsm) L.O L.O_eq hΨ hX L.KKj ψ 0 Fin.elim0 T0
    hψiso hopb hT0
  obtain ⟨η₁, Φ, hη₁, hcoef, hfib⟩ := hQ E.Q L.KKj.subtype E.i g E.big hsub hgi hξC hgξ
  have hη : η₁ = L.η.comp S₀.M.val := by
    ext h
    rw [hη₁ h, Subfield.subtype_apply, hψ, L.ξ_L h _ rfl]
    rfl
  subst hη
  let tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q :=
    (renameSumEmptyEquiv E.Q n).toRingHom.comp ((MvPowerSeries.map L.KKj.subtype).comp T0)
  have htayj : ∀ x, tayj x = renameSumEmptyEquiv E.Q n (MvPowerSeries.map L.KKj.subtype (T0 x)) := fun x => rfl
  have htc : ∀ x, constantCoeff (tayj x) = x := by
    intro x
    rw [htayj, constantCoeff_renameSumEmptyEquiv, constantCoeff_map, hT0.const]
    rfl
  have hte : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m := by
    intro m
    rw [htayj, ← hεj m, hT0.gen, map_add, map_C, map_X, map_add, renameSumEmptyEquiv_C, renameSumEmptyEquiv_X_inl]
    rfl
  have htle : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖ := by
    intro x I
    rw [htayj, coeff_renameSumEmptyEquiv, coeff_map]
    exact hT0.le x _
  have hψη : ∀ h : S₀.M, ψ ⟨S₀.Φ h, hΨ h⟩ = ⟨L.η h, pointEmbedding_mem_completedFirstVarsField L h⟩ := fun h =>
    Subtype.ext (by rw [hψ, L.ξ_L h _ rfl])
  have hΦ : ∀ h : S₀.M, Φ h = tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField L h⟩ := by
    intro h
    ext I
    rw [hcoef h I, htayj, coeff_renameSumEmptyEquiv, ← hψη h]
    rfl
  have hac : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x := fun N x =>
    @IsAlgClosed.exists_pow_nat_eq P _ hP.ac x _ (pow_pos (Fact.out : p.Prime).pos N)
  have hTX : ∀ m, tayj ⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ =
      C (L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩) + X m := by
    intro m
    have e : (⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ : L.KKj) = L.εj m :=
      Subtype.ext (L.εj_eq m _ rfl).symm
    rw [e, hte]
    exact congrArg (fun x => C x + X m) (L.εj_eq m _ rfl)
  have hHasse : ∀ (h : S₀.M) I, coeff I (Φ h) =
      L.ξ ⟨hasseDeriv I (S₀.Φ h), (L.O_eq _).2 (PowerDecomposition.hasBoundedCoeffs_hasseDeriv I ((L.O_eq _).1 (hΨ h)))⟩ := by
    intro h I
    have e1 : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField L h⟩ : L.KKj) = ⟨L.ξ ⟨S₀.Φ h, hΨ h⟩, L.O_le _⟩ :=
      Subtype.ext (L.ξ_L h _ rfl).symm
    rw [hΦ h, e1, PowerDecomposition.coeff_taylor_eq_hasseDeriv hac L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le
      tayj htc hTX ⟨S₀.Φ h, hΨ h⟩ I]
  let φ : P →ₐ[k] E.Q := g.toAlgHom.comp E.i
  have hφη : φ.comp (ι.comp S₀.M.val) = L.η.comp S₀.M.val := by
    ext h
    show g (E.i (ι h)) = L.η h
    exact hg h
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (φ.comp (ι.comp S₀.M.val)) ((seriesMapAlgHom φ).comp S₀.Φ) :=
    isVirtualCoordinates_comp_of_norm_eq S₀.vc φ (norm_isometric_comp_embedding g hgi)
  rw [hφη] at hvc'
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (L.η.comp S₀.M.val) Φ := (hVol S₀.M E.Q n ⊥ yM _ Φ E.big hRM hfib
    (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp L.η S₀.M.val (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L))).2.2.2 rfl _ hvc'
  have hbase : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ ⟨t m.1, S₀.base_mem m⟩) := by
    intro m I hI m' hm'
    by_contra hc
    apply hI
    rw [hHasse]
    have h0 : hasseDeriv I (S₀.Φ ⟨t m.1, S₀.base_mem m⟩) = 0 :=
      hasseDeriv_eq_zero_of_varsSubset (S₀.base m) I m' hm' hc
    have e : (⟨hasseDeriv I (S₀.Φ ⟨t m.1, S₀.base_mem m⟩), (L.O_eq _).2 (PowerDecomposition.hasBoundedCoeffs_hasseDeriv I
        ((L.O_eq _).1 (hΨ _)))⟩ : L.O) = 0 := Subtype.ext h0
    rw [e, map_zero]
  let S : TangentModelData p L.η t j :=
    { M := S₀.M, a := S₀.a, pow_mem := S₀.pow_mem, base_mem := S₀.base_mem, Φ := Φ, vc := hvc,
      base := hbase }
  have hgen : ∀ (f g : L.O) I, (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g := by
    intro f g I hg
    rw [PowerDecomposition.coeff_taylor_eq_hasseDeriv hac L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le
      tayj htc hTX f I]
    congr 1
    exact Subtype.ext hg.symm
  refine ⟨tayj, S, htc, hte, htle, hgen, rfl, fun h h' I f hh hf => ?_, fun h hh => ?_, yM, hRM, hfib⟩
  · have e : h' = h := Subtype.ext hh
    subst e
    show coeff I (Φ h') = L.ξ f
    rw [hHasse]
    congr 1
    exact Subtype.ext hf.symm
  · show Φ h = _
    rw [hΦ h]
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end TangentModelFiberSystem

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma completedFirstVarsField_le_completeField (L : FieldTower S₀ hj w₀ E) : L.KKj ≤ L.KK := by
  rw [L.KK_eq]
  exact le_sup_left

lemma norm_le_one_of_isOrthonormalPBasis [Fact p.Prime] {F : Type u} [NormedField F] {σ : Type} [Fintype σ] [DecidableEq σ]
    {u : σ → F} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : σ) : ‖u m‖ ≤ 1 :=
  (h.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

noncomputable def taylorCoordDiff (L : FieldTower S₀ hj w₀ E) (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  fun m => tay ⟨L.εj m, completedFirstVarsField_le_completeField L (L.εj m).2⟩ - C (L.εj m : E.Q)

lemma coeffNormLeOne_sub_C {σ : Type} {F : Type u} [NormedField F] (f : MvPowerSeries σ F) (a : F)
    (h0 : constantCoeff f = a) (h : ∀ I, ‖coeff I f‖ ≤ 1) : CoeffNormLeOne (f - C a) := by
  classical
  intro I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, constantCoeff_C, sub_self, norm_zero]
    exact zero_le_one
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    exact h I

theorem taylorMap_eq_subst_taylorCoordDiff [Fact p.Prime] [CharP k p] (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (htc : ∀ x, constantCoeff (tay x) = x)
    (htle : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (hjc : ∀ x, constantCoeff (tayj x) = x)
    (hje : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m) :
    (∀ m, CoeffNormLeOne (taylorCoordDiff L tay m) ∧ constantCoeff (taylorCoordDiff L tay m) = 0) ∧
    ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst (taylorCoordDiff L tay) (tayj x) := by
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hc0 : ∀ m, constantCoeff (taylorCoordDiff L tay m) = 0 := by
    intro m
    rw [taylorCoordDiff, map_sub, htc, constantCoeff_C, sub_self]
  have hint : ∀ m, CoeffNormLeOne (taylorCoordDiff L tay m) := by
    intro m
    apply coeffNormLeOne_sub_C _ _ (htc _)
    intro I
    exact le_trans (htle _ I) (norm_le_one_of_isOrthonormalPBasis L.opbKj m)
  refine ⟨fun m => ⟨hint m, hc0 m⟩, ?_⟩
  have hs : HasSubst (taylorCoordDiff L tay) := hasSubst_of_constantCoeff_zero hc0
  let φ : L.KKj →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := tay.comp (Subfield.inclusion (completedFirstVarsField_le_completeField L))
  let ψ : L.KKj →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := (substAlgHom hs).toRingHom.comp tayj
  have hψ : ∀ x, ψ x = subst (taylorCoordDiff L tay) (tayj x) := fun x => by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substAlgHom_apply]
  have heq : φ = ψ := by
    apply ringHom_eq_of_isOrthonormalPBasis L.opbKj
    · intro x
      rw [hψ, RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero hc0, hjc]
      exact htc _
    · intro m
      rw [hψ, hje, subst_add hs, subst_C, subst_X hs]
      show tay _ = _
      simp only [taylorCoordDiff]
      abel
  intro x hx
  rw [← hψ, ← heq]
  rfl

theorem exists_taylorMap_baseField [Fact p.Prime] [CharP k p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (htc : ∀ x, constantCoeff (tay x) = x) :
    ∃ tay' : L.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, (∀ x, constantCoeff (tay' x) = x) ∧
      (∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m) ∧ (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ x : L.K', tay ⟨x, L.le₂ x.2⟩ =
        subst (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (tay' x) := by
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CharP L.K' p := charP_subfield L.K'
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap L.K' (Fin j) L.u L.opb
  let st : Fin j → MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
    fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)
  have hst0 : ∀ i, constantCoeff (st i) = 0 := fun i => by
    simp only [st, map_sub, htc, constantCoeff_C, sub_self]
  have hs : HasSubst st := hasSubst_of_constantCoeff_zero hst0
  let tay' : L.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := (MvPowerSeries.map L.K'.subtype).comp T0
  have hc : ∀ x, constantCoeff (tay' x) = x := fun x => by
    simp only [tay', RingHom.comp_apply, constantCoeff_map, hT0.const x]
    rfl
  have hu : ∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m := fun m => by
    simp only [tay', RingHom.comp_apply, hT0.gen m, map_add, map_C, map_X]
    rfl
  let φ : L.K' →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := tay.comp (Subfield.inclusion L.le₂)
  let ψ : L.K' →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := (substAlgHom hs).toRingHom.comp tay'
  have hψ : ∀ x, ψ x = subst st (tay' x) := fun x => by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substAlgHom_apply]
  have heq : φ = ψ := by
    apply ringHom_eq_of_isOrthonormalPBasis L.opb
    · intro x
      rw [hψ, RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero hst0, hc]
      exact htc _
    · intro m
      rw [hψ, hu, subst_add hs, subst_C, subst_X hs]
      show tay _ = _
      simp only [st]
      abel
  refine ⟨tay', hc, hu, fun x I => ?_, fun x => ?_⟩
  · simp only [tay', RingHom.comp_apply, coeff_map]
    exact hT0.le x I
  · rw [← hψ, ← heq]
    rfl
end

section
open Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation Desingularization.LogResolution.DeckTransformations.RenameVariables
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma varsSubset_rename (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (MvPowerSeries.rename (baseEmbedding hj) f) := by
  intro I hI m hm
  by_contra hc
  apply hI
  apply coeff_rename_eq_zero
  rintro ⟨I', hI'⟩
  rw [← Finsupp.embDomain_eq_mapDomain] at hI'
  subst hI'
  exact hc (lt_of_mem_support_embDomain_baseEmbedding hj I' hm)

lemma coeff_eq_zero_of_varsSubset_of_mem_support {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f)
    {I : Fin n →₀ ℕ} {m : Fin n} (hm : m ∈ I.support) (hmj : ¬ (m : ℕ) < j) : coeff I f = 0 := by
  by_contra h
  exact hmj (hf I h m hm)

theorem hasseDeriv_rename (hj : j ≤ n) (I : Fin j →₀ ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv (Finsupp.embDomain (baseEmbedding hj) I) (MvPowerSeries.rename (baseEmbedding hj) g) = MvPowerSeries.rename (baseEmbedding hj) (hasseDeriv I g) := by
  classical
  ext J
  by_cases hJ : ∀ m ∈ J.support, (m : ℕ) < j
  · obtain ⟨J', rfl⟩ := exists_embDomain_baseEmbedding_eq hj hJ
    rw [coeff_embDomain_rename]
    show (∏ s, (((Finsupp.embDomain (baseEmbedding hj) J') s + (Finsupp.embDomain (baseEmbedding hj) I) s).choose
        ((Finsupp.embDomain (baseEmbedding hj) I) s) : P)) *
        coeff (Finsupp.embDomain (baseEmbedding hj) J' + Finsupp.embDomain (baseEmbedding hj) I) (MvPowerSeries.rename (baseEmbedding hj) g) =
      (∏ s, ((J' s + I s).choose (I s) : P)) * coeff (J' + I) g
    rw [← Finsupp.embDomain_add, coeff_embDomain_rename]
    congr 1
    symm
    apply Fintype.prod_of_injective (baseEmbedding hj) (baseEmbedding hj).injective
    · intro s hs
      have h1 : (Finsupp.embDomain (baseEmbedding hj) J') s = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by simpa using hs)
      have h2 : (Finsupp.embDomain (baseEmbedding hj) I) s = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by simpa using hs)
      rw [h1, h2]
      simp
    · intro s
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
  · push Not at hJ
    obtain ⟨m, hm, hmj⟩ := hJ
    rw [coeff_eq_zero_of_varsSubset_of_mem_support (varsSubset_rename hj _) hm (not_lt.2 hmj)]
    show (∏ s, ((J s + (Finsupp.embDomain (baseEmbedding hj) I) s).choose
        ((Finsupp.embDomain (baseEmbedding hj) I) s) : P)) *
        coeff (J + Finsupp.embDomain (baseEmbedding hj) I) (MvPowerSeries.rename (baseEmbedding hj) g) = 0
    rw [coeff_eq_zero_of_varsSubset_of_mem_support (varsSubset_rename hj _) (m := m) ?_ (not_lt.2 hmj), mul_zero]
    rw [Finsupp.mem_support_iff] at hm ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
