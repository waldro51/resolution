module

public import Desingularization.LogResolution.ContractionFlows.VisibleFlows
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems

@[expose] public section

section BoundedSeriesIsometryMap

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q Q' : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField Q'] [IsUltrametricDist Q']

lemma mk_normResidueField_le_of_isometry (f : Q →+* Q') (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q') := by
  let g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q' :=
    (f.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q') fun x => by
      rw [RingHom.comp_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers, hf]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2
  have : IsLocalHom g := ⟨fun a ha => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff] at ha ⊢
    have : ((g a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q') : Q') = f a := rfl
    rwa [this, hf] at ha⟩
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map g).injective

variable (j : Q →+* Q')

noncomputable def subfieldEquivMap (S : Subfield Q) : S ≃+* S.map j :=
  RingEquiv.ofBijective
    ((j.comp S.subtype).codRestrict (S.map j) fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
    ⟨fun x y h => Subtype.ext (j.injective (congrArg Subtype.val h)),
     fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

@[simp] lemma coe_subfieldEquivMap (S : Subfield Q) (x : S) : ((subfieldEquivMap j S x : S.map j) : Q') = j x := rfl

lemma apply_subfieldEquivMap_symm (S : Subfield Q) (y : S.map j) : j ((subfieldEquivMap j S).symm y : Q) = y := by
  rw [← coe_subfieldEquivMap, RingEquiv.apply_symm_apply]

lemma apply_mem_map (S : Subfield Q) {x : Q} (hx : x ∈ S) : j x ∈ S.map j :=
  Subfield.mem_map.2 ⟨x, hx, rfl⟩

lemma hasBoundedCoeffs_map_of_isometry {S T : Type u} [NormedField S] [NormedField T] (e : S →+* T)
    (he : ∀ x, ‖e x‖ = ‖x‖) {f : PowerSeries S} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.map e f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun I => by
    show ‖e (coeff I f)‖ ≤ B
    rw [he]; exact hB I⟩

lemma supNorm_map_of_isometry {S T : Type u} [NormedField S] [NormedField T] (e : S →+* T)
    (he : ∀ x, ‖e x‖ = ‖x‖) (f : PowerSeries S) : Desingularization.NonarchimedeanAnalysis.supNorm (PowerSeries.map e f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I
  show ‖e (coeff I f)‖ = _
  rw [he]

lemma isOrthonormalPBasis_map_of_isometry (p : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] {E E' : Type u} [NormedField E]
    [NormedField E'] (e : E ≃+* E') (he : ∀ x, ‖e x‖ = ‖x‖) {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => e (u m)) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 (e.symm x)
    refine ⟨fun I => e (a I), ?_⟩
    rw [← e.apply_symm_apply x, ha, map_sum]
    simp [map_mul, map_prod, map_pow]
  · have h := hu.2 (fun I => e.symm (a I)) J
    have hs : e (∑ I, (∏ m, u m ^ (I m : ℕ)) * (e.symm (a I)) ^ p) =
        ∑ I, (∏ m, e (u m) ^ (I m : ℕ)) * a I ^ p := by
      simp [map_sum, map_mul, map_prod, map_pow]
    refine ⟨?_, fun m => by rw [he]; exact h.2 m⟩
    rw [← hs, he]
    have : ‖e.symm (a J)‖ = ‖a J‖ := by rw [← he, RingEquiv.apply_symm_apply]
    rw [← this]; exact h.1

variable {j} (hj : ∀ x, ‖j x‖ = ‖x‖)
include hj

lemma isClosed_subfieldMap_of_isClosed [CompleteSpace Q] (S : Subfield Q) (hS : IsClosed (S : Set Q)) :
    IsClosed ((S.map j : Subfield Q') : Set Q') := by
  have hiso : Isometry j := AddMonoidHomClass.isometry_of_norm j hj
  rw [Subfield.coe_map]
  exact ((hiso.isUniformInducing.isComplete_iff).2 hS.isComplete).isClosed

lemma norm_subfieldEquivMap_symm (S : Subfield Q) (y : S.map j) : ‖(subfieldEquivMap j S).symm y‖ = ‖y‖ := by
  have : ‖subfieldEquivMap j S ((subfieldEquivMap j S).symm y)‖ = ‖(subfieldEquivMap j S).symm y‖ := hj _
  rw [RingEquiv.apply_symm_apply] at this; exact this.symm

noncomputable def pullBoundedSeries (S : Subfield Q) (f : {f : PowerSeries (S.map j) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) :
    {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.map ((subfieldEquivMap j S).symm : S.map j →+* S) f.1,
    hasBoundedCoeffs_map_of_isometry _ (norm_subfieldEquivMap_symm hj S) f.2⟩

noncomputable def pushBoundedSeries (S : Subfield Q) (f : {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) :
    {f : PowerSeries (S.map j) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.map ((subfieldEquivMap j S) : S →+* S.map j) f.1, hasBoundedCoeffs_map_of_isometry _ (fun x => hj x) f.2⟩

lemma pullBoundedSeries_pushBoundedSeries (S : Subfield Q) (f : {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) :
    pullBoundedSeries hj S (pushBoundedSeries hj S f) = f := by
  apply Subtype.ext
  ext n
  simp [pullBoundedSeries, pushBoundedSeries, PowerSeries.coeff_map]

noncomputable def boundedSeriesFieldMap [CompleteSpace Q] {N₀ N : Subfield Q} (Z : BoundedSeriesField N₀ N) :
    BoundedSeriesField (N₀.map j) (N.map j) where
  ζ f := j (Z.ζ (pullBoundedSeries hj N₀ f))
  mem f := apply_mem_map j N (Z.mem _)
  add f g h e := by
    rw [← map_add, ← Z.add (pullBoundedSeries hj N₀ f) (pullBoundedSeries hj N₀ g) (pullBoundedSeries hj N₀ h)
      (by simp only [pullBoundedSeries, e, map_add])]
  mul f g h e := by
    rw [← map_mul, ← Z.mul (pullBoundedSeries hj N₀ f) (pullBoundedSeries hj N₀ g) (pullBoundedSeries hj N₀ h)
      (by simp only [pullBoundedSeries, e, map_mul])]
  iso f := by rw [hj, Z.iso]; exact supNorm_map_of_isometry _ (norm_subfieldEquivMap_symm hj N₀) _
  cst c f e := by
    rw [Z.cst ((subfieldEquivMap j N₀).symm c) (pullBoundedSeries hj N₀ f) (by simp only [pullBoundedSeries, e, PowerSeries.map_C]; rfl),
      apply_subfieldEquivMap_symm]
  dense x hx ε hε := by
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨f, g, hfg⟩ := Z.dense y hy ε hε
    refine ⟨pushBoundedSeries hj N₀ f, pushBoundedSeries hj N₀ g, ?_⟩
    rw [pullBoundedSeries_pushBoundedSeries, pullBoundedSeries_pushBoundedSeries, ← map_div₀, ← map_sub, hj]; exact hfg
  closed := isClosed_subfieldMap_of_isClosed hj N Z.closed

end
end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap

end BoundedSeriesIsometryMap

section ExtensionMap

section BoundedSeriesPushPull

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

abbrev extensionComp (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q) : BigIsometricExtension k P where
  Q := E'.Q
  big := E'.big
  i := E'.i.comp Z.E.i
  iso x := by rw [AlgHom.comp_apply, E'.iso, Z.E.iso]

variable (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q)

lemma norm_embedding_apply : ∀ x, ‖(E'.i : Z.E.Q →+* E'.Q) x‖ = ‖x‖ := E'.iso

lemma embedding_coeff_pullBoundedSeries (S : Subfield Z.E.Q) (f : {f : PowerSeries (S.map (E'.i : Z.E.Q →+* E'.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f})
    (m : ℕ) : (E'.i : Z.E.Q →+* E'.Q) ((PowerSeries.coeff m (pullBoundedSeries (norm_embedding_apply Z E') S f).1 : S) : Z.E.Q) =
      ((PowerSeries.coeff m f.1 : S.map (E'.i : Z.E.Q →+* E'.Q)) : E'.Q) := by
  simp only [pullBoundedSeries, PowerSeries.coeff_map]
  exact apply_subfieldEquivMap_symm _ S _

lemma coeff_pushBoundedSeries (S : Subfield Z.E.Q) (f : {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) (m : ℕ) :
    ((PowerSeries.coeff m (pushBoundedSeries (norm_embedding_apply Z E') S f).1 : S.map (E'.i : Z.E.Q →+* E'.Q)) : E'.Q) =
      (E'.i : Z.E.Q →+* E'.Q) ((PowerSeries.coeff m f.1 : S) : Z.E.Q) := by
  simp only [pushBoundedSeries, PowerSeries.coeff_map]
  rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap

end BoundedSeriesPushPull

section ExtensionMap

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q)

noncomputable def mapExtension : FlowStartData W :=
  haveI : CompleteSpace Z.E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  { E := extensionComp Z E'
    N₀ := Z.N₀.map (E'.i : Z.E.Q →+* E'.Q)
    N₀_eq := by rw [Z.N₀_eq, Subfield.map_map]; rfl
    N := Z.N.map (E'.i : Z.E.Q →+* E'.Q)
    Z := boundedSeriesFieldMap (norm_embedding_apply Z E') Z.Z
    small := by
      have h1 := mk_normResidueField_le_of_isometry (E'.i : Z.E.Q →+* E'.Q) (norm_embedding_apply Z E')
      refine ⟨?_, lt_of_lt_of_le Z.small.2 h1⟩
      have h2 : Cardinal.mk ((Z.N.map (E'.i : Z.E.Q →+* E'.Q) : Subfield E'.Q) : Set E'.Q) =
          Cardinal.mk (Z.N : Set Z.E.Q) := by
        rw [Subfield.coe_map]
        exact Cardinal.mk_image_eq (RingHom.injective (E'.i : Z.E.Q →+* E'.Q))
      rw [h2]; exact lt_of_lt_of_le Z.small.1 h1
    b₀ := subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N Z.b₀
    b₀_eq := fun f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries (norm_embedding_apply Z E') Z.N₀ f)) = _
      rw [Z.b₀_eq _ (by simp only [pullBoundedSeries, hf, PowerSeries.map_X])]; rfl
    κ := RingHom.comp (E'.i : Z.E.Q →+* E'.Q) Z.κ
    κ_eq := fun x f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.κ x) =
        (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries (norm_embedding_apply Z E') Z.N₀ f))
      congr 1
      refine Z.κ_eq x _ fun m => (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) ?_
      rw [embedding_coeff_pullBoundedSeries, hf m, map_mul, map_pow, map_neg, map_one]; rfl
    κ_iso := fun x => by rw [RingHom.comp_apply, norm_embedding_apply, Z.κ_iso]
    Kb := Z.Kb.map (E'.i : Z.E.Q →+* E'.Q)
    Kb_le := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      exact Subfield.mem_map.2 ⟨y, Z.Kb_le hy, rfl⟩
    Kb_closed := isClosed_subfieldMap_of_isClosed (norm_embedding_apply Z E') Z.Kb Z.Kb_closed
    Kb_mem := fun f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries (norm_embedding_apply Z E') Z.N₀ f)) ∈
        Z.Kb.map (E'.i : Z.E.Q →+* E'.Q)
      refine apply_mem_map (E'.i : Z.E.Q →+* E'.Q) _ (Z.Kb_mem _ fun m => ?_)
      obtain ⟨x, hx⟩ := hf m
      exact ⟨x, (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) (by rw [embedding_coeff_pullBoundedSeries, hx]; rfl)⟩
    Kb_dense := fun x hx ε hε => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      obtain ⟨f, g, hfg, hlt⟩ := Z.Kb_dense y hy ε hε
      refine ⟨pushBoundedSeries (norm_embedding_apply Z E') Z.N₀ f, pushBoundedSeries (norm_embedding_apply Z E') Z.N₀ g, fun m => ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := (hfg m).1; exact ⟨x, by rw [coeff_pushBoundedSeries, hx]; rfl⟩
      · obtain ⟨x, hx⟩ := (hfg m).2; exact ⟨x, by rw [coeff_pushBoundedSeries, hx]; rfl⟩
      · show ‖(E'.i : Z.E.Q →+* E'.Q) y -
          (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries _ _ (pushBoundedSeries (norm_embedding_apply Z E') _ f))) /
          (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries _ _ (pushBoundedSeries (norm_embedding_apply Z E') _ g)))‖ < ε
        rw [pullBoundedSeries_pushBoundedSeries, pullBoundedSeries_pushBoundedSeries, ← map_div₀, ← map_sub, norm_embedding_apply]; exact hlt
    us := fun a => subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb (Z.us a)
    us_eq := ⟨fun i => by simp [Z.us_eq.1 i], fun a => by simp [Z.us_eq.2 a]⟩
    opb_s := isOrthonormalPBasis_map_of_isometry p (subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb) (fun x => norm_embedding_apply Z E' x) Z.opb_s
    ue := fun a => subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb (Z.ue a)
    ue_eq := ⟨fun i => by simp [Z.ue_eq.1 i], fun a => by simp [Z.ue_eq.2 a]⟩
    opb_e := isOrthonormalPBasis_map_of_isometry p (subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb) (fun x => norm_embedding_apply Z E' x) Z.opb_e
    ε := fun a => subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N (Z.ε a)
    ε_eq := ⟨fun m => by simp [Z.ε_eq.1 m], fun a => by rw [Z.ε_eq.2 a]⟩
    opbN := isOrthonormalPBasis_map_of_isometry p (subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N) (fun x => norm_embedding_apply Z E' x) Z.opbN
    taylor := (MvPowerSeries.map (E'.i : Z.E.Q →+* E'.Q)).comp (Z.taylor.comp
      ((subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N).symm : Z.N.map (E'.i : Z.E.Q →+* E'.Q) →+* Z.N))
    constantCoeff_taylor := fun x => by
      simp only [RingHom.comp_apply, constantCoeff_map, Z.constantCoeff_taylor]
      exact apply_subfieldEquivMap_symm _ _ _
    taylor_ambientCoords := fun m => by
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Z.taylor_ambientCoords,
        map_add, map_C, map_X]
      rfl
    norm_coeff_taylor_le := fun x I => by
      rw [RingHom.comp_apply, coeff_map, norm_embedding_apply]
      exact (Z.norm_coeff_taylor_le _ I).trans (le_of_eq (norm_subfieldEquivMap_symm (norm_embedding_apply Z E') Z.N x))
    coeff_taylor_mem := fun x I => by
      rw [RingHom.comp_apply, coeff_map]
      exact apply_mem_map (E'.i : Z.E.Q →+* E'.Q) _ (Z.coeff_taylor_mem _ I)
    tay₀ := fun x x' hx => by
      have hy : (((subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N).symm x' : Z.N) : Z.E.Q) = Z.E.i (x : P) :=
        (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) (by rw [apply_subfieldEquivMap_symm, hx]; rfl)
      have hA : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
          Fin.elim0) :=
        hasSubst_of_constantCoeff_zero fun a => by
          cases a with
          | inl b => simp
          | inr b => exact b.elim0
      show (MvPowerSeries.map (E'.i : Z.E.Q →+* E'.Q))
        (Z.taylor ((subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N).symm x')) = _
      rw [Z.tay₀ x _ hy, map_subst hA]
      congr 1
      · funext a
        cases a with
        | inl b => simp
        | inr b => exact b.elim0 }

end
end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap

end ExtensionMap

end ExtensionMap

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap

theorem existsTaylorChartBaseChange_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsTaylorChartBaseChange k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y _ _ _ W Z E'
  exact ⟨mapExtension Z E', AlgEquiv.refl, fun x => rfl, fun x => rfl, fun g => rfl⟩

end Desingularization.LogResolution.ArtinSchreierFlows
