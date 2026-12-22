module

public import Desingularization.LogResolution.PolydiscSubstitutions.MapAlgHomSpan

@[expose] public section

section IsometricAlgEquivExtension

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K Q Q' : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] [NormedField Q'] [IsUltrametricDist Q'] [Algebra k Q']

abbrev extensionOfIsometricAlgEquiv (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (E : BigIsometricExtension k Q') : BigIsometricExtension k Q where
  Q := E.Q
  big := E.big
  i := E.i.comp e.toAlgHom
  iso x := by simp [E.iso, he]

lemma extensionOfIsometricAlgEquiv_embedding (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (E : BigIsometricExtension k Q') (x : Q) :
    (extensionOfIsometricAlgEquiv e he E).i x = E.i (e x) := rfl

lemma map_extensionOfIsometricAlgEquiv_embedding {σ : Type} (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (E : BigIsometricExtension k Q') (f : MvPowerSeries σ Q) :
    map ((extensionOfIsometricAlgEquiv e he E).i : Q →+* E.Q) f = map (E.i : Q' →+* E.Q) (map (e : Q →+* Q') f) := by
  ext I; simp [coeff_map, extensionOfIsometricAlgEquiv_embedding]

lemma map_mem_span_range_map {σ : Type} (e : Q ≃ₐ[k] Q') {ι : Type*} (g : ι → MvPowerSeries σ Q) {x : MvPowerSeries σ Q}
    (hx : x ∈ Submodule.span Q (Set.range g)) :
    map (e : Q →+* Q') x ∈ Submodule.span Q' (Set.range fun i => map (e : Q →+* Q') (g i)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have hsm : map (e : Q →+* Q') (c • a) = e c • map (e : Q →+* Q') a := by
      ext I; simp [coeff_map]
    rw [hsm]; exact Submodule.smul_mem _ _ ha

noncomputable def hullOfIsometricAlgEquiv {η : K →ₐ[k] Q} {η' : K →ₐ[k] Q'} {M B₀ B₀' : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull η M B₀ m) (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (hη : ∀ h, e (η h) = η' h)
    (hB : B₀' = B₀) : PolydiscHull η' M B₀' m where
  ex := (mapAlgHom e.toAlgHom).comp H.ex
  restr h := by
    intro ε hε
    simpa [coeff_map, he] using H.restr h ε hε
  const h := by
    simp [← hη, ← H.const h]
  cls h hh I hI := by
    simpa [coeff_map, he, ← hη] using H.cls h hh I hI
  base h hh := by
    rw [hB] at hh
    simp [H.base h hh, hη]
  coord l := by
    have := map_mem_span_range_map e H.ex (H.coord l)
    rw [map_X] at this
    exact this
  trans E z hz := by
    obtain ⟨g, hg, h1, h2⟩ := H.trans (extensionOfIsometricAlgEquiv e he E) z hz
    refine ⟨g, hg, fun h => ?_, fun r c h => ?_⟩
    · have := h1 h
      rw [extensionOfIsometricAlgEquiv_embedding, hη, map_extensionOfIsometricAlgEquiv_embedding] at this
      simpa using this
    · exact h2 r c h
  inv E g hg r c h := by
    have hg' : IsIsometryFixing (Set.range fun h : M => (extensionOfIsometricAlgEquiv e he E).i (η h)) g := by
      refine ⟨hg.1, ?_⟩
      rintro _ ⟨h, rfl⟩
      exact hg.2 _ ⟨h, by simp [hη]⟩
    exact H.inv (extensionOfIsometricAlgEquiv e he E) g hg' r c h

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end IsometricAlgEquivExtension

section PolydiscAutomorphism

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma constantCoeff_subst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, constantCoeff (c l) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (subst c f) = constantCoeff f := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h1 : subst c f = C (constantCoeff f) + subst c (f - C (constantCoeff f)) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C]; ring
  have h2 := constantCoeff_subst_eq_zero hs hc (f := f - C (constantCoeff f)) (by simp)
  rw [h1, map_add, h2]; simp

lemma subst_X (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : subst (fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) f = f := by
  rw [show (fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) = X from rfl, subst_self]; rfl

lemma subst_subst_of_subst_eq_X {c d : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, constantCoeff (c l) = 0)
    (hd : ∀ l, constantCoeff (d l) = 0) (h : ∀ l, subst d (c l) = X l) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst d (subst c f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc) (hasSubst_of_constantCoeff_zero hd),
    show (fun s => subst d (c s)) = fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) from funext h, subst_X]

lemma exists_subst_inverse_of_isPolydiscAutomorphism [CompleteSpace P] {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0) :
    ∃ d : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) ∧
      (∀ l, subst c (d l) = X l) ∧ ∀ l, subst d (c l) = X l := by
  obtain ⟨σ', hσ', h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hc
  have hd0 : ∀ l, constantCoeff (σ' l) = 0 := fun l => by
    have := congrArg constantCoeff (h1 l)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, constantCoeff_subst h0] at this
    simpa using this
  refine ⟨σ', fun l => ⟨(hσ'.1 l).1, hd0 l⟩, fun l => ?_, fun l => ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]; exact h1 l
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hd0]; exact h2 l

lemma hasBoundedCoeffs_aeval {y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (y l)) (G : MvPolynomial (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPowerSeries.algebraMap_apply] using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a
  | add p q hp hq => rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp ⟨1, hy l⟩

lemma norm_coeff_le_supNorm_aeval_subst {c d z : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) ∧ constantCoeff (c l) = 0)
    (hd : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) (hcd : ∀ l, subst c (d l) = X l)
    (hz : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖) :
    (∀ l, CoeffNormLeOne (subst d (z l))) ∧ ∀ (G : MvPolynomial (Fin m) P) I,
      ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => subst d (z l)) G) := by
  have hyI : ∀ l, CoeffNormLeOne (subst d (z l)) := fun l I => by
    obtain ⟨d', hd'⟩ := FiberSystem.exists_norm_coeff_subst_le (fun s => (hd s).2) (fun s => (hd s).1) (z l) I
    exact hd'.trans (hz l d')
  refine ⟨hyI, fun G I => ?_⟩
  obtain ⟨I', hI'⟩ := hind G I
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc l).2
  have hzc : z = fun l => subst c (subst d (z l)) := funext fun l =>
    (subst_subst_of_subst_eq_X (fun s => (hd s).2) (fun s => (hc s).2) hcd (z l)).symm
  have hag : MvPolynomial.aeval z G = subst c (MvPolynomial.aeval (fun l => subst d (z l)) G) := by
    conv_lhs => rw [hzc]
    rw [← coe_substAlgHom hsc]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval (R := P) (substAlgHom hsc)
      (f := fun l => subst d (z l))) G).symm
  rw [hag] at hI'
  obtain ⟨d', hd'⟩ := FiberSystem.exists_norm_coeff_subst_le (fun s => (hc s).2) (fun s => (hc s).1)
    (MvPolynomial.aeval (fun l => subst d (z l)) G) I'
  exact hI'.trans (hd'.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_aeval hyI _) d'))

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end PolydiscAutomorphism

section HullExpansion

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q]

@[simp] lemma topEquiv_apply (h : (⊤ : IntermediateField k K)) :
    IntermediateField.topEquiv h = (h : K) := rfl

@[simp] lemma topEquiv_symm_apply (h : K) :
    ((IntermediateField.topEquiv (F := k) (E := K)).symm h : K) = h := rfl

noncomputable def expansionOfHullTop {η : K →ₐ[k] Q} {B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η ⊤ B₀ m) :
    K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom

lemma expansionOfHullTop_apply {η : K →ₐ[k] Q} {B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η ⊤ B₀ m) (h : K) :
    expansionOfHullTop H h = H.ex ⟨h, trivial⟩ := rfl

lemma isContractingPolydisc_expansionOfHullTop {η : K →ₐ[k] Q} {B₀ B : IntermediateField k K} {m : ℕ} (H : PolydiscHull η ⊤ B₀ m)
    (hB : B = B₀) : IsContractingPolydisc B η (expansionOfHullTop H) where
  const h := by rw [expansionOfHullTop_apply, H.const]
  contr h I := by
    rw [expansionOfHullTop_apply]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero]; simp
    exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  cst b hb := by rw [expansionOfHullTop_apply, H.base ⟨b, trivial⟩ (hB ▸ hb)]

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end HullExpansion

section LiftToFiber

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

lemma subst_taylor_eq_of_isLiftToFiber (Z : FlowStartData W) (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)) (hT : Z.IsCompatibleSetting T) {m : ℕ}
    (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToFiber Ψ l) (h : K) :
    subst l (T.taylor ⟨(Z.E.i.comp η) h, T.L_le h⟩) = Ψ h := by
  have hx : ((Z.E.i.comp η) h) ∈ Z.N := hT.KK ▸ T.L_le h
  rw [hT.taylor_eq _ ⟨_, hx⟩ rfl]
  exact hl.2.1 h ⟨_, hx⟩ rfl

lemma subst_baseSeries_eq_zero_of_isLiftToFiber (Z : FlowStartData W) (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)) (hT : Z.IsCompatibleSetting T) {m : ℕ}
    (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToFiber Ψ l) (i : Fin (j + 1)) :
    subst l (T.st i) = (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) := by
  have hx : ((T.u i : T.K') : Z.E.Q) ∈ Z.N := hT.KK ▸ T.le₂ (T.u i).2
  have hs : HasSubst l := hasSubst_of_constantCoeff_zero fun a => (hl.1 a).2
  rw [T.st_eq, ← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, hT.taylor_eq _ ⟨_, hx⟩ rfl,
    hl.2.2.1 (Y.T.u i) ⟨_, hx⟩ (hT.u i), subst_C]
  simp

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

lemma subst_mem_span_range_subst (F : Subfield Q) {ι : Type*} (g : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) {d : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q}
    (hd : ∀ l, constantCoeff (d l) = 0) {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hx : x ∈ Submodule.span F (Set.range g)) :
    subst d x ∈ Submodule.span F (Set.range fun i => subst d (g i)) := by
  have hs : HasSubst d := hasSubst_of_constantCoeff_zero hd
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [← coe_substAlgHom hs, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [← coe_substAlgHom hs, map_add, coe_substAlgHom hs]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have key : subst d (c • a) = c • subst d a := by
      show subst d ((c : Q) • a) = (c : Q) • subst d a
      rw [← coe_substAlgHom hs, map_smul]
    rw [key]; exact Submodule.smul_mem _ _ ha

lemma exists_mem_span_range_norm_coeff_le_supNorm (F : Subfield Q) {ι : Type*} (g ex : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) {c d z : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q}
    (hc : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) ∧ constantCoeff (c l) = 0) (hd : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0)
    (hcd : ∀ l, subst c (d l) = X l) (hdex : ∀ i, subst d (g i) = ex i)
    (hz : ∀ l, z l ∈ Submodule.span F (Set.range g) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l))
    (hind : ∀ (G : MvPolynomial (Fin m) Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖) :
    ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q, (∀ l, y l ∈ Submodule.span F (Set.range ex) ∧ CoeffNormLeOne (y l)) ∧
      ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G) := by
  obtain ⟨h1, h2⟩ := norm_coeff_le_supNorm_aeval_subst hc hd hcd (fun l => (hz l).2) hind
  refine ⟨fun l => subst d (z l), fun l => ⟨?_, h1 l⟩, h2⟩
  have hsp := subst_mem_span_range_subst F g (fun s => (hd s).2) (hz l).1
  rwa [show (fun i => subst d (g i)) = ex from funext hdex] at hsp

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end LiftToFiber

section IsometryIntegralCoeffs

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ}

lemma norm_symm_apply_of_isometry {Q Q' : Type u} [NormedField Q] [NormedField Q'] [Algebra k Q] [Algebra k Q']
    (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (x : Q') : ‖e.symm x‖ = ‖x‖ := by
  have h := he (e.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

lemma hasIntegralCoeffs_map_and_constantCoeff_map {Q Q' : Type u} [NormedField Q] [NormedField Q'] {m : ℕ} (f : Q →+* Q')
    (hf : ∀ x, ‖f x‖ = ‖x‖) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ constantCoeff g = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map f g) ∧ constantCoeff (map f g) = 0 :=
  ⟨fun I => by rw [coeff_map, hf]; exact hg.1 I, by simp [hg.2]⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull

end IsometryIntegralCoeffs
