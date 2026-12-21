module

public import Desingularization.LogResolution.PolydiscSubstitutions.IterativeAt
public import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
public import Desingularization.CompleteValuedFields.BoundedCoeffs
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

section AmbientFlowHom

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma coe_mem_ambientField (hT : Z.IsCompatibleSetting T) (x : T.KK) : (x : Z.E.Q) ∈ Z.N := by rw [← hT.KK]; exact x.2

lemma taylor_eq_taylor_of_isCompatibleSetting (hT : Z.IsCompatibleSetting T) (x : T.KK) : T.taylor x = Z.taylor ⟨x, coe_mem_ambientField hT x⟩ := hT.taylor_eq x _ rfl

lemma coeff_taylor_mem_ambientField (hT : Z.IsCompatibleSetting T) (x : T.KK) (I : Fin n ⊕ Fin 1 →₀ ℕ) : coeff I (T.taylor x) ∈ T.KK := by
  rw [taylor_eq_taylor_of_isCompatibleSetting hT]; exact (SetLike.ext_iff.1 hT.KK _).2 (Z.coeff_taylor_mem _ I)

noncomputable def ambientFlowFun (hT : Z.IsCompatibleSetting T) (x : T.KK) : PowerSeries T.KK :=
  PowerSeries.mk fun m => ⟨coeff (Finsupp.single (Sum.inr 0) m) (T.taylor x), coeff_taylor_mem_ambientField hT x _⟩

lemma map_ambientFlowFun (hT : Z.IsCompatibleSetting T) (x : T.KK) : PowerSeries.map T.KK.subtype (ambientFlowFun hT x) = setInlZeroHom (T.taylor x) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_prj_eq_coeff_single_inr]
  simp [ambientFlowFun]

lemma map_subtype_injective {F : Type u} [Field F] (S : Subfield F) :
    Function.Injective (PowerSeries.map S.subtype) := by
  intro a b h
  ext m
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact this

noncomputable def ambientFlowHom (hT : Z.IsCompatibleSetting T) : T.KK →+* PowerSeries T.KK where
  toFun := ambientFlowFun hT
  map_one' := map_subtype_injective _ (by rw [map_ambientFlowFun, map_one, map_one, map_one])
  map_mul' x y := map_subtype_injective _ (by rw [map_ambientFlowFun, map_mul, map_mul, map_mul, map_ambientFlowFun, map_ambientFlowFun])
  map_zero' := map_subtype_injective _ (by rw [map_ambientFlowFun, map_zero, map_zero, map_zero])
  map_add' x y := map_subtype_injective _ (by rw [map_ambientFlowFun, map_add, map_add, map_add, map_ambientFlowFun, map_ambientFlowFun])

lemma map_ambientFlowHom (hT : Z.IsCompatibleSetting T) (x : T.KK) :
    PowerSeries.map T.KK.subtype (ambientFlowHom hT x) = setInlZeroHom (T.taylor x) := map_ambientFlowFun hT x

lemma coeff_ambientFlowHom (hT : Z.IsCompatibleSetting T) (x : T.KK) (m : ℕ) :
    ((PowerSeries.coeff m (ambientFlowHom hT x) : T.KK) : Z.E.Q) = coeff (Finsupp.single (Sum.inr 0) m) (T.taylor x) := by
  simp [ambientFlowHom, ambientFlowFun]

lemma norm_coeff_ambientFlowHom_le (hT : Z.IsCompatibleSetting T) (x : T.KK) (m : ℕ) : ‖PowerSeries.coeff m (ambientFlowHom hT x)‖ ≤ ‖x‖ := by
  show ‖((PowerSeries.coeff m (ambientFlowHom hT x) : T.KK) : Z.E.Q)‖ ≤ ‖(x : Z.E.Q)‖
  rw [coeff_ambientFlowHom]; exact T.norm_coeff_taylor_le x _

lemma coeff_zero_ambientFlowHom (hT : Z.IsCompatibleSetting T) (x : T.KK) : PowerSeries.coeff 0 (ambientFlowHom hT x) = x := by
  apply Subtype.ext
  rw [coeff_ambientFlowHom, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor]

lemma setInlZeroHom_taylor_embedding (hT : Z.IsCompatibleSetting T) (x : Y.T.KK) (hx : Z.E.i (x : P) ∈ T.KK) :
    setInlZeroHom (T.taylor ⟨_, hx⟩) = PowerSeries.C (Z.E.i (x : P)) := by
  rw [taylor_eq_taylor_of_isCompatibleSetting hT, Z.tay₀ x _ rfl]
  have hfun : (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0) =
      fun m => (X (Sum.inl ((Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) m)) :
        MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) := by
    funext m; rcases m with m | m
    · rfl
    · exact m.elim0
  have hinj : Function.Injective (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) := by
    intro a b h
    rcases a with a | a
    · rcases b with b | b
      · simpa using h
      · exact b.elim0
    · exact a.elim0
  rw [hfun, setInlZeroHom_subst_inl _ hinj, constantCoeff_map, Y.T.constantCoeff_taylor]
  rfl

lemma ambientFlowHom_embedding_eq_C (hT : Z.IsCompatibleSetting T) (x : Y.T.KK) (hx : Z.E.i (x : P) ∈ T.KK) :
    ambientFlowHom hT ⟨_, hx⟩ = PowerSeries.C ⟨_, hx⟩ := by
  apply map_subtype_injective
  rw [map_ambientFlowHom, setInlZeroHom_taylor_embedding hT x hx, PowerSeries.map_C]
  rfl

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma setInlZeroHom_C {R : Type u} [CommRing R] {α : Type} (c : R) :
    setInlZeroHom (C c : MvPowerSeries (α ⊕ Fin 1) R) = PowerSeries.C c := by
  classical
  ext m
  rw [coeff_prj_eq_coeff_single_inr, coeff_C, PowerSeries.coeff_C]
  simp [Finsupp.single_eq_zero]

lemma setInlZeroHom_X {R : Type u} [CommRing R] {α : Type} :
    setInlZeroHom (X (Sum.inr 0) : MvPowerSeries (α ⊕ Fin 1) R) = PowerSeries.X := by
  classical
  ext m
  rw [coeff_prj_eq_coeff_single_inr, coeff_X, PowerSeries.coeff_X]
  by_cases hm : m = 1
  · subst hm; simp
  · rw [if_neg hm, if_neg]
    intro h
    exact hm (Finsupp.single_injective (Sum.inr 0) h)

lemma embedding_mem_imageAmbientField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, x.2, rfl⟩

lemma coeffFieldEmbedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := embedding_mem_imageAmbientField (Z := Z) ⟨x, Y.T.le₂ x.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C ⟨_, hm⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rw [Z.κ_eq x f ?_, Z.Z.cst ⟨_, hm⟩ f rfl]
  intro m
  rw [hx]
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · simp [f]
  · simp [f, PowerSeries.coeff_C, hm'.ne']

lemma coeffFieldEmbedding_of_flowHom_eq_C_add_slope_mul_X (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x + PowerSeries.C W.lam * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (W.lam : P) * Z.b₀ := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := embedding_mem_imageAmbientField (Z := Z) ⟨x, Y.T.le₂ x.2⟩
  have hl : -Z.E.i (W.lam : P) ∈ Z.N₀ := neg_mem (embedding_mem_imageAmbientField (Z := Z) ⟨W.lam, Y.T.le₂ W.lam.2⟩)
  let a : Z.N₀ := ⟨_, hm⟩
  let l : Z.N₀ := ⟨_, hl⟩
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fl : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
  let fm : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C l * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fl.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a + PowerSeries.C l * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add fa.2 fm.2⟩
  have e1 : Z.Z.ζ f = Z.Z.ζ fa + Z.Z.ζ fm := Z.Z.add fa fm f rfl
  have e2 : Z.Z.ζ fm = Z.Z.ζ fl * Z.Z.ζ fX := Z.Z.mul fl fX fm rfl
  rw [Z.κ_eq x f ?_, e1, e2, Z.Z.cst a fa rfl, Z.Z.cst l fl rfl, Z.b₀_eq fX rfl]
  · simp only [a, l]; ring
  · intro m
    rw [hx]
    rcases Nat.lt_trichotomy m 1 with h | rfl | h
    · have : m = 0 := by omega
      subst this
      simp [f, a]
    · simp [f, l, PowerSeries.coeff_C]
    · have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      simp [f, PowerSeries.coeff_C, PowerSeries.coeff_X, h0, h1]

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma mem_ambientField_of_mem_imageAmbientField (c : Z.E.Q) (hc : c ∈ Z.N₀) : c ∈ Z.N := by
  have h := Z.Z.mem ⟨PowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rwa [Z.Z.cst ⟨c, hc⟩ _ rfl] at h

lemma embedding_mem_ambientField (hT : Z.IsCompatibleSetting T) (x : Y.T.KK) : Z.E.i (x : P) ∈ T.KK :=
  (SetLike.ext_iff.1 hT.KK _).2 (mem_ambientField_of_mem_imageAmbientField _ (embedding_mem_imageAmbientField x))

lemma variableImage_mem_ambientField (hT : Z.IsCompatibleSetting T) : (Z.b₀ : Z.E.Q) ∈ T.KK := (SetLike.ext_iff.1 hT.KK _).2 Z.b₀.2

lemma taylor_variableImage (hT : Z.IsCompatibleSetting T) (hb : (Z.b₀ : Z.E.Q) ∈ T.KK) :
    T.taylor ⟨_, hb⟩ = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
  rw [taylor_eq_taylor_of_isCompatibleSetting hT]
  have : (⟨((⟨_, hb⟩ : T.KK) : Z.E.Q), coe_mem_ambientField hT _⟩ : Z.N) = Z.ε (Sum.inr 0) := by
    rw [Z.ε_eq.2 0]
  rw [this, Z.taylor_ambientCoords, Z.ε_eq.2 0]

lemma setInlZeroHom_taylor_variableImage (hT : Z.IsCompatibleSetting T) (hb : (Z.b₀ : Z.E.Q) ∈ T.KK) :
    setInlZeroHom (T.taylor ⟨_, hb⟩) = PowerSeries.C (Z.b₀ : Z.E.Q) + PowerSeries.X := by
  rw [taylor_variableImage hT hb, map_add, setInlZeroHom_C, setInlZeroHom_X]

lemma coeffFieldEmbedding_mem_coeffField (hT : Z.IsCompatibleSetting T) (x : Y.T.K') : Z.κ x ∈ T.K' :=
  (SetLike.ext_iff.1 hT.K' _).2 ⟨x, rfl⟩

noncomputable def coeffFieldToAmbientFieldHom (hT : Z.IsCompatibleSetting T) : Y.T.K' →+* T.KK where
  toFun x := ⟨Z.κ x, T.le₂ (coeffFieldEmbedding_mem_coeffField hT x)⟩
  map_one' := Subtype.ext (map_one Z.κ)
  map_mul' x y := Subtype.ext (map_mul Z.κ x y)
  map_zero' := Subtype.ext (map_zero Z.κ)
  map_add' x y := Subtype.ext (map_add Z.κ x y)

lemma coe_coeffFieldToAmbientFieldHom (hT : Z.IsCompatibleSetting T) (x : Y.T.K') : ((coeffFieldToAmbientFieldHom hT x : T.KK) : Z.E.Q) = Z.κ x := rfl

lemma coeffFieldEmbedding_slope : Z.κ W.lam = Z.E.i (W.lam : P) := coeffFieldEmbedding_of_flowHom_eq_C W.lam (W.apply_eq_C_of_mem_perfectSubfield W.lam W.lam_mem.1)

theorem ambientFlowHom_comp_eq_rescale_flowHom [hp : Fact p.Prime] [CharP Z.E.Q p] (hT : Z.IsCompatibleSetting T)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p) :
    (PowerSeries.map T.KK.subtype).comp ((ambientFlowHom hT).comp (coeffFieldToAmbientFieldHom hT)) =
      (PowerSeries.map Z.κ).comp ((PowerSeries.rescale (-1 : Y.T.K')).comp W.ψ) := by
  refine ringHom_eq_of_constantCoeff_eq_of_pBasis (p := p) tt (fun x => hdec x) _ _ ?_ ?_
  · intro x
    simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_rescale, coeff_zero_ambientFlowHom, pow_zero, one_mul, W.const]
    rfl
  intro m
  simp only [RingHom.comp_apply]
  rw [map_ambientFlowHom]
  by_cases hm : m = Fin.last j
  · have hs : (tt m : P) = η (lastCoord t hj) := by rw [htt, hm]; rfl
    have hψ := W.mv (tt m) hs
    have hκ := coeffFieldEmbedding_of_flowHom_eq_C_add_slope_mul_X (Z := Z) (tt m) hψ
    have ha := embedding_mem_ambientField hT ⟨tt m, Y.T.le₂ (tt m).2⟩
    have hl := embedding_mem_ambientField hT ⟨W.lam, Y.T.le₂ W.lam.2⟩
    have hb := variableImage_mem_ambientField hT
    have e : coeffFieldToAmbientFieldHom hT (tt m) = ⟨_, ha⟩ - ⟨_, hl⟩ * ⟨_, hb⟩ := Subtype.ext (by
      rw [coe_coeffFieldToAmbientFieldHom, hκ]; rfl)
    rw [e, map_sub, map_mul, map_sub, map_mul, setInlZeroHom_taylor_embedding hT _ ha, setInlZeroHom_taylor_embedding hT _ hl, setInlZeroHom_taylor_variableImage hT hb, hψ]
    ext i
    simp only [map_add, map_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases Nat.lt_trichotomy i 1 with h | rfl | h
    · obtain rfl : i = 0 := by omega
      simp [hκ]
    · simp [coeffFieldEmbedding_slope]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [h0, h1]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [PowerSeries.coeff_succ_mul_X]
      simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_C,
        show i' ≠ 0 by omega]
  · have hlt : (m : ℕ) < j := by
      have h1 := m.isLt
      have h2 : (m : ℕ) ≠ j := fun h => hm (Fin.ext (by simp [h]))
      omega
    have hmem : t (Fin.castLE hj m) ∈ baseSubfield k t j :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, by simpa using hlt, rfl⟩
    have hψ := W.apply_eq_C_of_base (tt m) _ hmem (htt m)
    have hκ := coeffFieldEmbedding_of_flowHom_eq_C (Z := Z) (tt m) hψ
    have ha := embedding_mem_ambientField hT ⟨tt m, Y.T.le₂ (tt m).2⟩
    have e : coeffFieldToAmbientFieldHom hT (tt m) = ⟨_, ha⟩ := Subtype.ext (by rw [coe_coeffFieldToAmbientFieldHom, hκ])
    rw [e, setInlZeroHom_taylor_embedding hT _ ha, hψ]
    ext i
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [hκ]
    · simp [h.ne']

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

end AmbientFlowHom

section FlowCoeffFieldFormula

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

def FlowCoeffFieldFormula (hT : Z.IsCompatibleSetting T) : Prop :=
  (PowerSeries.map T.KK.subtype).comp ((ambientFlowHom hT).comp (coeffFieldToAmbientFieldHom hT)) =
      (PowerSeries.map Z.κ).comp ((PowerSeries.rescale (-1 : Y.T.K')).comp W.ψ)

lemma coe_coeff_ambientFlowHom_of_flowCoeffFieldFormula {hT : Z.IsCompatibleSetting T} (hf : FlowCoeffFieldFormula hT) (x : Y.T.K') (m : ℕ) :
    ((PowerSeries.coeff m (ambientFlowHom hT (coeffFieldToAmbientFieldHom hT x)) : T.KK) : Z.E.Q) =
      Z.κ ((-1) ^ m * PowerSeries.coeff m (W.ψ x)) := by
  have := congrArg (fun φ => PowerSeries.coeff m (φ x)) hf
  simpa [PowerSeries.coeff_map, PowerSeries.coeff_rescale] using this

lemma coeff_ambientFlowHom_of_flowCoeffFieldFormula {hT : Z.IsCompatibleSetting T} (hf : FlowCoeffFieldFormula hT) (x : Y.T.K') (m : ℕ) :
    PowerSeries.coeff m (ambientFlowHom hT (coeffFieldToAmbientFieldHom hT x)) = coeffFieldToAmbientFieldHom hT ((-1) ^ m * PowerSeries.coeff m (W.ψ x)) :=
  Subtype.ext (by rw [coe_coeff_ambientFlowHom_of_flowCoeffFieldFormula hf, coe_coeffFieldToAmbientFieldHom])

lemma isIterativeAt_coeffFieldToAmbientFieldHom {hT : Z.IsCompatibleSetting T} (hf : FlowCoeffFieldFormula hT) (x : Y.T.K') : IsIterativeAt (ambientFlowHom hT) (coeffFieldToAmbientFieldHom hT x) := by
  intro l m
  apply Subtype.ext
  rw [coeff_ambientFlowHom_of_flowCoeffFieldFormula hf, coe_coeff_ambientFlowHom_of_flowCoeffFieldFormula hf]
  have e1 : PowerSeries.coeff l (W.ψ ((-1) ^ m * PowerSeries.coeff m (W.ψ x))) =
      (-1) ^ m * (((l + m).choose l : Y.T.K') * PowerSeries.coeff (l + m) (W.ψ x)) := by
    rw [← W.iter x l m]
    rcases neg_one_pow_eq_or Y.T.K' m with h | h <;> simp [h]
  rw [e1]
  push_cast
  rw [coe_coeff_ambientFlowHom_of_flowCoeffFieldFormula hf]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

lemma ambientFlowHom_map_eq_C (hT : Z.IsCompatibleSetting T) (g : K) :
    ambientFlowHom hT ⟨_, T.L_le g⟩ = PowerSeries.C ⟨_, T.L_le g⟩ :=
  ambientFlowHom_embedding_eq_C hT ⟨η g, Y.T.L_le g⟩ (T.L_le g)

def coeffFieldAdjoinClosure (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)) : Subring Z.E.Q :=
  (Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η))).topologicalClosure

lemma mem_coeffFieldAdjoinClosure_of_mem_coeffField (y : Z.E.Q) (hy : y ∈ T.K') : y ∈ coeffFieldAdjoinClosure T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hy))

lemma map_mem_coeffFieldAdjoinClosure (g : K) : (Z.E.i.comp η) g ∈ coeffFieldAdjoinClosure T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨g, rfl⟩))

lemma eq_coeffFieldEmbedding_or_eq_map_of_mem (hT : Z.IsCompatibleSetting T) {y : Z.E.Q} (hy : y ∈ (T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) :
    (∃ x : Y.T.K', y = Z.κ x) ∨ ∃ g, y = (Z.E.i.comp η) g := by
  rcases hy with hy | ⟨g, rfl⟩
  · left
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.1 hT.K' _).1 hy
    exact ⟨x, hx.symm⟩
  · exact Or.inr ⟨g, rfl⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma norm_coeff_ambientFlowHom_sub_le (hT : Z.IsCompatibleSetting T) (a b : T.KK) (m : ℕ) :
    ‖((PowerSeries.coeff m (ambientFlowHom hT a) : T.KK) : Z.E.Q) - (PowerSeries.coeff m (ambientFlowHom hT b) : T.KK)‖ ≤
      ‖(a : Z.E.Q) - b‖ := by
  have h := norm_coeff_ambientFlowHom_le hT (a - b) m
  rw [map_sub, map_sub] at h
  exact h

def iterativeSet (hT : Z.IsCompatibleSetting T) : Set Z.E.Q := {y | ∃ h : y ∈ T.KK, IsIterativeAt (ambientFlowHom hT) ⟨y, h⟩}

lemma isClosed_iterativeSet (hT : Z.IsCompatibleSetting T) : IsClosed (iterativeSet hT) := by
  let f : ℕ × ℕ → T.KK → Z.E.Q := fun i a =>
    ((PowerSeries.coeff i.1 (ambientFlowHom hT (PowerSeries.coeff i.2 (ambientFlowHom hT a))) : T.KK) : Z.E.Q)
  let g : ℕ × ℕ → T.KK → Z.E.Q := fun i a =>
    ((((i.1 + i.2).choose i.1 : T.KK) * PowerSeries.coeff (i.1 + i.2) (ambientFlowHom hT a) : T.KK) : Z.E.Q)
  have hf : ∀ i a b, ‖f i a - f i b‖ ≤ ‖(a : Z.E.Q) - b‖ := by
    intro i a b
    refine (norm_coeff_ambientFlowHom_sub_le hT _ _ i.1).trans ?_
    have := norm_coeff_ambientFlowHom_sub_le hT a b i.2
    simpa using this
  have hg : ∀ i a b, ‖g i a - g i b‖ ≤ ‖(a : Z.E.Q) - b‖ := by
    intro i a b
    simp only [g]
    push_cast
    rw [← mul_sub, norm_mul]
    calc ‖((i.1 + i.2).choose i.1 : Z.E.Q)‖ * ‖((PowerSeries.coeff (i.1 + i.2) (ambientFlowHom hT a) : T.KK) : Z.E.Q) -
          (PowerSeries.coeff (i.1 + i.2) (ambientFlowHom hT b) : T.KK)‖
        ≤ 1 * ‖(a : Z.E.Q) - b‖ := mul_le_mul (IsUltrametricDist.norm_natCast_le_one Z.E.Q _)
          (norm_coeff_ambientFlowHom_sub_le hT a b _) (norm_nonneg _) zero_le_one
      _ = ‖(a : Z.E.Q) - b‖ := one_mul _
  have e : iterativeSet hT = {y | ∃ h : y ∈ T.KK, ∀ i, f i ⟨y, h⟩ = g i ⟨y, h⟩} := by
    ext y
    constructor
    · rintro ⟨h, hI⟩
      exact ⟨h, fun i => congrArg Subtype.val (hI i.1 i.2)⟩
    · rintro ⟨h, hI⟩
      exact ⟨h, fun l m => Subtype.ext (hI (l, m))⟩
  rw [e]
  exact isClosed_setOf_forall_eq_of_lipschitz T.KK T.closed f g hf hg

def flowCoeffMemSubring (hT : Z.IsCompatibleSetting T) : Subring Z.E.Q where
  carrier := {y | ∃ h : y ∈ T.KK, ∀ m, ((PowerSeries.coeff m (ambientFlowHom hT ⟨y, h⟩) : T.KK) : Z.E.Q) ∈ coeffFieldAdjoinClosure T}
  mul_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    refine ⟨mul_mem ha hb, fun m => ?_⟩
    have : (⟨a * b, mul_mem ha hb⟩ : T.KK) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul, PowerSeries.coeff_mul]
    push_cast
    exact Subring.sum_mem _ fun x _ => mul_mem (hA _) (hB _)
  one_mem' := by
    refine ⟨one_mem _, fun m => ?_⟩
    have : (⟨1, one_mem _⟩ : T.KK) = 1 := rfl
    rw [this, map_one, PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    refine ⟨add_mem ha hb, fun m => ?_⟩
    have : (⟨a + b, add_mem ha hb⟩ : T.KK) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, map_add, Subfield.coe_add]
    exact add_mem (hA _) (hB _)
  zero_mem' := by
    refine ⟨zero_mem _, fun m => ?_⟩
    have : (⟨0, zero_mem _⟩ : T.KK) = 0 := rfl
    rw [this, map_zero, map_zero]
    exact zero_mem _
  neg_mem' := by
    rintro a ⟨ha, hA⟩
    refine ⟨neg_mem ha, fun m => ?_⟩
    have : (⟨-a, neg_mem ha⟩ : T.KK) = -⟨a, ha⟩ := rfl
    rw [this, map_neg, map_neg, Subfield.coe_neg]
    exact neg_mem (hA _)

lemma isClosed_flowCoeffMemSubring (hT : Z.IsCompatibleSetting T) : IsClosed (flowCoeffMemSubring hT : Set Z.E.Q) :=
  isClosed_setOf_forall_mem_of_lipschitz T.KK T.closed (coeffFieldAdjoinClosure T : Set Z.E.Q) isClosed_closure
    (fun m a => ((PowerSeries.coeff m (ambientFlowHom hT a) : T.KK) : Z.E.Q))
    (fun m a b => norm_coeff_ambientFlowHom_sub_le hT a b m)

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

theorem isIterativeAt_and_coeff_mem_of_mem_adjoinRangeClosure (hT : Z.IsCompatibleSetting T) (hf : FlowCoeffFieldFormula hT) (y : Z.E.Q) (hy : y ∈ T.adjoinRangeClosure) :
    ∃ h : y ∈ T.KK, IsIterativeAt (ambientFlowHom hT) ⟨y, h⟩ ∧
      ∀ m, ((PowerSeries.coeff m (ambientFlowHom hT ⟨y, h⟩) : T.KK) : Z.E.Q) ∈ T.adjoinRangeClosure := by
  have h1 : Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) ≤ flowCoeffMemSubring hT := by
    rw [Subring.closure_le]
    intro y hy
    rcases eq_coeffFieldEmbedding_or_eq_map_of_mem hT hy with ⟨x, rfl⟩ | ⟨g, rfl⟩
    · refine ⟨T.le₂ (coeffFieldEmbedding_mem_coeffField hT x), fun m => ?_⟩
      show ((PowerSeries.coeff m (ambientFlowHom hT (coeffFieldToAmbientFieldHom hT x)) : T.KK) : Z.E.Q) ∈ coeffFieldAdjoinClosure T
      rw [coe_coeff_ambientFlowHom_of_flowCoeffFieldFormula hf]
      exact mem_coeffFieldAdjoinClosure_of_mem_coeffField _ (coeffFieldEmbedding_mem_coeffField hT _)
    · refine ⟨T.L_le g, fun m => ?_⟩
      rw [ambientFlowHom_map_eq_C, PowerSeries.coeff_C]
      split_ifs
      · exact map_mem_coeffFieldAdjoinClosure g
      · exact zero_mem _
  have h1' : T.adjoinRangeClosure ⊆ flowCoeffMemSubring hT := closure_minimal h1 (isClosed_flowCoeffMemSubring hT)
  have h2 : Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) ≤
      (iterativeSubring (ambientFlowHom hT)).map T.KK.subtype := by
    rw [Subring.closure_le]
    intro y hy
    rcases eq_coeffFieldEmbedding_or_eq_map_of_mem hT hy with ⟨x, rfl⟩ | ⟨g, rfl⟩
    · exact Subring.mem_map.2 ⟨coeffFieldToAmbientFieldHom hT x, isIterativeAt_coeffFieldToAmbientFieldHom hf x, rfl⟩
    · refine Subring.mem_map.2 ⟨⟨_, T.L_le g⟩, ?_, rfl⟩
      exact isIterativeAt_of_eq_C (ambientFlowHom_map_eq_C hT g)
  have h3 : (((iterativeSubring (ambientFlowHom hT)).map T.KK.subtype : Subring Z.E.Q) : Set Z.E.Q) ⊆ iterativeSet hT := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  have h2' : T.adjoinRangeClosure ⊆ iterativeSet hT := closure_minimal (fun z hz => h3 (h2 hz)) (isClosed_iterativeSet hT)
  obtain ⟨h, hm⟩ := h1' hy
  obtain ⟨h', hi⟩ := h2' hy
  exact ⟨h, hi, hm⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

end FlowCoeffFieldFormula

section FormalFlowOfNotVisible

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} [hp : Fact p.Prime] [CharP k p] {η : K →ₐ[k] P} {t : Fin n → K}
  {hj : j + 1 ≤ n} {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W} [CharP Z.E.Q p]
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma toSeries_injective {F : OrthonormalFlagFrame T} {U : AnalyticFrames.FramedSeriesSetting k p (Z.E.i.comp η) (j + 1)} (hU : U.BuiltFrom T F) (a b : U.OO)
    (h : hU.e a = hU.e b) : a = b := by
  have h1 := (hU.e_iso (a - b)).2
  rw [map_sub, h, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)

theorem nonempty_formalFlowData_of_not_isVisible (hV : ¬ W.IsVisible) (hT : Z.IsCompatibleSetting T) {F : OrthonormalFlagFrame T}
    {U : AnalyticFrames.FramedSeriesSetting k p (Z.E.i.comp η) (j + 1)} (hU : U.BuiltFrom T F)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
    (hact : ∀ g : Z.E.Q ≃ₐ[k] Z.E.Q, IsIsometryFixing (Set.range fun h => Z.E.i (η h)) g →
      ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) (σ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q),
        (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
        (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ h, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor ⟨_, T.L_le h⟩)) = T.taylor ⟨_, T.L_le h⟩) ∧
        (∀ i, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.st i)) = subst T.st (σ i)) ∧
        ∀ (x : T.KK) (c : Y.T.K'), (c : _) = η (lastCoord t hj) → (x : Z.E.Q) = Z.κ c →
          subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor x)) - C (g x) = T.taylor x - C (x : Z.E.Q))
    (hnn : ∀ (N : ℕ) (CC : Subring Z.E.Q), (CC : Set Z.E.Q) ⊆ T.adjoinRangeClosure →
      (∀ g, Z.E.i (η g) ∈ CC) → (∀ y ∈ T.adjoinRangeClosure, y ^ p ^ N ∈ CC) →
      AnalyticFrames.HasConstantResidueOnNullArcs (Z.E.i.comp η) {z | ∃ c ∈ T.K', z = c ^ p ^ N} CC) :
    Nonempty (AnalyticFrames.FormalFlowData U) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have hf : FlowCoeffFieldFormula hT := ambientFlowHom_comp_eq_rescale_flowHom hT tt htt hdec
  have hAA : ∀ y : U.AA, (y : Z.E.Q) ∈ T.adjoinRangeClosure := fun y => by rw [← hU.AA]; exact y.2
  have hfac := fun y : U.AA => isIterativeAt_and_coeff_mem_of_mem_adjoinRangeClosure hT hf y (hAA y)
  let incl : U.AA →+* T.KK :=
    { toFun := fun y => ⟨y, (hfac y).1⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let ψ : U.AA →+* PowerSeries Z.E.Q := (PowerSeries.map T.KK.subtype).comp ((ambientFlowHom hT).comp incl)
  have hcoeff : ∀ y m, PowerSeries.coeff m (ψ y) =
      ((PowerSeries.coeff m (ambientFlowHom hT (incl y)) : T.KK) : Z.E.Q) := fun y m => by
    simp [ψ, PowerSeries.coeff_map]
  have hmem : ∀ y n, PowerSeries.coeff n (ψ y) ∈ U.AA ∧ ‖PowerSeries.coeff n (ψ y)‖ ≤ ‖(y : Z.E.Q)‖ :=
    fun y n => ⟨by rw [hcoeff, ← SetLike.mem_coe, hU.AA]; exact (hfac y).2.2 n,
      by rw [hcoeff]; exact norm_coeff_ambientFlowHom_le hT (incl y) n⟩
  have hu1 : ∀ i, ‖Y.T.u i‖ ≤ 1 := fun i => (Y.T.opb.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 i
  have hinv : ∀ i m, 0 < m → ‖PowerSeries.coeff m (W.ψ (Y.T.u i))‖ < 1 := fun i m hm =>
    lt_of_le_of_ne ((W.le _ m).trans (hu1 i)) (fun h => hV ⟨i, m, hm, h⟩)
  have hlast : (tt (Fin.last j) : P) = η (lastCoord t hj) := by rw [htt]; rfl
  have hκs := coeffFieldEmbedding_of_flowHom_eq_C_add_slope_mul_X (Z := Z) (tt (Fin.last j)) (W.mv _ hlast)
  have hlam0 : Z.E.i (W.lam : P) ≠ 0 := by
    intro h
    apply W.lam_mem.2
    apply Subtype.ext
    have := Z.E.iso (W.lam : P)
    rw [h, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  have hb0 : (Z.b₀ : Z.E.Q) = Z.κ (W.lam⁻¹) * ((Z.E.i.comp η) (lastCoord t hj) - Z.κ (tt (Fin.last j))) := by
    rw [map_inv₀, coeffFieldEmbedding_slope, hκs, AlgHom.comp_apply, ← hlast]
    field_simp
    ring
  have hbAA : (Z.b₀ : Z.E.Q) ∈ coeffFieldAdjoinClosure T := by
    rw [hb0]
    exact mul_mem (mem_coeffFieldAdjoinClosure_of_mem_coeffField _ (coeffFieldEmbedding_mem_coeffField hT _))
      (sub_mem (map_mem_coeffFieldAdjoinClosure _) (mem_coeffFieldAdjoinClosure_of_mem_coeffField _ (coeffFieldEmbedding_mem_coeffField hT _)))
  have hbU : (Z.b₀ : Z.E.Q) ∈ U.AA := by rw [← SetLike.mem_coe, hU.AA]; exact hbAA
  have hCoeffMemField : ∀ x : Y.T.K', Z.κ x ∈ U.K' := fun x => (SetLike.ext_iff.1 hU.K' _).2 (coeffFieldEmbedding_mem_coeffField hT x)
  let β : Fin (j + 1) → U.K' := fun i => ⟨Z.κ (tt i), hCoeffMemField _⟩
  refine ⟨⟨ψ, hmem, ?_, ?_, ?_, ?_, β, Fin.last j, ?_, ?_, lastCoord t hj, Z.E.i (W.lam : P), ?_,
    ⟨Z.b₀, hbU⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y
    rw [hcoeff, coeff_zero_ambientFlowHom]
    rfl
  · intro y l m
    rw [hcoeff ⟨_, (hmem y m).1⟩ l, hcoeff y (l + m)]
    have := congrArg Subtype.val ((hfac y).2.1 l m)
    push_cast at this
    convert this using 4
    apply Subtype.ext
    show PowerSeries.coeff m (ψ y) = _
    rw [hcoeff]
    rfl
    rfl
  · intro g
    show PowerSeries.map T.KK.subtype (ambientFlowHom hT ⟨_, T.L_le g⟩) = _
    rw [ambientFlowHom_map_eq_C, PowerSeries.map_C]
    rfl
  · intro y hy n hn
    have hy' : (y : Z.E.Q) ∈ T.K' := (SetLike.ext_iff.1 hU.K' _).1 hy
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.1 hT.K' _).1 hy'
    have e : incl y = coeffFieldToAmbientFieldHom hT x := Subtype.ext hx.symm
    rw [hcoeff, e, coe_coeff_ambientFlowHom_of_flowCoeffFieldFormula hf]
    refine ⟨hCoeffMemField _, fun hy0 => ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (Subtype.ext (by rw [← hx, map_zero]; rfl))
    rw [Z.κ_iso, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hx, Z.κ_iso]
    exact norm_coeff_lt_of_norm_coeff_basis_lt_one Y.T.u Y.T.opb W.ψ W.const W.le hinv n hn x hx0
  · intro y
    have hy' : (y : Z.E.Q) ∈ T.K' := (SetLike.ext_iff.1 hU.K' _).1 y.2
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.1 hT.K' _).1 hy'
    obtain ⟨c, hc⟩ := hdec x
    refine ⟨fun I => ⟨Z.κ (c I), hCoeffMemField _⟩, ?_⟩
    apply Subtype.ext
    rw [← hx, hc]
    simp [evalMonomial, β, map_sum, map_prod, map_mul, map_pow]
  · intro i hi
    have hlt : (i : ℕ) < j := by
      have h1 := i.isLt
      have h2 : (i : ℕ) ≠ j := fun h => hi (Fin.ext (by simp [h]))
      omega
    have hmemB : t (Fin.castLE hj i) ∈ baseSubfield k t j :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj i, by simpa using hlt, rfl⟩
    have hψ := W.apply_eq_C_of_base (tt i) _ hmemB (htt i)
    show Z.κ (tt i) ∈ (Z.E.i.comp η).fieldRange
    rw [coeffFieldEmbedding_of_flowHom_eq_C (tt i) hψ, htt i]
    exact ⟨t (Fin.castLE hj i), rfl⟩
  · refine ⟨(SetLike.ext_iff.1 hU.P₀ _).2 ((SetLike.ext_iff.1 hT.P₀ _).2
      (Subfield.mem_map.2 ⟨_, W.lam_mem.1, rfl⟩)), hlam0⟩
  · show Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) = (Z.E.i.comp η) (lastCoord t hj) - Z.κ (tt (Fin.last j))
    rw [hκs, AlgHom.comp_apply, ← hlast]
    ring
  · let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
    show ‖(Z.b₀ : Z.E.Q)‖ ≤ 1
    rw [← Z.b₀_eq fX rfl, Z.Z.iso]
    exact le_of_eq (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X ())
  · show PowerSeries.map T.KK.subtype (ambientFlowHom hT ⟨_, (hfac ⟨_, hbU⟩).1⟩) = _
    rw [map_ambientFlowHom, setInlZeroHom_taylor_variableImage hT]
  · intro h hh
    obtain ⟨τ, σ, hτ, hdet, hσ, hσ0, hL, hst, hs⟩ := hact h hh
    obtain ⟨H, hH, he⟩ := hU.act h τ σ hh hτ hdet hσ hσ0 hL hst
    refine ⟨H, σ, hH, ?_⟩
    apply toSeries_injective hU
    have hβK : ((β (Fin.last j) : U.K') : Z.E.Q) ∈ T.KK := T.le₂ (coeffFieldEmbedding_mem_coeffField hT _)
    have hc0 : hU.e (U.jO (U.taylor (β (Fin.last j)) - algebraMap Z.E.Q U.O (β (Fin.last j)))) =
        T.taylor ⟨_, hβK⟩ - C ((β (Fin.last j) : U.K') : Z.E.Q) := by
      rw [map_sub, map_sub, ← U.compat, hU.e_A _ hβK, hU.e_O]
      congr 1
      simp only [Subalgebra.coe_algebraMap]
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, subst_C]
    rw [he, hc0]
    have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun m => (hτ m).2
    rw [map_sub, map_C, ← coe_substAlgHom hτs, map_sub, coe_substAlgHom, subst_C]
    exact hs _ (tt (Fin.last j)) hlast rfl
  · intro N CC hCC hL hpow
    have h1 : (CC : Set Z.E.Q) ⊆ T.adjoinRangeClosure := fun z hz => by rw [← hU.AA]; exact hCC hz
    have h2 : ∀ y ∈ T.adjoinRangeClosure, y ^ p ^ N ∈ CC := fun y hy =>
      hpow ⟨y, by rw [← SetLike.mem_coe, hU.AA]; exact hy⟩
    have := hnn N CC h1 hL h2
    rw [hU.K']
    exact this

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

end FormalFlowOfNotVisible

section NormalFormSeriesOfNotVisible

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

theorem existsNormalFormSeriesOfNotVisible_of_arcCriterion {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ExistsActionFixingTaylorBase k p) (hN : ArcCriterion k p) (hP : ExistsNormalFormPBasis k p) : ExistsNormalFormSeriesOfNotVisible k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W hV Z _ T hT F U hU
  obtain ⟨tt, htt, -, hdec⟩ := hP K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1
  obtain ⟨hU⟩ := hU
  exact IterativeFlow.nonempty_formalFlowData_of_not_isVisible hV hT hU tt htt hdec
    (fun g hg => hA K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z T hT g hg)
    (fun N CC h1 h2 h3 => hN K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z T hT N CC h1 h2 h3)

end Desingularization.LogResolution.ArtinSchreierFlows

end NormalFormSeriesOfNotVisible
