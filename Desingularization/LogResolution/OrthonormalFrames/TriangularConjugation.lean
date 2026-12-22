module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.LogResolution.OrthonormalFrames.GluePoint

@[expose] public section

section BaseSubstitution

section FiberSupNorm

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {σ : Type} [LinearOrder σ] [Fintype σ]

theorem exists_lt_norm_evalTsum_of_lt_supNorm (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) {c : ℝ}
    (hc : c < Desingularization.NonarchimedeanAnalysis.supNorm F) : ∃ b : σ → Q, (∀ m, ‖b m‖ < 1) ∧ c < ‖Desingularization.NonarchimedeanAnalysis.evalTsum b F‖ := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  set e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (Fintype.card σ) Q := fun I => coeff (Finsupp.equivMapDomain e I) F
  have hcoeff : ∀ I, coeff I F' = coeff (Finsupp.equivMapDomain e I) F := fun I => rfl
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm F' = Desingularization.NonarchimedeanAnalysis.supNorm F := by
    unfold Desingularization.NonarchimedeanAnalysis.supNorm
    simp only [hcoeff]
    exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun K => ‖coeff K F‖)
  have hF' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F' := by
    obtain ⟨C, hC⟩ := hF
    exact ⟨C, fun I => by rw [hcoeff]; exact hC _⟩
  obtain ⟨a, ha, hlt⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hQ hF' (by rwa [hsup])
  refine ⟨fun m => a (e.symm m), fun m => ha _, ?_⟩
  have heval : Desingularization.NonarchimedeanAnalysis.evalTsum a F' = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a (e.symm m)) F := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Finsupp.domCongr e).toEquiv.tsum_eq]
    congr 1; funext I
    rw [hcoeff]
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Finsupp.domCongr_apply]
    congr 1
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_equivMapDomain, Equiv.symm_apply_apply]
  rwa [← heval]

theorem supNorm_le_of_forall_exists_norm_evalTsum_le (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {F1 F2 : MvPowerSeries σ Q} (h1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F1) (h2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F2)
    (h : ∀ b : σ → Q, (∀ m, ‖b m‖ < 1) →
      ∃ b' : σ → Q, (∀ m, ‖b' m‖ < 1) ∧ ‖Desingularization.NonarchimedeanAnalysis.evalTsum b F1‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum b' F2‖) :
    Desingularization.NonarchimedeanAnalysis.supNorm F1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm F2 := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb, hgt⟩ := exists_lt_norm_evalTsum_of_lt_supNorm hQ h1 hlt
  obtain ⟨b', hb', hle⟩ := h b hb
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb' m).le) F2 h2
  linarith

end

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n j : ℕ}

lemma hasBoundedCoeffs_subst_map {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ (map (g : Q →+* Q) f)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, Desingularization.FiniteGeneration.SubstitutionOrder.norm_coeff_subst_le τ (fun m => (hτ.1 m).1) hτ0 (fun I => by
    rw [coeff_map]; exact (hg (coeff I f)).trans_le (hC I))⟩

lemma hasBoundedCoeffs_map_of_isIsometric (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {σ : Type} {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : Q →+* Q) f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map]; exact (hg (coeff I f)).trans_le (hC I)⟩

variable [CompleteSpace Q]

theorem evalTsum_sum_smul_fiberAt_subst_map (hj : j ≤ n) {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m))
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {r : ℕ} (F F' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s))
    (hFF : ∀ s, F' s = subst τ (map (g : Q →+* Q) (F s))) (c : Fin r → Q) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (hb : ∀ l, ‖b l‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ s, c s • DeckTransformations.restrictToFiberAt hj a (F' s)) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)))
        (∑ s, g.symm (c s) • DeckTransformations.restrictToFiberAt hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) (F s))) := by
  have hgs := isIsometric_symm g hg
  have hsa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) := inOpenUnitPolydisc_evalTsum hσ ha
  have has : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) := fun m => by rw [hgs]; exact hsa m
  have hpab : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (gluePoint a b) := norm_gluePoint_lt_one ha hb
  have hb'' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ m) := inOpenUnitPolydisc_evalTsum hτ hpab
  have hbs : ∀ l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ‖g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1))‖ < 1 := fun l => by
    rw [hgs]; exact hb'' _
  have htp : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ m)) =
      gluePoint (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)) := by
    conv_lhs => rw [eq_gluePoint_castLE hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ m))]
    congr 1; funext m
    rw [hτσ, evalTsum_gluePoint_baseToAll hj ha hb (hσ.1 m).1.hasBoundedCoeffs]
  have hpt2 : gluePoint (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)) =
      fun m => (g : Q →+* Q) (gluePoint (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)))
        (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1))) m) := by
    funext m; simp only [gluePoint]; split_ifs <;> simp
  have hF' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F' s) := fun s => by
    rw [hFF s]; exact hasBoundedCoeffs_subst_map hτ hτ0 g hg (hF s)
  rw [evalTsum_sum_smul hb c _ fun s => hasBoundedCoeffs_fiberAt hj ha (hF' s),
    evalTsum_sum_smul hbs _ _ fun s => hasBoundedCoeffs_fiberAt hj has (hF s), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, AlgEquiv.apply_symm_apply, evalTsum_fiberAt hj ha hb (hF' s), hFF,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, evalTsum_comp hτ hpab (hasBoundedCoeffs_map_of_isIsometric g hg (hF s)), htp, hpt2,
    evalTsum_map (g : Q →+* Q) hg (norm_gluePoint_lt_one has hbs) (hF s), evalTsum_fiberAt hj has hbs (hF s)]
  rfl

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end FiberSupNorm

section FiberSumSupNorm

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n j : ℕ}

lemma hasBoundedCoeffs_sum_smul_fiberAt (hj : j ≤ n) [CompleteSpace Q] {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {r : ℕ} (c : Fin r → Q)
    (F : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • DeckTransformations.restrictToFiberAt hj a (F s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj ha (hF s))

lemma eq_of_evalTsum_eq_of_isPolydiscAutomorphism {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} [CompleteSpace Q] (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {x y : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x)
    (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (h : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (σ m)) : x = y := by
  obtain ⟨σi, hσi, hd1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hσ
  have e1 := evalTsum_evalTsum_eq_self_of_comp_eq_X hσi hσ hd1 hx
  have e2 := evalTsum_evalTsum_eq_self_of_comp_eq_X hσi hσ hd1 hy
  rw [← e1, ← e2, h]

theorem supNorm_sum_smul_fiberAt_subst_map (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hj : j ≤ n) {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {r : ℕ}
    (F F' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s))
    (hFF : ∀ s, F' s = subst τ (map (g : Q →+* Q) (F s))) (c : Fin r → Q) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • DeckTransformations.restrictToFiberAt hj a (F' s)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g.symm (c s) • DeckTransformations.restrictToFiberAt hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) (F s)) := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hgs := isIsometric_symm g hg
  have hF' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F' s) := fun s => by
    rw [hFF s]; exact hasBoundedCoeffs_subst_map hτ hτ0 g hg (hF s)
  have hsa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) := inOpenUnitPolydisc_evalTsum hσ ha
  have has : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) := fun m => by rw [hgs]; exact hsa m
  have hB1 := hasBoundedCoeffs_sum_smul_fiberAt hj ha c F' hF'
  have hB2 := hasBoundedCoeffs_sum_smul_fiberAt hj has (fun s => g.symm (c s)) F hF
  apply le_antisymm
  · refine supNorm_le_of_forall_exists_norm_evalTsum_le hQ hB1 hB2 fun b hb =>
      ⟨fun l => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)), fun l => ?_, ?_⟩
    · rw [hgs]; exact inOpenUnitPolydisc_evalTsum hτ (norm_gluePoint_lt_one ha hb) _
    · rw [evalTsum_sum_smul_fiberAt_subst_map hj hτ hτ0 hσ hτσ g hg F F' hF hFF c ha hb, hg]
  · refine supNorm_le_of_forall_exists_norm_evalTsum_le hQ hB2 hB1 fun bs hbs => ?_
    obtain ⟨τi, hτi, -, hc2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
    set x : Fin n → Q := gluePoint (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => g (bs l)) with hxdef
    have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := norm_gluePoint_lt_one hsa fun l => by rw [hg]; exact hbs l
    set q : Fin n → Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τi m) with hqdef
    have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc q := inOpenUnitPolydisc_evalTsum hτi hx
    have hqx : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum q (τ m)) = x := evalTsum_evalTsum_eq_self_of_comp_eq_X hτ hτi hc2 hx
    have hqs := eq_gluePoint_castLE hj q
    set qb : Fin j → Q := fun m => q (Fin.castLE hj m)
    set qv : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q := fun l => q l.1
    have hqb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc qb := fun m => hq _
    have hqv : ∀ l, ‖qv l‖ < 1 := fun l => hq _
    have hbase : qb = a := by
      refine eq_of_evalTsum_eq_of_isPolydiscAutomorphism hσ hqb ha (funext fun m => ?_)
      have h1 := congrFun hqx (Fin.castLE hj m)
      rw [hqs, hτσ, evalTsum_gluePoint_baseToAll hj hqb hqv (hσ.1 m).1.hasBoundedCoeffs, hxdef, gluePoint_castLE] at h1
      exact h1
    refine ⟨qv, hqv, ?_⟩
    rw [evalTsum_sum_smul_fiberAt_subst_map hj hτ hτ0 hσ hτσ g hg F F' hF hFF c ha hqv, hg]
    apply le_of_eq
    congr 2
    funext l
    have h1 := congrFun hqx l.1
    rw [hqs, hxdef, gluePoint_apply_val] at h1
    rw [← hbase, h1, AlgEquiv.symm_apply_apply]

end

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {p n j : ℕ} {t : Fin n → K} {η η' : K →ₐ[k] Q}

lemma hasBoundedCoeffs_seriesMap (S : TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma hasBoundedCoeffs_baseMap (S : TangentModelData p η t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) := by
  obtain ⟨C, hC⟩ := hasBoundedCoeffs_seriesMap S ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  exact ⟨C, fun J => hC _⟩

theorem quotientRel_iff_of_subst_map (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hj : j ≤ n) (S : TangentModelData p η t j) (S' : TangentModelData p η' t j) (hM : S'.M = S.M)
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : IsAutFixingOrigin τ) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hσ : IsAutFixingOrigin σ) (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m))
    (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (map (g : Q →+* Q) (S.Φ h)))
    (hβ : ∀ m, DeckTransformations.baseMap S' hj m = subst σ (map (g : Q →+* Q) (DeckTransformations.baseMap S hj m))) :
    ∀ κ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (DeckTransformations.QuotientRel S' hj κ a a' ↔
      DeckTransformations.QuotientRel S hj κ (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m))) := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hgs := isIsometric_symm g hg
  intro κ a a' ha ha'
  have hs : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m)) := fun x hx m => by
    rw [hgs]; exact inOpenUnitPolydisc_evalTsum hσ.1 hx m
  have hinj : ∀ x y : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y →
      ((fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m))) = (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ m))) ↔ x = y) := by
    intro x y hx hy
    refine ⟨fun h => eq_of_evalTsum_eq_of_isPolydiscAutomorphism hσ.1 hx hy (funext fun m => ?_), fun h => h ▸ rfl⟩
    have := congrFun h m
    exact g.symm.injective this
  have hev : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (DeckTransformations.baseMap S' hj m) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m))) (DeckTransformations.baseMap S hj m)) := by
    intro x hx m
    have hsx := hs x hx
    rw [hβ, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ.2, evalTsum_comp hσ.1 hx (hasBoundedCoeffs_map_of_isIsometric g hg (hasBoundedCoeffs_baseMap S hj m))]
    show _ = (g : Q →+* Q) _
    rw [← evalTsum_map (g : Q →+* Q) hg hsx (hasBoundedCoeffs_baseMap S hj m)]
    congr 1; funext m'; simp
  have hpair : DeckTransformations.SameBetaValues S' hj a a' ↔ DeckTransformations.SameBetaValues S hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)))
      (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m))) := by
    unfold DeckTransformations.SameBetaValues
    simp only [ha, ha', hs a ha, hs a' ha', true_and, hev a ha, hev a' ha']
    exact forall_congr' fun m => g.injective.eq_iff
  let toS : S'.M → S.M := fun x => ⟨x, hM ▸ x.2⟩
  let toS' : S.M → S'.M := fun x => ⟨x, hM.symm ▸ x.2⟩
  have hbl : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ (r : ℕ) (c : Fin r → Q) (h : Fin r → S'.M),
      DeckTransformations.blockNorm S' hj x c h = DeckTransformations.blockNorm S hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m)))
        (fun s => g.symm (c s)) (fun s => toS (h s)) := by
    intro x hx r c h
    exact supNorm_sum_smul_fiberAt_subst_map hQ hj hτ.1 hτ.2 hσ.1 hτσ g hg (fun s => S.Φ (toS (h s))) (fun s => S'.Φ (h s))
      (fun s => hasBoundedCoeffs_seriesMap S _) (fun s => hΦ _ _ rfl) c hx
  cases κ with
  | top =>
    show (Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a') ↔ (Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc _ ∧ _ = _)
    rw [hinj a a' ha ha']
    simp [ha, hs a ha]
  | flat => exact hpair
  | inv =>
    show (DeckTransformations.SameBetaValues S' hj a a' ∧ _) ↔ (DeckTransformations.SameBetaValues S hj _ _ ∧ _)
    rw [hpair]
    refine and_congr_right fun _ => ⟨fun H r c h => ?_, fun H r c h => ?_⟩
    · have e1 := hbl a ha r (fun s => g (c s)) (fun s => toS' (h s))
      have e2 := hbl a' ha' r (fun s => g (c s)) (fun s => toS' (h s))
      simp only [AlgEquiv.symm_apply_apply] at e1 e2
      have ee : (fun s => toS (toS' (h s))) = h := funext fun s => rfl
      rw [ee] at e1 e2
      rw [← e1, ← e2]
      exact H r _ _
    · rw [hbl a ha, hbl a' ha']
      exact H r _ _

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end FiberSumSupNorm

section BaseSubstitution

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {L Q : Type u} [Field L] [Algebra k L] [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {n j : ℕ}

lemma baseToAll_fiberCoeff_zero_of_varsSubset (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) :
    DeckTransformations.baseToAll hj (DeckTransformations.fiberCoeff hj f 0) = f := by
  rw [ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, ArtinSchreierFlows.BaseChangeConjugation.fiberCoeff_zero, ArtinSchreierFlows.BaseChangeConjugation.rename_killCompl_of_varsSubset hj hf]

lemma map_baseToAll (hj : j ≤ n) (g : Q →+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : map g (DeckTransformations.baseToAll hj f) = DeckTransformations.baseToAll hj (map g f) := by
  unfold DeckTransformations.baseToAll
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

theorem isAutFixingOrigin_and_exists_base_subst_map (hj : j ≤ n) (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → L) (t : Fin n → L)
    (ht : ∀ m : Fin j, t (Fin.castLE hj m) = b ⟨Fin.castLE hj m, m.2⟩)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ (b m)))
    (hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ' (b m)))
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) (τ τ₂ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) (hτ₂ : ∀ m, CoeffNormLeOne (τ₂ m) ∧ constantCoeff (τ₂ m) = 0)
    (heq : ∀ h, Φ' h = subst τ (map (g : Q →+* Q) (Φ h)))
    (heq₂ : ∀ h, Φ h = subst τ₂ (map (g.symm : Q →+* Q) (Φ' h)))
    (hlin : jacobianAtOrigin (fun a => Φ (t a)) ≠ 0) (hlin' : jacobianAtOrigin (fun a => Φ' (t a)) ≠ 0) :
    IsAutFixingOrigin τ ∧ ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, IsAutFixingOrigin σ ∧ (∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) ∧
      ∀ m : Fin j, DeckTransformations.fiberCoeff hj (Φ' (b ⟨Fin.castLE hj m, m.2⟩)) 0 =
        subst σ (map (g : Q →+* Q) (DeckTransformations.fiberCoeff hj (Φ (b ⟨Fin.castLE hj m, m.2⟩)) 0)) := by
  have hc := subst_map_comp_eq_X g (fun a => Φ' (t a)) hlin' τ τ₂ (fun m => (hτ m).2) (fun m => (hτ₂ m).2)
    (fun a => Φ (t a)) (fun a => heq _) (fun a => heq₂ _)
  have hA : IsAutFixingOrigin τ :=
    isAutFixingOrigin_of_subst_eq_X hτ (fun m => ⟨coeffNormLeOne_map g hg (hτ₂ m).1, constantCoeff_map_eq_zero g (hτ₂ m).2⟩) hc
  refine ⟨hA, ?_⟩
  have hτd : ‖(linearPart τ).det‖ = 1 := by
    rw [← constantCoeff_jacobian]
    exact hA.1.2
  set β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
    fun m => map (g : Q →+* Q) (DeckTransformations.fiberCoeff hj (Φ (b ⟨Fin.castLE hj m, m.2⟩)) 0)
  set β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => DeckTransformations.fiberCoeff hj (Φ' (b ⟨Fin.castLE hj m, m.2⟩)) 0
  have hFG : ∀ m, (fun a => map (g : Q →+* Q) (Φ (t a))) (Fin.castLE hj m) = DeckTransformations.baseToAll hj (β m) := by
    intro m
    simp only [β]
    rw [← map_baseToAll, baseToAll_fiberCoeff_zero_of_varsSubset hj (hb _), ht]
  obtain ⟨d, hd, -⟩ := exists_det_linearPart_eq_mul_of_base hj (fun a => map (g : Q →+* Q) (Φ (t a))) β hFG
  have hβ : (linearPart β).det ≠ 0 := by
    intro h0
    have hdet : (linearPart fun a => map (g : Q →+* Q) (Φ (t a))).det = g (jacobianAtOrigin fun a => Φ (t a)) := by
      rw [jacobianAtOrigin]
      show _ = (g : Q →+* Q) _
      rw [RingHom.map_det]
      rfl
    rw [hdet, h0, zero_mul] at hd
    exact hlin ((map_eq_zero_iff g g.injective).1 hd)
  have h : ∀ a, DeckTransformations.baseToAll hj (β' a) = subst τ (DeckTransformations.baseToAll hj (β a)) := by
    intro a
    simp only [β, β']
    rw [baseToAll_fiberCoeff_zero_of_varsSubset hj (hb' _), ← map_baseToAll, baseToAll_fiberCoeff_zero_of_varsSubset hj (hb _), heq]
  obtain ⟨σ, hσ, hτσ, hσβ⟩ := exists_isAutFixingOrigin_base_subst hj τ hτ hτd β β' hβ h
  exact ⟨σ, hσ, hτσ, hσβ⟩

end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end BaseSubstitution

end BaseSubstitution

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations.NormDetectingFibers Desingularization.FiniteGeneration.SubstitutionOrder

theorem stateConjugateTriangular_of_tangentSystemIsFiberSystem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) : StateConjugateTriangular k p := by
  intro K Q _ _ _ _ _ η η' n t j hj S S' g hQ hEssFiniteType hSepB hM hg hgη hsm
  obtain ⟨M', a', pw', bm', Φ', vc', base'⟩ := S'
  change M' = S.M at hM
  have hsmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) := by
    have hsub : Set.range (η.comp S.M.val) ⊆ Set.range η := by rintro _ ⟨h, rfl⟩; exact ⟨h, rfl⟩
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt hsm.1, hsm.2⟩
  have hsmM' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η'.comp S.M.val)) := by
    have hsub : Set.range (η'.comp S.M.val) ⊆ (⇑g) '' Set.range η := by
      rintro _ ⟨h, rfl⟩; exact ⟨η h, ⟨h, rfl⟩, hgη h⟩
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt hsm.1), hsm.2⟩
  subst hM
  set b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → S.M := fun m => ⟨t m.1, S.base_mem m⟩ with hbdef
  obtain ⟨-, y, hrel, -⟩ := hSep K n j S.a t S.M S.base_mem hSepB S.pow_mem
  set t'' : Fin n → S.M := Sum.elim b y ∘ finEquivBaseSumVertical n j with ht''def
  have ht'' : IsSeparatingBasis k t'' := isSeparatingBasis_comp_of_isRelativePBasis (p := p) (Sum.elim b y) (finEquivBaseSumVertical n j) hrel
  have htb : ∀ m : Fin j, t'' (Fin.castLE hj m) = b ⟨Fin.castLE hj m, m.2⟩ := by
    intro m
    show Sum.elim b y (finEquivBaseSumVertical n j (Fin.castLE hj m)) = _
    rw [finEquivBaseSumVertical_of_lt (Fin.castLE hj m) m.2]
    rfl
  obtain ⟨τ, τ₂, hτ, hτ₂, heq, heq₂, hlin, hlin'⟩ := exists_subst_map_eq_both_ways hVC (η.comp S.M.val) (η'.comp S.M.val)
    S.Φ Φ' S.vc vc' g hg (fun h => by simp [hgη]) t'' ht'' hsmM hsmM'
  obtain ⟨hτA, σ, hσA, hτσ, hβ⟩ :=
    isAutFixingOrigin_and_exists_base_subst_map hj S.Φ Φ' b t'' htb S.base base' g hg τ τ₂ hτ hτ₂ heq heq₂ hlin hlin'
  obtain ⟨-, σ₂, hσ₂A, hτσ₂, -⟩ :=
    isAutFixingOrigin_and_exists_base_subst_map hj Φ' S.Φ b t'' htb base' S.base g.symm (isIsometric_symm g hg) τ₂ τ hτ₂ hτ heq₂
      (fun h => by rw [AlgEquiv.symm_symm]; exact heq h) hlin' hlin
  obtain ⟨Ψ, hΨ, hfib⟩ := (hVC S.M Q n (η.comp S.M.val) S.Φ S.vc hsmM).2 j b y hrel S.base
  have hetv : jacobianAtOrigin (fun a => restrictToFiber (j := j) (S.Φ (y a))) ≠ 0 := by
    have := hfib.et; simp only [hΨ] at this; exact this
  set ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q := fun l => restrictToFiber (j := j) (τ l.1) with hρdef
  set ρ₂ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q := fun l => restrictToFiber (j := j) (τ₂ l.1) with hρ₂def
  have hfibI : ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q), CoeffNormLeOne f → constantCoeff f = 0 →
      CoeffNormLeOne (restrictToFiber (j := j) f) ∧ constantCoeff (restrictToFiber (j := j) f) = 0 := by
    intro f hf h0
    refine ⟨fun I => hf _, ?_⟩
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.mapDomain Subtype.val (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ)) f = 0
    rw [Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, h0]
  have hρ : ∀ l, CoeffNormLeOne (ρ l) ∧ constantCoeff (ρ l) = 0 := fun l => hfibI _ (hτ _).1 (hτ _).2
  have hρ₂ : ∀ l, CoeffNormLeOne (ρ₂ l) ∧ constantCoeff (ρ₂ l) = 0 := fun l => hfibI _ (hτ₂ _).1 (hτ₂ _).2
  have h1 : ∀ h, restrictToFiber (j := j) (Φ' h) = subst ρ (map (g : Q →+* Q) (restrictToFiber (j := j) (S.Φ h))) := by
    intro h
    rw [heq, restrictToFiber_subst hj τ (fun m => (hτ m).2) σ hσA.2 hτσ, restrictToFiber_map]
  have h2 : ∀ h, restrictToFiber (j := j) (S.Φ h) = subst ρ₂ (map (g.symm : Q →+* Q) (restrictToFiber (j := j) (Φ' h))) := by
    intro h
    rw [heq₂, restrictToFiber_subst hj τ₂ (fun m => (hτ₂ m).2) σ₂ hσ₂A.2 hτσ₂, restrictToFiber_map]
  have hc := subst_map_comp_eq_X g.symm (fun a => restrictToFiber (j := j) (S.Φ (y a))) hetv ρ₂ ρ (fun l => (hρ₂ l).2)
    (fun l => (hρ l).2) (fun a => restrictToFiber (j := j) (Φ' (y a))) (fun a => h2 _)
    (fun a => by rw [AlgEquiv.symm_symm]; exact h1 _)
  have hinv := subst_map_symm_subst_map_eq_self g ρ ρ₂ (fun l => (hρ l).2) (fun l => (hρ₂ l).2) hc
  have hΦ : ∀ (h : S.M) (h' : S.M), (h' : K) = h → Φ' h' = subst τ (map (g : Q →+* Q) (S.Φ h)) := by
    intro h h' e
    have : h' = h := Subtype.ext e
    subst this
    exact heq h'
  refine ⟨τ, σ, hτA, hσA, hτσ, hΦ, fun hJ => hasNormDetectingFibers_of_subst_map S.Φ Φ' g hg ρ ρ₂ hρ hρ₂ h1 hinv hJ, ?_⟩
  exact quotientRel_iff_of_subst_map hQ hj S ⟨S.M, a', pw', bm', Φ', vc', base'⟩ rfl g hg hτA hσA hτσ hΦ (fun m => hβ m)

end Desingularization.LogResolution.DeckTransformations
