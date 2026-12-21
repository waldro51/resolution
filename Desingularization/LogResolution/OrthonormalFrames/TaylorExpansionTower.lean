module

public import Desingularization.LogResolution.OrthonormalFrames.IteratedArtinSchreier
public import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder

@[expose] public section

section TaylorRemainder

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst B f) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hB0]
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 B := fun a => ⟨hBi a, by rw [hB0, norm_zero]⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hadm le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.1 hf))

lemma hasIntegralCoeffs_hasseDeriv (I : Fin j →₀ ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (hasseDeriv I f) := fun J => by
  rw [coeff_hasseDeriv, norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hf _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one P _

lemma hasIntegralCoeffs_X (b : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun J => by
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun J => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma hasIntegralCoeffs_artinSchreierSubst {p : ℕ} (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (b : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold FiberSystems.artinSchreierSubst
  split_ifs
  · refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).pow_mem (hasIntegralCoeffs_X b) p) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).mul_mem (hasIntegralCoeffs_C ?_) (hasIntegralCoeffs_X b))
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ.le
  · exact hasIntegralCoeffs_X b

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasseDeriv_single_one (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv (Finsupp.single b 1) f = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  ext J
  rw [coeff_hasseDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Finset.prod_eq_single b]
  · simp
  · intro s _ hs; simp [Finsupp.single_apply, Ne.symm hs]
  · simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def artinSchreierComp (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun b => subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

lemma constantCoeff_artinSchreierComp {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    constantCoeff (artinSchreierComp p w a π b) = 0 := by
  rw [artinSchreierComp, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hw0]; exact constantCoeff_artinSchreierSubst a π b

noncomputable def taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IteratedSeries j P :=
  map (substHom hB0) (taylor f) - C (subst B f)

lemma coeff_taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (taylorRemainderAt hB0 f) = subst B (hasseDeriv I f) - if I = 0 then subst B f else 0 := by
  rw [taylorRemainderAt, map_sub, coeff_map, coeff_taylor, substHom_apply, coeff_C]

lemma constantCoeff_taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (taylorRemainderAt hB0 f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorRemainderAt, hasseDeriv_zero, if_pos rfl, sub_self]

theorem taylorSubConst_subst_subst_artinSchreierSubst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P)
    (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) :
    taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m =
      subst (taylorSubConst w) (subst (artinSchreierIterated p a π) (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m))) := by
  have hAS := hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst (p := p) (j := j) a π)
  have hw := hasSubst_of_constantCoeff_zero hw0
  have hN := hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierIterated (p := p) (j := j) (P := P) a π)
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst w)
  have e0 : subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m)) = subst (artinSchreierComp p w a π) (v m) :=
    subst_comp_subst_apply hAS hw (v m)
  have e1 : taylorSubConst (artinSchreierComp p w a π) = fun b => subst (taylorSubConst w) (artinSchreierIterated p a π b) := funext (taylorSubConst_subst_artinSchreierSubst hw0 a π)
  show taylor (subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) -
    C (subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) = _
  rw [e0, taylor_subst (constantCoeff_artinSchreierComp hw0 a π), e1, ← subst_comp_subst_apply hN hD, taylorRemainderAt, subst_sub hN, subst_C,
    subst_sub hD, subst_C]

lemma coeff_taylorSubConst (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (taylorSubConst w m) = hasseDeriv I (w m) - if I = 0 then w m else 0 := by
  rw [taylorSubConst, map_sub, coeff_taylor, coeff_C]

lemma taylorSubConst_eq_taylorRemainderAt (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) :
    taylorSubConst v m = taylorRemainderAt (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) (v m) := by
  ext I : 1
  rw [coeff_taylorSubConst, coeff_taylorRemainderAt, subst_self]; rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def artinSchreierOverSubring (a : Fin j) (π : P) : Fin j → MvPowerSeries (Fin j) O :=
  fun b => if b = a then X b ^ p - C (algebraMap P O (π ^ (p - 1))) * X b else X b

lemma map_inclusionHom_artinSchreierOverSubring (a : Fin j) (π : P) (b : Fin j) : map (inclusionHom O) (artinSchreierOverSubring O p a π b) = artinSchreierIterated p a π b := by
  unfold artinSchreierOverSubring artinSchreierIterated; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, inclusionHom_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma coeffsMem_artinSchreierIterated (a : Fin j) (π : P) (b : Fin j) : CoeffsMem O (artinSchreierIterated p a π b) := fun I => by
  rw [← map_inclusionHom_artinSchreierOverSubring O, coeff_map, inclusionHom_apply]; exact (coeff I (artinSchreierOverSubring O p a π b)).2

lemma pushCoeffs_artinSchreierIterated {Q : Type u} [NormedField Q] (ξ : O →+* Q) (a : Fin j) (π : P) (b : Fin j) :
    pushCoeffs O ξ (artinSchreierIterated p a π b) = FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) b := by
  rw [← map_inclusionHom_artinSchreierOverSubring O, pushCoeffs, liftCoeffs_map_inclusionHom]
  unfold artinSchreierOverSubring FiberSystems.artinSchreierSubst; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C]

lemma coeffsMem_of_hasIntegralCoeffs (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {F : IteratedSeries j P} (h : ∀ I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I F)) : CoeffsMem O F :=
  fun I => (hO _).2 (hasBoundedCoeffs_of_hasIntegralCoeffs (h I))

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end TaylorRemainder

section ArtinSchreierTowerOfTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q)

theorem isAutFixingOrigin_pushCoeffs_taylorRemainderAt (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : FiberSystems.IsAutFixingOrigin v) :
    (∀ m, CoeffsMem O (taylorRemainderAt hB0 (v m))) ∧ FiberSystems.IsAutFixingOrigin (fun m => pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) := by
  have hvi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (v m) := fun m => (hv.1.1 m).1
  have hVi : ∀ m I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I (taylorRemainderAt hB0 (v m))) := fun m I => by
    rw [coeff_taylorRemainderAt]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem (hasIntegralCoeffs_subst hB0 hBi (hasIntegralCoeffs_hasseDeriv I (hvi m))) ?_
    split_ifs
    · exact hasIntegralCoeffs_subst hB0 hBi (hvi m)
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).zero_mem
  have hmem : ∀ m, CoeffsMem O (taylorRemainderAt hB0 (v m)) := fun m => coeffsMem_of_hasIntegralCoeffs O hO (hVi m)
  have hc : ∀ m I, coeff I (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) = ξ ⟨_, hmem m I⟩ := fun m I =>
    coeff_pushCoeffs O ξ (hmem m I)
  have h0 : ∀ m, constantCoeff (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    have : (⟨coeff 0 (taylorRemainderAt hB0 (v m)), hmem m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (taylorRemainderAt hB0 (v m)) = 0
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorRemainderAt])
    rw [this, map_zero]
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) := fun m I => by
    rw [hc, hξ]; exact supNorm_le_one_of_hasIntegralCoeffs (hVi m I)
  have hM : ∀ a b, subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)) ∈ O := fun a b =>
    (hO _).2 (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hvi a) b)))
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) =
      ξ (Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O))) := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, hc]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
    congr 1
    apply Subtype.ext
    show coeff _ (taylorRemainderAt hB0 (v a)) = _
    rw [coeff_taylorRemainderAt, if_neg (by simp), sub_zero, hasseDeriv_single_one]
  have hdet : ((Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O)) : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) := by
    rw [← inclusionHom_apply, RingHom.map_det, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, ← substHom_apply hB0, RingHom.map_det]
    congr 1
    ext a b
    simp [inclusionHom_apply, substHom_apply, RingHom.mapMatrix_apply]
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v)) = 1 := by
    have hi := hasIntegralCoeffs_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hvi)
    refine le_antisymm (supNorm_le_one_of_hasIntegralCoeffs hi) ?_
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_hasIntegralCoeffs hi) 0
    rwa [coeff_zero_eq_constantCoeff_apply, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hB0, hv.1.2] at this
  refine ⟨hmem, ⟨fun m => ⟨hint m, by rw [h0, norm_zero]; exact zero_lt_one⟩, ?_⟩, h0⟩
  rw [hjac, hξ, hdet, hsup]

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q) {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma norm_apply_algebraMap (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (π : P) : ‖ξ (algebraMap P O π)‖ = ‖π‖ := by
  rw [hξ, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem isArtinSchreierTower_pushCoeffs_taylorSubConst (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hw : FiberSystems.IsArtinSchreierTower p r w) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) ∧ (∀ m, CoeffsMem O (taylorSubConst w m)) ∧
      FiberSystems.IsArtinSchreierTower p r (fun m => pushCoeffs O ξ (taylorSubConst w m)) := by
  induction hw with
  | base v hv =>
    have hX := isAutFixingOrigin_pushCoeffs_taylorRemainderAt O ξ hO hξ (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) hasIntegralCoeffs_X hv
    refine ⟨fun m => ⟨(hv.1.1 m).1, hv.2 m⟩, fun m => ?_, ?_⟩
    · rw [taylorSubConst_eq_taylorRemainderAt]; exact hX.1 m
    · have e : (fun m => pushCoeffs O ξ (taylorSubConst v m)) = fun m => pushCoeffs O ξ (taylorRemainderAt (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          (fun a => by simp) (v m)) := funext fun m => by rw [taylorSubConst_eq_taylorRemainderAt]
      rw [e]; exact FiberSystems.IsArtinSchreierTower.base _ hX.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨hwi, hwm, ht⟩ := ih
    have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwi m).2
    have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) := fun m => (hwi m).1
    have hAi : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (artinSchreierComp p w a π b) := fun b => hasIntegralCoeffs_subst hw0 hwI (hasIntegralCoeffs_artinSchreierSubst a hπ1 b)
    have hV := isAutFixingOrigin_pushCoeffs_taylorRemainderAt O ξ hO hξ (constantCoeff_artinSchreierComp hw0 a π) hAi hv
    have key : ∀ m, CoeffsMem O (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) ∧
        pushCoeffs O ξ (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) =
          subst (fun b => pushCoeffs O ξ (taylorSubConst w b))
            (subst (FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (pushCoeffs O ξ (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := by
      intro m
      rw [taylorSubConst_subst_subst_artinSchreierSubst hw0 a π v m]
      obtain ⟨h1, e1⟩ := coeffsMem_subst_and_pushCoeffs_subst O ξ (constantCoeff_artinSchreierIterated (p := p) a π) (coeffsMem_artinSchreierIterated O a π) (hV.1 m)
      obtain ⟨h2, e2⟩ := coeffsMem_subst_and_pushCoeffs_subst O ξ (constantCoeff_taylorSubConst w) hwm h1
      refine ⟨h2, ?_⟩
      rw [e2, e1]
      congr 2
      funext b
      exact pushCoeffs_artinSchreierIterated O ξ a π b
    refine ⟨fun m => ⟨hasIntegralCoeffs_subst hw0 hwI (hasIntegralCoeffs_subst (constantCoeff_artinSchreierSubst a π) (hasIntegralCoeffs_artinSchreierSubst a hπ1) (hv.1.1 m).1), ?_⟩,
      fun m => (key m).1, ?_⟩
    · rw [FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hw0, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_artinSchreierSubst a π)]
      exact hv.2 m
    · have e : (fun m => pushCoeffs O ξ (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m)) =
          fun m => subst (fun b => pushCoeffs O ξ (taylorSubConst w b))
            (subst (FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (pushCoeffs O ξ (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := funext fun m => (key m).2
      rw [e]
      have hn := norm_apply_algebraMap O ξ hξ π
      exact FiberSystems.IsArtinSchreierTower.step r _ a _ _ ht (fun h => hπ0 (norm_eq_zero.1 (by rw [← hn, h, norm_zero])))
        (by rw [hn]; exact hπ1) hV.2

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end ArtinSchreierTowerOfTaylor

section TaylorExpansionTower

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem taylorExpansionIsTower {p : ℕ} [Fact p.Prime] : TaylorExpansionIsTower.{u} p := by
  intro j P Q _ _ _ _ _ O ξ hO hξ r w w' hw hw'0 hw'
  obtain ⟨-, hwm, ht⟩ := ArtinSchreierIteration.isArtinSchreierTower_pushCoeffs_taylorSubConst O ξ hO hξ r w hw
  convert ht using 1
  funext m
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, hw'0, ArtinSchreierIteration.coeff_pushCoeffs O ξ (hwm m 0)]
    have : (⟨coeff 0 (ArtinSchreierIteration.taylorSubConst w m), hwm m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (ArtinSchreierIteration.taylorSubConst w m) = 0
        rw [coeff_zero_eq_constantCoeff_apply, ArtinSchreierIteration.constantCoeff_taylorSubConst])
    rw [this, map_zero]
  · have hm := hwm m I
    rw [ArtinSchreierIteration.coeff_taylorSubConst, if_neg hI, sub_zero] at hm
    rw [hw' m I ⟨hasseDeriv I (w m), hm⟩ hI rfl, ArtinSchreierIteration.coeff_pushCoeffs O ξ (hwm m I)]
    congr 1
    apply Subtype.ext
    show hasseDeriv I (w m) = coeff I (ArtinSchreierIteration.taylorSubConst w m)
    rw [ArtinSchreierIteration.coeff_taylorSubConst, if_neg hI, sub_zero]

end Desingularization.LogResolution.DeckTransformations

end TaylorExpansionTower
