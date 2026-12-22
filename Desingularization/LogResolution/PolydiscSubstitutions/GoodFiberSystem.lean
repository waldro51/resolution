module

public import Desingularization.LogResolution.PolydiscSubstitutions.RelativePBasis
public import Desingularization.LogResolution.PolydiscSubstitutions.PowerSeriesAtPoint
public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
public import Desingularization.LogResolution.ContractionFlows.TowerFiniteOrbits
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality

@[expose] public section

section AdjoinSeparability

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open IntermediateField Desingularization.LogResolution.FiberSystems

section
variable {M : Type u} [Field M]

variable {k : Type u} [Field k] [Algebra k M]

lemma isRelativePBasis_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (B : IntermediateField k M) {z : ι → M} (e : ι' ≃ ι)
    (h : IsRelativePBasis B z) : IsRelativePBasis B (z ∘ ⇑e) :=
  Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isRelativePBasis_comp_equiv B e h

end

section
variable {k M R : Type*} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]

lemma algHom_eq_of_mem_adjoin (φ₁ φ₂ : M →ₐ[k] R) (S : Set M) (h : ∀ x ∈ S, φ₁ x = φ₂ x) :
    ∀ x ∈ adjoin k S, φ₁ x = φ₂ x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    · have e1 : φ₁ x * φ₁ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e2 : φ₂ x * φ₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e3 : φ₂ x⁻¹ * φ₂ x = 1 := by rw [mul_comm]; exact e2
      calc φ₁ x⁻¹ = (φ₂ x⁻¹ * φ₂ x) * φ₁ x⁻¹ := by rw [e3, one_mul]
        _ = φ₂ x⁻¹ * (φ₁ x * φ₁ x⁻¹) := by rw [hx]; ring
        _ = φ₂ x⁻¹ := by rw [e1, mul_one]

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

end AdjoinSeparability

section SeparatingBasis

section LeafFiberAlgHom

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

lemma powerSeries_C_eq_mvPowerSeries_C {P : Type*} [CommRing P] (c : P) :
    (PowerSeries.C c : PowerSeries P) = (MvPowerSeries.C c : MvPowerSeries Unit P) := rfl
lemma powerSeries_X_eq_mvPowerSeries_X {P : Type*} [CommRing P] :
    (PowerSeries.X : PowerSeries P) = (MvPowerSeries.X () : MvPowerSeries Unit P) := rfl
lemma powerSeries_subst_eq_subst {P : Type*} [CommRing P] {σ : Type*} (a : MvPowerSeries σ P) (f : PowerSeries P) :
    PowerSeries.subst a f = subst (fun _ : Unit => a) f := rfl

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

def leafCoord (hj : j + 1 ≤ n) : Fin (n - j) := ⟨0, by omega⟩

noncomputable def leafSubst (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P) :
    Fin n → MvPowerSeries (Fin (n - j)) P :=
  fun m => if h : (m : ℕ) < j + 1 then toMvPowerSeriesAt (leafCoord hj) (u ⟨m, h⟩) else X ⟨m - j, by omega⟩

lemma constantCoeff_leafSubst (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (m : Fin n) : constantCoeff (leafSubst hj u m) = 0 := by
  unfold leafSubst; split_ifs
  · exact constantCoeff_toMvPowerSeriesAt_eq_zero _ (hu _)
  · exact constantCoeff_X _

lemma coeffNormLeOne_leafSubst (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P} (hu : ∀ m, CoeffNormLeOne (u m))
    (m : Fin n) : CoeffNormLeOne (leafSubst hj u m) := by
  unfold leafSubst; split_ifs
  · exact coeffNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffNormLeOne_X _) (hu _)
  · exact coeffNormLeOne_X _

lemma subst_toMvPowerSeriesAt {N : ℕ} (z : Fin N) {α : Type} [Finite α] {v : α → PowerSeries P}
    (hv : ∀ l, PowerSeries.constantCoeff (v l) = 0) (g : MvPowerSeries α P) :
    subst (fun l => toMvPowerSeriesAt z (v l)) g = toMvPowerSeriesAt z (subst v g) := by
  unfold toMvPowerSeriesAt
  rw [subst_subst_of_constantCoeff_eq_zero hv (fun _ => constantCoeff_X z)]

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k P] {M : IntermediateField k K}

noncomputable def leafFiberAlgHom (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P :=
  ((substAlgHom (hasSubst_of_constantCoeff_eq_zero (constantCoeff_leafSubst hj hu))).restrictScalars k).comp Φ

lemma leafFiberAlgHom_apply (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (h : M) :
    leafFiberAlgHom Φ hj u hu h = subst (leafSubst hj u) (Φ h) := by
  simp [leafFiberAlgHom, coe_substAlgHom]

lemma leafFiberAlgHom_eq_C_add_line (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (w β' : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)
    (U : Fin (j + 1) → PowerSeries P) (A : PowerSeries P) (lam : P)
    (hw0 : ∀ l, constantCoeff (w l) = 0) (hU0 : ∀ l, PowerSeries.constantCoeff (U l) = 0)
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) +
      if m = Fin.last j then PowerSeries.C lam * PowerSeries.X else 0)
    (hleaf : ∀ m, (subst u (w m) : PowerSeries P) = PowerSeries.subst A (U m))
    (h : M) (m : Fin (j + 1)) (honly : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j + 1} (Φ h))
    (hβ : DeckTransformations.fiberCoeff hj (Φ h) 0 = subst w (β' m)) :
    leafFiberAlgHom Φ hj u hu h = C (constantCoeff (β' m)) +
      if m = Fin.last j then C lam * toMvPowerSeriesAt (leafCoord hj) A else 0 := by
  rw [leafFiberAlgHom_apply, subst_eq_subst_comp_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) (constantCoeff_leafSubst hj hu) (Φ h)
    (DeckTransformations.fiberCoeff hj (Φ h) 0)]
  rotate_left
  · intro I
    show coeff (Finsupp.mapDomain (Fin.castLE hj) I + Finsupp.mapDomain Subtype.val 0) (Φ h) = _
    rw [Finsupp.mapDomain_zero, add_zero]
  · intro K hK x hx
    exact ⟨⟨x, honly K hK x hx⟩, Fin.ext rfl⟩
  have hr : (leafSubst hj u ∘ Fin.castLE hj) = fun l => toMvPowerSeriesAt (leafCoord hj) (u l) := by
    funext l
    simp only [Function.comp, leafSubst, Fin.val_castLE, dif_pos l.2]
  rw [hr, hβ, subst_toMvPowerSeriesAt _ hu, subst_subst_of_constantCoeff_eq_zero hw0 hu]
  simp only [hleaf, powerSeries_subst_eq_subst]
  rw [← subst_subst_of_constantCoeff_eq_zero hU0 (fun _ => hA0), hline m]
  split_ifs with hm
  · rw [powerSeries_C_eq_mvPowerSeries_C, powerSeries_C_eq_mvPowerSeries_C, powerSeries_X_eq_mvPowerSeries_X, subst_add_of_constantCoeff_eq_zero (fun _ => hA0), subst_mul_of_constantCoeff_eq_zero (fun _ => hA0), subst_C, subst_C,
      subst_X (hasSubst_of_constantCoeff_eq_zero (fun _ => hA0))]
    unfold toMvPowerSeriesAt
    rw [subst_add_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _), subst_mul_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _), subst_C,
      subst_C]
  · rw [powerSeries_C_eq_mvPowerSeries_C, add_zero, add_zero, subst_C]
    unfold toMvPowerSeriesAt
    rw [subst_C]

lemma coeff_single_leafFiberAlgHom (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (h : M) (b : Fin (n - j)) (hb : (b : ℕ) ≠ 0) :
    coeff (Finsupp.single b 1) (leafFiberAlgHom Φ hj u hu h) =
      coeff (Finsupp.single (⟨j + b, by omega⟩ : Fin n) 1) (Φ h) := by
  classical
  rw [leafFiberAlgHom_apply, coeff_single_subst_of_constantCoeff_eq_zero (constantCoeff_leafSubst hj hu), Finset.sum_eq_single (⟨j + b, by omega⟩ : Fin n)]
  · have : leafSubst hj u ⟨j + b, by omega⟩ = X b := by
      unfold leafSubst; rw [dif_neg (by simp; omega)]; congr 1; ext; simp
    rw [this, coeff_X, if_pos rfl, mul_one]
  · intro l _ hl
    have : coeff (Finsupp.single b 1) (leafSubst hj u l) = 0 := by
      unfold leafSubst; split_ifs with h1
      · rw [coeff_single_toMvPowerSeriesAt, if_neg]; intro e; apply hb; rw [e]; rfl
      · rw [coeff_X, if_neg]; intro e
        have e2 := Finsupp.single_left_injective one_ne_zero e
        apply hl; apply Fin.ext; have := congrArg Fin.val e2
        simp only [Fin.val_mk] at this ⊢; omega
    rw [this, mul_zero]
  · simp

noncomputable def separatingBasis (hj : j + 1 ≤ n) (s : M) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M) : Fin (n - j) → M :=
  fun l => if h : (l : ℕ) = 0 then s else yv ⟨⟨j + l, by omega⟩, by simp; omega⟩

def finSubEquivLeafSumVertical (hj : j + 1 ≤ n) : Fin (n - j) ≃ Unit ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) where
  toFun l := if h : (l : ℕ) = 0 then Sum.inl () else Sum.inr ⟨⟨j + l, by omega⟩, by simp; omega⟩
  invFun := Sum.elim (fun _ => leafCoord hj) fun v => ⟨v.1.1 - j, by have := v.1.2; omega⟩
  left_inv l := by
    by_cases h : (l : ℕ) = 0
    · simp only [dif_pos h, Sum.elim_inl]; ext; simp [leafCoord, h]
    · simp only [dif_neg h, Sum.elim_inr]; ext; simp
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟨v, hv1⟩, hv2⟩
    · simp [leafCoord]
    · have h : ¬ (v - j = 0) := by simp only at hv2; omega
      dsimp only [Sum.elim_inr]
      rw [dif_neg h]
      simp only [Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq]; simp only at hv2; omega

lemma finSubEquivLeafSumVertical_symm_inr (hj : j + 1 ≤ n) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1)) : ((finSubEquivLeafSumVertical hj).symm (Sum.inr v) : ℕ) = v.1.1 - j := rfl

lemma jacobianAtOrigin_leafFiberAlgHom_ne_zero (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (A : PowerSeries P) (lam c : P) (hlam : lam ≠ 0)
    (hA1 : PowerSeries.coeff 1 A ≠ 0) (s : M)
    (hs : leafFiberAlgHom Φ hj u hu s = C c + C lam * toMvPowerSeriesAt (leafCoord hj) A) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M)
    (hdet : (Matrix.of fun a b : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0) :
    jacobianAtOrigin (fun a => leafFiberAlgHom Φ hj u hu (separatingBasis hj s yv a)) ≠ 0 := by
  classical
  unfold jacobianAtOrigin
  set Mx := Matrix.of fun a b : Fin (n - j) => coeff (Finsupp.single b 1) (leafFiberAlgHom Φ hj u hu (separatingBasis hj s yv a))
  have hrow : ∀ b, Mx (leafCoord hj) b = lam * if b = leafCoord hj then PowerSeries.coeff 1 A else 0 := by
    intro b
    have hy : separatingBasis hj s yv (leafCoord hj) = s := dif_pos rfl
    simp only [Mx, Matrix.of_apply]
    rw [hy, hs, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_C_mul,
      coeff_single_toMvPowerSeriesAt]
  rw [← Matrix.det_reindex_self (finSubEquivLeafSumVertical hj), ← Matrix.fromBlocks_toBlocks (Matrix.reindex (finSubEquivLeafSumVertical hj) (finSubEquivLeafSumVertical hj) Mx)]
  have h12 : (Matrix.reindex (finSubEquivLeafSumVertical hj) (finSubEquivLeafSumVertical hj) Mx).toBlocks₁₂ = 0 := by
    ext i v
    simp only [Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.zero_apply]
    show Mx (leafCoord hj) _ = 0
    rw [hrow, if_neg, mul_zero]
    intro e; have := congrArg Fin.val e; simp [finSubEquivLeafSumVertical, leafCoord] at this; have := v.2; simp at this; omega
  rw [h12, Matrix.det_fromBlocks_zero₁₂]
  refine mul_ne_zero ?_ ?_
  · rw [Matrix.det_unique]
    show Mx (leafCoord hj) (leafCoord hj) ≠ 0
    rw [hrow, if_pos rfl]; exact mul_ne_zero hlam hA1
  · convert hdet using 2
    ext a b
    simp only [Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Mx]
    have hb : ((finSubEquivLeafSumVertical hj).symm (Sum.inr b) : ℕ) ≠ 0 := by
      have := b.2; simp at this; rw [finSubEquivLeafSumVertical_symm_inr]; omega
    rw [coeff_single_leafFiberAlgHom Φ hj u hu _ _ hb]
    have ha : ((finSubEquivLeafSumVertical hj).symm (Sum.inr a) : ℕ) ≠ 0 := by
      have := a.2; simp at this; rw [finSubEquivLeafSumVertical_symm_inr]; omega
    have hb' : (⟨j + ((finSubEquivLeafSumVertical hj).symm (Sum.inr b) : ℕ), by omega⟩ : Fin n) = b.1 := by
      apply Fin.ext; show j + ((finSubEquivLeafSumVertical hj).symm (Sum.inr b) : ℕ) = b.1.1
      have e := finSubEquivLeafSumVertical_symm_inr hj b; have := b.2; omega
    have ha' : separatingBasis hj s yv ((finSubEquivLeafSumVertical hj).symm (Sum.inr a)) = yv a := by
      simp only [separatingBasis, dif_neg ha]; apply congrArg; apply Subtype.ext; apply Fin.ext
      show j + ((finSubEquivLeafSumVertical hj).symm (Sum.inr a) : ℕ) = a.1.1
      have e := finSubEquivLeafSumVertical_symm_inr hj a; have := a.2; omega
    rw [hb', ha']

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

end LeafFiberAlgHom

section LeafFiberSystem

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k P] {M : IntermediateField k K}

theorem isFiberSystem_leafFiberAlgHom {p : ℕ} (η : K →ₐ[k] P) (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ)
    (hj : j + 1 ≤ n) (tb : Fin (j + 1) → M) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M) (B : IntermediateField k M)
    (hB : B = IntermediateField.adjoin k (Set.range fun m : Fin j => tb m.castSucc))
    (w β' : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (U u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P)
    (lam : P) (hlam : lam ≠ 0) (hw0 : ∀ l, constantCoeff (w l) = 0)
    (honly : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j + 1} (Φ (tb m)))
    (hβ : ∀ m, DeckTransformations.fiberCoeff hj (Φ (tb m)) 0 = subst w (β' m))
    (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) +
      if m = Fin.last j then PowerSeries.C lam * PowerSeries.X else 0)
    (hleaf : IsUniversalLeafDisc w U u A)
    (hjac : (Matrix.of fun m l => coeff (Finsupp.single l 1) (β' m)).det ≠ 0)
    (t0 : Fin n → M) (hfib0 : IsFiberSystem ⊥ t0 (η.comp M.val) Φ)
    (hdet : (Matrix.of fun a b : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0)
    (hdisp : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q),
      IsIsometric i → ∀ (σ' : Type) [Fintype σ'] (Ψ' : M →ₐ[k] MvPowerSeries σ' Q),
      IsContractingPolydisc B (i.comp (η.comp M.val)) Ψ' → CoeffNormLeOne (normalizedDisplacement Ψ' (tb (Fin.last j)) (i lam))) :
    IsFiberSystem B (separatingBasis hj (tb (Fin.last j)) yv) (η.comp M.val) (leafFiberAlgHom Φ hj u (fun m => (hleaf.1 m).2)) ∧
      leafFiberAlgHom Φ hj u (fun m => (hleaf.1 m).2) (tb (Fin.last j)) =
        C (η (tb (Fin.last j))) + C lam * toMvPowerSeriesAt (leafCoord hj) A := by
  classical
  have hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 := fun m => (hleaf.1 m).2
  obtain ⟨hu', hAI, hA0, hAn, hA1, hlw, huniv⟩ := hleaf
  have hcc : ∀ m, constantCoeff (β' m) = η (tb m) := by
    intro m
    rw [← constantCoeff_subst_of_constantCoeff_eq_zero hw0, ← hβ m, ← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) (Φ (tb m)) = _
    rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply,
      hvc.const]
    rfl
  have hbase : ∀ m, leafFiberAlgHom Φ hj u hu (tb m) = C (η (tb m)) +
      if m = Fin.last j then C lam * toMvPowerSeriesAt (leafCoord hj) A else 0 := by
    intro m
    rw [leafFiberAlgHom_eq_C_add_line Φ hj u hu w β' U A lam hw0 (fun l => (hU l).2) hA0 hline hlw (tb m) m (honly m) (hβ m),
      hcc]
  have hs : leafFiberAlgHom Φ hj u hu (tb (Fin.last j)) = C (η (tb (Fin.last j))) + C lam * toMvPowerSeriesAt (leafCoord hj) A := by
    rw [hbase, if_pos rfl]
  refine ⟨⟨⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩, ?_, ?_⟩, hs⟩
  · rw [leafFiberAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_leafSubst hj hu)]; exact hvc.const h
  · rw [leafFiberAlgHom_apply]
    exact norm_coeff_subst_le (constantCoeff_leafSubst hj hu) (coeffNormLeOne_leafSubst hj fun m => (hu' m).1) (norm_nonneg _)
      (hvc.contr h) I
  · rw [hB] at hb
    refine algHom_eq_of_mem_adjoin (leafFiberAlgHom Φ hj u hu)
      ((IsScalarTower.toAlgHom k P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)).comp (η.comp M.val)) _ ?_ b hb
    rintro _ ⟨m, rfl⟩
    rw [hbase, if_neg (Fin.castSucc_ne_last m), add_zero]
    simp [MvPowerSeries.algebraMap_apply]
  · exact jacobianAtOrigin_leafFiberAlgHom_ne_zero Φ hj u hu A lam _ hlam hA1 (tb (Fin.last j)) hs yv hdet
  · intro Q _ _ _ i hi σ' _ Ψ' hΨ'
    obtain ⟨τ0, hτ0, hΨτ⟩ := hfib0.univ Q i hi σ' Ψ'
      ⟨hΨ'.const, hΨ'.contr, fun b hb => hΨ'.cst b ((bot_le : (⊥ : IntermediateField k M) ≤ B) hb)⟩
    set a : Fin (j + 1) → MvPowerSeries σ' Q := fun l => τ0 (Fin.castLE hj l) with ha_def
    have ha0 : ∀ l, constantCoeff (a l) = 0 := fun l => (hτ0 _).2
    have haI : ∀ l, CoeffNormLeOne (a l) := fun l => (hτ0 _).1
    have hiw0 : ∀ l, constantCoeff (map (i : P →+* Q) (w l)) = 0 := by
      intro l; rw [constantCoeff_map, hw0, map_zero]
    have hΨa : ∀ m, Ψ' (tb m) =
        subst (fun l => subst a (map (i : P →+* Q) (w l))) (map (i : P →+* Q) (β' m)) := by
      intro m
      rw [hΨτ, subst_eq_subst_comp_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) (fun l => (hτ0 l).2) _
        (map (i : P →+* Q) (DeckTransformations.fiberCoeff hj (Φ (tb m)) 0))]
      · rw [hβ m, map_subst (hasSubst_of_constantCoeff_eq_zero hw0)]; exact subst_subst_of_constantCoeff_eq_zero hiw0 ha0 _
      · intro I
        rw [coeff_map, coeff_map]
        show i (coeff (Finsupp.mapDomain (Fin.castLE hj) I + Finsupp.mapDomain Subtype.val 0) _) = _
        rw [Finsupp.mapDomain_zero, add_zero]; rfl
      · intro K hK x hx
        rw [coeff_map] at hK
        exact ⟨⟨x, honly m K (fun h0 => hK (by rw [h0, map_zero])) x hx⟩, Fin.ext rfl⟩
    set f := normalizedDisplacement Ψ' (tb (Fin.last j)) (i lam) with hf_def
    have hil : i lam ≠ 0 := by
      rw [← norm_ne_zero_iff, hi, norm_ne_zero_iff]; exact hlam
    have hcΨ : ∀ h, constantCoeff (Ψ' h) = i (η h) := fun h => hΨ'.const h
    have hf0 : constantCoeff f = 0 := by
      simp only [hf_def, normalizedDisplacement, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hcΨ, sub_self,
        mul_zero]
    have hΨs : Ψ' (tb (Fin.last j)) = C (i (η (tb (Fin.last j)))) + C (i lam) * f := by
      rw [hf_def, normalizedDisplacement, hcΨ, ← smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hil, one_smul]; ring
    have hfI : CoeffNormLeOne f := hdisp Q i hi σ' Ψ' hΨ'
    have hiU0 : ∀ l, constantCoeff (map (i : P →+* Q) (U l)) = 0 := by
      intro l; rw [constantCoeff_map]; rw [show constantCoeff (U l) = 0 from (hU l).2, map_zero]
    set cU : Fin (j + 1) → MvPowerSeries σ' Q :=
      fun l => subst (fun _ : Unit => f) (map (i : P →+* Q) (U l)) with hcU_def
    have hc0 : ∀ l, constantCoeff (cU l) = 0 := by
      intro l; rw [hcU_def]; dsimp only; rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun _ => hf0), hiU0]
    have hb0 : ∀ l, constantCoeff (subst a (map (i : P →+* Q) (w l))) = 0 := by
      intro l; rw [constantCoeff_subst_of_constantCoeff_eq_zero ha0, hiw0]
    have hΨm : ∀ m, Ψ' (tb m) = C (i (η (tb m))) +
        if m = Fin.last j then C (i lam) * f else 0 := by
      intro m
      split_ifs with hm
      · subst hm; rw [hΨs]
      · rw [add_zero]
        obtain ⟨m', rfl⟩ := Fin.exists_castSucc_eq.2 hm
        have hmem : tb m'.castSucc ∈ B := by
          rw [hB]; exact IntermediateField.subset_adjoin _ _ ⟨m', rfl⟩
        rw [hΨ'.cst _ hmem]; rfl
    have hcUm : ∀ m, subst cU (map (i : P →+* Q) (β' m)) = C (i (η (tb m))) +
        if m = Fin.last j then C (i lam) * f else 0 := by
      intro m
      rw [hcU_def, ← subst_subst_of_constantCoeff_eq_zero hiU0 (fun _ => hf0), ← map_subst (hasSubst_of_constantCoeff_eq_zero fun l => (hU l).2), hline m, hcc m,
        map_add, powerSeries_C_eq_mvPowerSeries_C, map_C, subst_add_of_constantCoeff_eq_zero (fun _ => hf0), subst_C]
      congr 1
      split_ifs
      · rw [map_mul, powerSeries_C_eq_mvPowerSeries_C, powerSeries_X_eq_mvPowerSeries_X, map_C, map_X, subst_mul_of_constantCoeff_eq_zero (fun _ => hf0), subst_C,
          subst_X (hasSubst_of_constantCoeff_eq_zero fun _ => hf0)]
        rfl
      · rw [map_zero, ← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero fun _ => hf0), map_zero]
    have hbc : (fun l => subst a (map (i : P →+* Q) (w l))) = cU := by
      refine eq_of_subst_eq_of_det_ne_zero (fun m => map (i : P →+* Q) (β' m) - C (i (constantCoeff (β' m))))
        (fun m => by rw [map_sub, constantCoeff_map, constantCoeff_C]; exact sub_self _) ?_ hb0 hc0 ?_
      · have e : (Matrix.of fun m l => coeff (Finsupp.single l 1)
            (map (i : P →+* Q) (β' m) - C (i (constantCoeff (β' m))))) =
            (i : P →+* Q).mapMatrix (Matrix.of fun m l => coeff (Finsupp.single l 1) (β' m)) := by
          ext m l
          simp [coeff_map, coeff_C, Finsupp.single_ne_zero]
        rw [e, ← RingHom.map_det, ← norm_ne_zero_iff]
        show ‖i _‖ ≠ 0
        rw [hi, norm_ne_zero_iff]; exact hjac
      · intro m
        rw [subst_sub_of_constantCoeff_eq_zero hb0, subst_sub_of_constantCoeff_eq_zero hc0, subst_C, subst_C, ← hΨa, hΨm, hcUm]
    obtain ⟨θ, hθI, hθ0, -, hθu⟩ := huniv Q (i : P →+* Q) hi σ' a f (fun m => ⟨haI m, ha0 m⟩) hfI hf0
      (fun m => by rw [congrFun hbc m]; rfl)
    set τ : Fin (n - j) → MvPowerSeries σ' Q :=
      fun l => if h : (l : ℕ) = 0 then θ else τ0 ⟨j + l, by omega⟩ with hτ_def
    have hτc : ∀ l, constantCoeff (τ l) = 0 := by
      intro l; rw [hτ_def]; dsimp only; split_ifs
      · exact hθ0
      · exact (hτ0 _).2
    refine ⟨τ, fun l => ?_, fun h => ?_⟩
    · rw [hτ_def]; dsimp only; split_ifs
      · exact ⟨hθI, hθ0⟩
      · exact hτ0 _
    have hir0 : ∀ m, constantCoeff (map (i : P →+* Q) (leafSubst hj u m)) = 0 := by
      intro m; rw [constantCoeff_map, constantCoeff_leafSubst hj hu, map_zero]
    rw [hΨτ, leafFiberAlgHom_apply, map_subst (hasSubst_of_constantCoeff_eq_zero (constantCoeff_leafSubst hj hu)), subst_subst_of_constantCoeff_eq_zero hir0 hτc]
    congr 1
    funext m
    unfold leafSubst
    split_ifs with hm
    · unfold toMvPowerSeriesAt
      rw [map_subst (hasSubst_of_constantCoeff_eq_zero fun _ => constantCoeff_X _),
        subst_subst_of_constantCoeff_eq_zero (fun _ => by rw [constantCoeff_map, constantCoeff_X, map_zero]) hτc]
      simp only [map_X, subst_X (hasSubst_of_constantCoeff_eq_zero hτc)]
      have hz : τ (leafCoord hj) = θ := by rw [hτ_def]; exact dif_pos rfl
      rw [hz]
      have := hθu ⟨m, hm⟩
      rw [powerSeries_subst_eq_subst] at this
      exact this
    · rw [map_X, subst_X (hasSubst_of_constantCoeff_eq_zero hτc), hτ_def]
      dsimp only
      rw [dif_neg (show ¬ ((m : ℕ) - j = 0) by omega)]
      congr 1; apply Fin.ext; show (m : ℕ) = j + ((m : ℕ) - j); omega

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

end LeafFiberSystem

section SeparatingBasis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems IntermediateField

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {n j : ℕ}

lemma isRelativePBasis_baseSubfield (hj : j + 1 ≤ n) (t : Fin n → K) (ht : IsSeparatingBasis k t) :
    IsRelativePBasis (DeckTransformations.baseSubfield k t j) (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := by
  let g : Fin j ⊕ Fin (n - j) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have ht' : IsPBasis t := ht
  refine ⟨j, fun m : Fin j => t (Fin.castLE (by omega) m), ?_, ?_⟩
  · unfold DeckTransformations.baseSubfield; congr 1
    ext x; constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm⟩, congrArg t (Fin.ext rfl)⟩
    · rintro ⟨m, rfl⟩; exact ⟨Fin.castLE (by omega) m, by simp, rfl⟩
  · have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv g ht'
    convert this using 1
    funext x; rcases x with m | l
    · show t _ = t _; congr 1
    · show t _ = t _; congr 1

lemma isRelativePBasis_separatingBasis [PerfectField k] (hj : j + 1 ≤ n) (t : Fin n → K) (M : IntermediateField k K)
    (hb : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1), t m.1 ∈ M) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M) (tb : Fin (j + 1) → M)
    (htb : ∀ m, (tb m : K) = t (Fin.castLE hj m))
    (h : IsRelativePBasis (⊥ : IntermediateField k M) (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) => (⟨t m.1, hb m⟩ : M)) yv)) :
    IsRelativePBasis (adjoin k (Set.range fun m : Fin j => tb m.castSucc)) (separatingBasis hj (tb (Fin.last j)) yv) := by
  classical
  have hpb := Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isPBasis_of_isRelativePBasis_bot h
  let g : Fin j ⊕ Fin (n - j) → Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) :=
    Sum.elim (fun m => Sum.inl ⟨Fin.castLE hj m.castSucc, by simp⟩)
      (fun l => if hl : (l : ℕ) = 0 then Sum.inl ⟨Fin.castLE hj (Fin.last j), by simp⟩
        else Sum.inr ⟨⟨j + l, by omega⟩, by simp; omega⟩)
  have hinj : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at hab
    · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
      congr 1; apply Fin.ext; have := congrArg Fin.val hab; simpa using this
    · split_ifs at hab with hb0
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
        exfalso; have := congrArg Fin.val hab; simp at this; omega
    · split_ifs at hab with ha0
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
        exfalso; have := congrArg Fin.val hab; simp at this; omega
    · split_ifs at hab with ha0 hb0 hb0
      · congr 1; apply Fin.ext; omega
      · simp only [Sum.inr.injEq, Subtype.mk.injEq] at hab
        congr 1; apply Fin.ext; have := congrArg Fin.val hab; simp at this; omega
  have hsurj : Function.Surjective g := by
    rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · simp at hm
      by_cases hmj : (m : ℕ) < j
      · refine ⟨Sum.inl ⟨m, hmj⟩, ?_⟩
        simp only [g, Sum.elim_inl, Sum.inl.injEq, Subtype.mk.injEq]; apply Fin.ext; simp
      · refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
        simp only [g, Sum.elim_inr]
        split_ifs with h0
        · simp only [Sum.inl.injEq, Subtype.mk.injEq]; apply Fin.ext; simp; omega
        · exact absurd trivial h0
    · simp at hm
      refine ⟨Sum.inr ⟨m - j, by omega⟩, ?_⟩
      simp only [g, Sum.elim_inr]
      split_ifs with h0
      · exfalso; omega
      · simp only [Sum.inr.injEq, Subtype.mk.injEq]; apply Fin.ext; simp; omega
  have e : Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) => (⟨t m.1, hb m⟩ : M)) yv ∘ g =
      Sum.elim (fun m : Fin j => tb m.castSucc) (separatingBasis hj (tb (Fin.last j)) yv) := by
    funext x
    rcases x with m | l
    · simp only [g, Function.comp, Sum.elim_inl]; apply Subtype.ext; rw [htb]
    · simp only [g, Function.comp, Sum.elim_inr, separatingBasis]
      split_ifs with hl
      · simp only [Sum.elim_inl]; apply Subtype.ext; rw [htb]
      · rfl
  refine ⟨j, fun m => tb m.castSucc, rfl, ?_⟩
  have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv (Equiv.ofBijective g ⟨hinj, hsurj⟩) hpb
  rw [← e]; exact this

lemma map_adjoin_eq_baseSubfield (hj : j + 1 ≤ n) (t : Fin n → K) (M : IntermediateField k K) (tb : Fin (j + 1) → M)
    (htb : ∀ m, (tb m : K) = t (Fin.castLE hj m)) :
    (adjoin k (Set.range fun m : Fin j => tb m.castSucc)).map M.val = DeckTransformations.baseSubfield k t j := by
  rw [adjoin_map]; unfold DeckTransformations.baseSubfield; congr 1
  ext x; constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨Fin.castLE hj m.castSucc, by simp, ?_⟩
    simp [htb]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨tb (Fin.castSucc ⟨m.1, hm⟩), ⟨⟨m.1, hm⟩, rfl⟩, ?_⟩
    show ((tb _ : M) : K) = _
    rw [htb]; rfl

lemma comap_baseSubfield (hj : j + 1 ≤ n) (t : Fin n → K) (M : IntermediateField k K) (tb : Fin (j + 1) → M)
    (htb : ∀ m, (tb m : K) = t (Fin.castLE hj m)) :
    (DeckTransformations.baseSubfield k t j).comap M.val = adjoin k (Set.range fun m : Fin j => tb m.castSucc) := by
  rw [← map_adjoin_eq_baseSubfield hj t M tb htb, comap_map]

end

lemma constantCoeff_jacobian {P : Type u} [NormedField P] {d : ℕ} (β : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries d P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  show ((((0 : Fin d →₀ ℕ) b + 1 : ℕ)) : P) * coeff (0 + Finsupp.single b 1) (β a) = _
  simp

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

end SeparatingBasis

end SeparatingBasis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

section
variable {k : Type u} [Field k]

lemma coeffNormLeOne_normalizedDisplacement_slope {p : ℕ} (hCL : ContractionDisplacementIntegral k p) (hBE : ExistsBigIsometricExtension k) {K P : Type u} [Field K] [Algebra k K]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] (v : Valuation K NNReal) (η : K →ₐ[k] P) (n : ℕ)
    (G : GroundField p K v) (t : Fin n → K) (s e' j : ℕ) (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g)
    (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j) (Y : DescentLevel p η t (j + 1) hj .flat) (hsF : Y.sF = s) (heF : Y.eF = e')
    (hkap : Y.T.an.kap = G.kap) (W : LineFlow Y) (sM : Y.S.M) (hsM : (sM : K) = lastCoord t hj)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hi : IsIsometric i)
    (σ' : Type) [Fintype σ'] (Ψ' : Y.S.M →ₐ[k] MvPowerSeries σ' Q)
    (hΨ' : IsContractingPolydisc ((baseSubfield k t j).comap Y.S.M.val) (i.comp (η.comp Y.S.M.val)) Ψ') :
    CoeffNormLeOne (normalizedDisplacement Ψ' sM (i (W.lam : P))) := by
  have hP := Y.T.big
  obtain ⟨Q2, _, _, _, i2, hbig2, hiso2, -⟩ := hBE Q (fun c hc => by
    rw [← i.commutes, hi]; exact hP.triv c hc) 0
  let E : BigIsometricExtension k P := { Q := Q2, big := hbig2, i := i2.comp i, iso := fun x => by simp [hiso2 _, hi _] }
  let Ψ'' : Y.S.M →ₐ[k] MvPowerSeries σ' Q2 := (MvPowerSeries.mapAlgHom (σ := σ') i2).comp Ψ'
  have hΨ''a : ∀ h, Ψ'' h = map (i2 : Q →+* Q2) (Ψ' h) := fun h => rfl
  have hctr : IsContractingPolydisc ((baseSubfield k t j).comap Y.S.M.val) ((E.i.comp η).comp Y.S.M.val) Ψ'' := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΨ''a, constantCoeff_map, hΨ'.const]; rfl
    · rw [hΨ''a, coeff_map]
      show ‖i2 _‖ ≤ ‖i2 (i (η h))‖
      rw [hiso2, hiso2]; exact hΨ'.contr h I
    · rw [hΨ''a, hΨ'.cst b hb, map_C]; rfl
  have := hCL K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W E σ' Ψ'' sM hsM hctr
  have he : normalizedDisplacement Ψ'' sM (E.i (W.lam : P)) = map (i2 : Q →+* Q2) (normalizedDisplacement Ψ' sM (i (W.lam : P))) := by
    simp only [normalizedDisplacement, hΨ''a, smul_eq_C_mul, map_mul, map_sub, map_C, constantCoeff_map, map_inv₀]
    rfl
  rw [he] at this
  exact (coeffNormLeOne_map_iff _ hiso2).1 this

theorem existsGoodFiberSystem [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] (hTowerFiniteOrbits : ExistsTowerFiniteOrbitsOfPos k p)
    (hLE : ExistsUniversalLeafDisc k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatLevelEtaleInjective k p) (hCL : ContractionDisplacementIntegral k p) (hFiberSysExtInsep : RadicialExtensionFibration k p)
    (hSeparatingBasis : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hBE : ExistsBigIsometricExtension k) : ExistsGoodFiberSystem k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W
  classical
  have hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hsepK : IsSeparatingBasis k t := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr
  set S := Y.S with hS
  set M := S.M with hM
  set Φ := S.Φ with hΦ
  obtain ⟨-, hjacβ, hhom⟩ := hBaseMapHomogeneous K P v G η hfr.vff hfr.thick hη hSm n t (j + 1) hj S hP hsepK
  obtain ⟨hjacβ', hinjE⟩ := hFI K P v G η hfr.vff hfr.thick hη hSm n t (j + 1) hj S Y.w Y.β' hP hjacβ Y.st
  let E0 : BigIsometricExtension k P := { Q := P, big := hP, i := AlgHom.id k P, iso := fun _ => rfl }
  have hmid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, map (E0.i : P →+* P) f = f := fun f => by ext I; simp [E0]
  have hinj : ∀ a a' : Fin (j + 1) → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (Y.β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (Y.β' m)) → a = a' := by
    intro a a' ha ha' h
    exact hinjE E0 a a' ha ha' (fun m => by rw [hmid]; exact h m)
  obtain ⟨r, htow⟩ := Y.st.tow
  obtain ⟨T, hTW, hFO⟩ := hTowerFiniteOrbits (j + 1) P (baseMap S hj) Y.β' Y.w r (Nat.succ_pos j) hP htow Y.st.fac hhom hinj
  obtain ⟨hUp, hline⟩ := subst_lineThroughOrigin_of_isFlow Y.β' (Fin.last j) (W.lam : P) W.φ W.flow
  have hlam : (W.lam : P) ≠ 0 := fun h0 => W.lam_mem.2 (Subtype.ext h0)
  obtain ⟨u, A, hleaf⟩ := hLE (j + 1) P T (baseMap S hj) Y.β' (Fin.last j) (W.lam : P)
    (fun m => (subst lineThroughOrigin (W.φ m) : PowerSeries P)) hP hlam (by rw [hTW]; exact Y.st.fac) hjacβ hFO hinj
    hUp hline
  rw [hTW] at hleaf
  obtain ⟨-, yv, hsep0, -⟩ := hSeparatingBasis K n (j + 1) S.a t M S.base_mem hsepK S.pow_mem
  have hSmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp M.val)) :=
    ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (by rintro _ ⟨x, rfl⟩; exact ⟨(x : K), rfl⟩)) hSm.1, hSm.2⟩
  obtain ⟨hvc1, hvc2⟩ := hVC M P n (η.comp M.val) Φ S.vc hSmM
  let eqn : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) :=
    (Equiv.sumCompl (fun m : Fin n => (m : ℕ) < j + 1)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun m => not_lt))
  have hfib0 := hvc1 _ (Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isPBasis_of_isRelativePBasis_bot (isRelativePBasis_comp_equiv ⊥ eqn hsep0))
  obtain ⟨Ψ1, hΨ1, hfib1⟩ := hvc2 (j + 1) _ yv hsep0 fun m => S.base m
  have hdet : (Matrix.of fun a b : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0 := by
    have := hfib1.et
    unfold jacobianAtOrigin at this
    convert this using 2
    ext a b
    show _ = coeff (Finsupp.single b 1) (Ψ1 (yv a))
    rw [hΨ1]
    show _ = coeff (Finsupp.mapDomain Subtype.val (Finsupp.single b 1)) _
    rw [Finsupp.mapDomain_single]; rfl
  let tb : Fin (j + 1) → M := fun m => ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have htb : ∀ m, (tb m : K) = t (Fin.castLE hj m) := fun m => rfl
  set B := (baseSubfield k t j).comap M.val with hBdef
  have hB : B = IntermediateField.adjoin k (Set.range fun m : Fin j => tb m.castSucc) :=
    comap_baseSubfield hj t M tb htb
  have hjac : (Matrix.of fun m l => coeff (Finsupp.single l 1) (Y.β' m)).det ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hjacβ'.1
  obtain ⟨hfibM, hsval⟩ := isFiberSystem_leafFiberAlgHom η Φ S.vc hj tb yv B hB Y.w Y.β'
    (fun m => (subst lineThroughOrigin (W.φ m) : PowerSeries P)) u A (W.lam : P) hlam (fun l => (Y.st.quot.1 l).2)
    (fun m => S.base ⟨Fin.castLE hj m, m.2⟩) (fun m => (Y.st.fac m).2) hUp hline hleaf hjac _ hfib0 hdet
    (fun Q _ _ _ i hi σ' _ Ψ' hΨ' => coeffNormLeOne_normalizedDisplacement_slope hCL hBE v η n G t s e' j hj hη hfr hsj Y hsF heF hkap W (tb (Fin.last j))
      rfl Q i hi σ' Ψ' hΨ')
  have hBmap : B.map M.val = baseSubfield k t j := by rw [hB, map_adjoin_eq_baseSubfield hj t M tb htb]
  have hrelM : IsRelativePBasis B (separatingBasis hj (tb (Fin.last j)) yv) := by
    rw [hB]; exact isRelativePBasis_separatingBasis hj t M S.base_mem yv tb htb hsep0
  have hrel' : IsRelativePBasis (baseSubfield k t j) (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := isRelativePBasis_baseSubfield hj t hsepK
  obtain ⟨Ψ', c, hfib', hrad, hcomp, -⟩ := hFiberSysExtInsep M K P M.val (n - j) S.a B (separatingBasis hj (tb (Fin.last j)) yv)
    (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) η _ hP (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hfr)
    (fun g => by rw [IntermediateField.fieldRange_val]; exact S.pow_mem g) hrelM (hBmap ▸ hrel') hfibM hSm
  rw [hBmap] at hfib'
  refine ⟨_, Ψ', hrel', hfib', ?_⟩
  obtain ⟨hcI, hcw⟩ := hrad.1
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hcI m).2
  have hAI : CoeffNormLeOne A := hleaf.2.1
  have hA0 : PowerSeries.constantCoeff A = 0 := hleaf.2.2.1
  obtain ⟨n0, hn0⟩ := hleaf.2.2.2.1
  set E := toMvPowerSeriesAt (leafCoord hj) A with hE
  have hCoeffsNormLeOneE : CoeffNormLeOne E := coeffNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffNormLeOne_X _) hAI
  have hE0 : constantCoeff E = 0 := constantCoeff_toMvPowerSeriesAt_eq_zero _ hA0
  have hs : Ψ' (lastCoord t hj) = C (η (lastCoord t hj)) + C (W.lam : P) * subst c E := by
    rw [show lastCoord t hj = M.val (tb (Fin.last j)) from rfl, hcomp, hsval, subst_add_of_constantCoeff_eq_zero hc0, subst_mul_of_constantCoeff_eq_zero hc0,
      subst_C, subst_C]; rfl
  have hdisp : normalizedDisplacement Ψ' (lastCoord t hj) (W.lam : P) = subst c E := by
    rw [normalizedDisplacement, hfib'.ctr.const, hs, add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hlam, map_one, one_mul]
  rw [hdisp]
  obtain ⟨I', hI'⟩ := hcw E ⟨1, hCoeffsNormLeOneE⟩ (Finsupp.single (leafCoord hj) n0)
  have hco : coeff (Finsupp.single (leafCoord hj) n0) E = PowerSeries.coeff n0 A := by
    rw [hE, toMvPowerSeriesAt, ← powerSeries_subst_eq_subst, PowerSeries.coeff_subst_single]; simp
  rw [hco, hn0] at hI'
  exact ⟨I', le_antisymm (coeffNormLeOne_subst hc0 (fun m => (hcI m).1) hCoeffsNormLeOneE I') hI'⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows
