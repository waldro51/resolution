module

public import Desingularization.LogResolution.OrthonormalFrames.TaylorCoeffField
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinates
public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
public import Desingularization.LogResolution.IsometricExtensions.FreeAutGroupOfFinite
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesByKind

@[expose] public section

section RelationCoeffRigidity

section ExactBasisIndex

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
open Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma exists_index_exactBasis_eq (i : Fin Y.T.an.e0) : ∃ m : Fin j, ((Y.T.an.s0 i : Y.T.an.kst) : K) = t (Fin.castLE hj m) := by
  obtain ⟨i', hi'⟩ := Y.T.s0_mem i
  exact ⟨Fin.cast Y.l_eq i', by rw [hi', Y.tb_eq]⟩

noncomputable def exactBasisIndex (i : Fin Y.T.an.e0) : Fin j := (exists_index_exactBasis_eq Y i).choose

lemma exactBasisIndex_spec (i : Fin Y.T.an.e0) : ((Y.T.an.s0 i : Y.T.an.kst) : K) = t (Fin.castLE hj (exactBasisIndex Y i)) :=
  (exists_index_exactBasis_eq Y i).choose_spec

noncomputable def anchorAtGenericPoint (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GenericAnchor (p := p) G β where
  kst := Y.T.an.kst
  e0 := Y.T.an.e0
  e'' := Y.T.an.e''
  s0 := Y.T.an.s0
  ss := Y.T.an.ss
  pb := Y.T.an.pbst
  al := (compTaylorHom Y G).comp Y.T.an.al
  al_le c := by rw [RingHom.comp_apply, norm_compTaylorHom]; exact Y.T.an.al_le c
  io := exactBasisIndex Y
  al_s0 i := by
    rw [RingHom.comp_apply]
    refine compTaylorHom_eq_embedding_of_eq_map_generator Y G h6 β hβ (exactBasisIndex Y i) _ ?_
    rw [Y.T.an.al_s0 i, exactBasisIndex_spec Y i]
    rfl
  ρ := Y.T.an.ρ
  ρ_lt := Y.T.an.ρ_lt

variable (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
  (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m)

theorem isLinkedOnGround_of_isAnchorLinked (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) {H : Type u} [NormedField H] (T₁ T₂ : G.E →+* H)
    (hL : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsAnchorLinked (anchorAtGenericPoint Y G h6 β hβ) T₁ T₂) :
    Δ.Fr.IsLinkedOnGround (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) := by
  obtain ⟨h1, r, hr, h2⟩ := hL
  refine ⟨fun i => ?_, r, hr, fun c => ?_⟩
  · have hs : Δ.Fr.s0 i = Y.T.an.s0 (Fin.cast Δ.e0_eq i) := by
      simpa using Δ.s0_eq (Fin.cast Δ.e0_eq i)
    simp only [RingHom.comp_apply]
    rw [hs, Δ.al_eq]
    exact h1 (Fin.cast Δ.e0_eq i)
  · simp only [RingHom.comp_apply]
    rw [Δ.al_eq, norm_sub_rev]
    exact h2 c

theorem distBoundImprovesOfLinked_of_imageFlagMatrixStable (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (hwin : ImageFlagMatrixStable Y G β F Δ (Fin.elim0 : Fin 0 → Y.T.K')) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DistBoundImprovesOfLinked G β (anchorAtGenericPoint Y G h6 β hβ) (flagMatrixImage Y G F) (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) := by
  obtain ⟨a, C₀, t₀, hC, ht, hw⟩ := hwin
  exact ⟨a, C₀, t₀, hC, ht, fun H _ _ _ T₁ T₂ μ hag hL hb hμ hrep c hc hdl =>
    hw H T₁ T₂ μ hag (isLinkedOnGround_of_isAnchorLinked Y G h6 β hβ F Δ T₁ T₂ hL) hb hμ hrep c hc hdl⟩

lemma dependentCoeff_eq_of_imageAppend_eq (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) {H : Type u} [NormedField H] (T₁ T₂ : G.E →+* H)
    (hb : ∀ s, T₁ (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K') s) =
      T₂ (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K') s)) :
    ∀ r l, (T₁.comp (compTaylorHom Y G)) (Δ.Fr.a r l) = (T₂.comp (compTaylorHom Y G)) (Δ.Fr.a r l) := fun r l => by
  have h := hb (Fin.castAdd 0 (finProdFinEquiv (r, l)))
  simp only [imageAppend, Fin.append_left, dependentCoeffList, Equiv.symm_apply_apply] at h
  simpa only [RingHom.comp_apply] using h

theorem movingBasisDisplacementLe_of_rowIdentity (hEx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.AnchorDistLEOfRowIdentity.{u} p) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K') (hze : ∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ)
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
        Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.MovingBasisDisplacementLe G β (anchorAtGenericPoint Y G h6 β hβ) (flagMatrixImage Y G F) (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) := by
  intro H _ _ _ T₁ T₂ c hag hb hdl (b' : Fin Y.T.an.e'')
  have hN : ∀ a l, ‖(Δ.Fr.M.map (T₁.comp (compTaylorHom Y G)) * (Δ.Fr.M.map (T₂.comp (compTaylorHom Y G)))⁻¹) a l‖ ≤ c :=
    fun a l => by
      rw [frameMatrix_map_eq_flagMatrixImage_map, frameMatrix_map_eq_flagMatrixImage_map, submatrix_mul_inv_submatrix]
      simp only [Matrix.submatrix_apply]
      exact (hdl.2 _ _).2
  have h := hEx Y.T.K' Y.T.an.kst (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.groundFrameToFrameData Δ.Fr) H (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) c ze
    (fun x => ((hag.1 _).1).trans (norm_compTaylorHom Y G x)) (fun x => ((hag.1 _).2).trans (norm_compTaylorHom Y G x))
    (dependentCoeff_eq_of_imageAppend_eq Y G F Δ T₁ T₂ hb) hdl.1 hN hze hrow (Fin.cast Δ.e''_eq.symm b')
  have h' : ‖(T₂.comp (compTaylorHom Y G)) (Δ.Fr.al (Δ.Fr.ss (Fin.cast Δ.e''_eq.symm b'))) -
      (T₁.comp (compTaylorHom Y G)) (Δ.Fr.al (Δ.Fr.ss (Fin.cast Δ.e''_eq.symm b')))‖ ≤ Δ.Fr.ρ * c := h
  rw [Δ.ss_eq, Δ.al_eq, Δ.rho_eq, norm_sub_rev] at h'
  exact h'

theorem isFramed_flagMatrixImage (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsFramed G (flagMatrixImage Y G F) := by
  refine ⟨fun a l hal => ?_, fun a => ?_⟩
  · simp only [flagMatrixImage, Matrix.of_apply]
    have : (⟨F.A a l, F.A_mem a l⟩ : Y.T.K') = 0 := Subtype.ext (F.tri a l hal)
    rw [this, map_zero]
  · refine ⟨F.A a a, (F.diag a).2, ?_⟩
    simp only [flagMatrixImage, Matrix.of_apply]
    exact compTaylorHom_of_mem_perfectSubfield Y G h4 _ (F.diag a).1

end
end Desingularization.LogResolution.DeckTransformations.FrameMatrixStability

end ExactBasisIndex

section RelationCoeffRigidity

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
open Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

theorem eq_zero_of_sum_mul_generators_eq_zero {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (c : Fin F.M → T.K')
    (h0 : ∑ l, (c l : P) * η (F.h l) = 0) : c = 0 := by
  classical
  let A' : Matrix (Fin F.M) (Fin F.M) T.K' := Matrix.of fun a l => ⟨F.A a l, F.A_mem a l⟩
  have hdet : A'.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular A' (fun a l hal => Subtype.ext (F.tri a l (OrderDual.toDual_lt_toDual.1 hal)))]
    refine Finset.prod_ne_zero_iff.2 fun a _ h => (F.diag a).2 ?_
    exact congrArg Subtype.val h
  have hu : IsUnit A'.det := isUnit_iff_ne_zero.2 hdet
  let d : Fin F.M → T.K' := Matrix.vecMul c A'⁻¹
  have hdA : Matrix.vecMul d A' = c := by
    simp only [d, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hsum : ∑ b, (d b : P) * F.x b = 0 := by
    have h1 : ∑ b, (d b : P) * F.x b = ∑ l, ((Matrix.vecMul d A' l : T.K') : P) * η (F.h l) := by
      simp only [F.x_eq, Finset.mul_sum, Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [A', Matrix.of_apply]
      ring
    rw [h1, hdA, h0]
  have hd0 : d = 0 := funext fun a => by
    have h2 := F.orth (fun b => (d b : P)) (fun b => (d b).2) a
    rw [hsum, norm_zero] at h2
    exact Subtype.ext (by simpa using norm_le_zero_iff.1 h2)
  rw [← hdA, hd0, Matrix.zero_vecMul]

theorem relationCoeff_zero_eq_of_dependentGenerator_eq {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (r : Fin F.M1) (i : Fin T.l) (hr : F.h1 r = T.tb i)
    (h0 : 0 < F.M) : F.a r ⟨0, h0⟩ = η (T.tb i) := by
  classical
  obtain ⟨a₀, ha₀, h1⟩ := F.one
  have ha₀' : a₀ = ⟨0, h0⟩ := Fin.ext ha₀
  subst ha₀'
  have htb : η (T.tb i) ∈ T.K' :=
    T.B₀_le _ (by rw [T.B0_eq]; exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  let c : Fin F.M → T.K' := fun l =>
    ⟨F.a r l, F.a_mem r l⟩ - if l = ⟨0, h0⟩ then ⟨η (T.tb i), htb⟩ else 0
  have hc : ∑ l, (c l : P) * η (F.h l) = 0 := by
    have e1 : ∑ l, (F.a r l) * η (F.h l) = η (T.tb i) := by rw [← F.a_eq r, hr]
    have e2 : ∑ l, ((if l = (⟨0, h0⟩ : Fin F.M) then (⟨η (T.tb i), htb⟩ : T.K') else 0 : T.K') : P) * η (F.h l) =
        η (T.tb i) := by
      rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin F.M)]
      · simp [h1]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [c, Subfield.coe_sub, sub_mul, Finset.sum_sub_distrib, e1]
    rw [e2, sub_self]
  have h3 := congrArg Subtype.val (congrFun (eq_zero_of_sum_mul_generators_eq_zero F c hc) ⟨0, h0⟩)
  simpa [c, sub_eq_zero] using h3
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

theorem dependentCoeff_zero_eq_coordinate (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (i : Fin Δ.Fr.nt) :
    ((Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩ : Y.T.K') : P) =
      η (t (Fin.castLE hj (Fin.cast Y.l_eq (Fin.cast Δ.nt_eq i)))) := by
  have h0 : 0 < F.M := Δ.em ▸ Δ.Fr.m_pos
  have hcast : (Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩ : Fin F.M) = ⟨0, h0⟩ := Fin.ext rfl
  rw [Δ.a_eq, hcast, relationCoeff_zero_eq_of_dependentGenerator_eq F _ (Fin.cast Δ.nt_eq i) (Δ.t_idx i) h0, Y.tb_eq]

variable (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
  (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m)

theorem relationCoeffsRigid_of_relationConclusion (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hRC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusion p Δ.Fr) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsRigid G β (anchorAtGenericPoint Y G h6 β hβ) (flagMatrixImage Y G F) (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) := by
  obtain ⟨R₁, ε₁, hR, hε, hC⟩ := hRC
  refine ⟨R₁, ε₁, hR, hε, fun H _ _ _ T₁ T₂ hag hL hdl hb s => ?_⟩
  have hiso : ∀ y : Y.T.K', ‖(T₁.comp (compTaylorHom Y G)) y‖ = ‖y‖ ∧ ‖(T₂.comp (compTaylorHom Y G)) y‖ = ‖y‖ := fun y =>
    ⟨((hag.1 _).1).trans (norm_compTaylorHom Y G y), ((hag.1 _).2).trans (norm_compTaylorHom Y G y)⟩
  have hrow : ∀ i : Fin Δ.Fr.nt, (T₁.comp (compTaylorHom Y G)) (Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩) =
      (T₂.comp (compTaylorHom Y G)) (Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩) := fun i => by
    simp only [RingHom.comp_apply]
    rw [compTaylorHom_eq_embedding_of_eq_map_generator Y G h6 β hβ _ _ (dependentCoeff_zero_eq_coordinate Y F Δ i)]
    exact hag.2.2 _
  have hN : ∀ a l, ‖(Δ.Fr.M.map (T₁.comp (compTaylorHom Y G)) * (Δ.Fr.M.map (T₂.comp (compTaylorHom Y G)))⁻¹) a l‖ ≤ R₁ :=
    fun a l => by
      rw [frameMatrix_map_eq_flagMatrixImage_map, frameMatrix_map_eq_flagMatrixImage_map, submatrix_mul_inv_submatrix]
      simp only [Matrix.submatrix_apply]
      exact (hdl.2 _ _).2
  have hcl : ∀ r l, ‖(T₁.comp (compTaylorHom Y G)) (Δ.Fr.a r l) - (T₂.comp (compTaylorHom Y G)) (Δ.Fr.a r l)‖ ≤ ε₁ := fun r l => by
    have h := hb (Fin.castAdd 0 (finProdFinEquiv (r, l)))
    simp only [imageAppend, Fin.append_left, dependentCoeffList, Equiv.symm_apply_apply] at h
    simpa only [RingHom.comp_apply] using h
  have key : ∀ r l, (T₁.comp (compTaylorHom Y G)) (Δ.Fr.a r l) = (T₂.comp (compTaylorHom Y G)) (Δ.Fr.a r l) :=
    hC H (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) hiso hrow (isLinkedOnGround_of_isAnchorLinked Y G h6 β hβ F Δ T₁ T₂ hL) hN hcl
  refine Fin.addCases (fun s => ?_) (fun s => s.elim0) s
  obtain ⟨⟨r, l⟩, rfl⟩ := finProdFinEquiv.surjective s
  simp only [imageAppend, Fin.append_left, dependentCoeffList, Equiv.symm_apply_apply]
  simpa only [RingHom.comp_apply] using key r l

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

theorem separatedAt_flagMatrixImage_of_eq_zero [CharP k p] [Fact p.Prime] (hBE : ExistsBigIsometricExtension.{u} k) (hUE : IsometryExtends.{u})
    (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h5 : ∀ (x : Y.T.K') I, coeff I (Y.tay' x) ∈ Y.T.K')
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (hsep : ∀ (E : BigIsometricExtension k P) (e : Fin j → E.Q) (φ : Y.T.K' →+* E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e →
      (∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum e (map (E.i : P →+* E.Q) (Y.tay' x))) →
      (∀ x : Y.T.K', (x : P) ∈ η '' Y.T.B₀ → φ x = E.i x) → (∀ r l, φ ⟨F.a r l, F.a_mem r l⟩ = E.i (F.a r l)) →
      WoundFrames.IsFrameDistLE (F.A.map E.i) (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) 1 → e = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β (flagMatrixImage Y G F) (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) 1 := by
  intro H _ _ _ T₁ T₂ d hd ⟨hag, hdist⟩ hb hdl
  have hc0 : 0 ≤ max d 0 := le_max_right _ _
  have hc1 : max d 0 < 1 := max_lt hd one_pos
  have hdist' : ∀ x, ‖T₂ x - T₁ x‖ ≤ max d 0 * ‖x‖ := fun x =>
    (hdist x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨E, jj, γ, hjj, hγ, hEi, hγι⟩ := exists_bigIsometricExtension_ringEquiv Y G hBE hUE Y.T.big T₁ (fun x => (hag.1 x).1)
  have hγs : ∀ y, ‖γ.symm y‖ = ‖y‖ := fun y => by rw [← hγ (γ.symm y), γ.apply_symm_apply]
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have := charP_coeffField (k := k) Y
  let ι : Y.T.K' →+* E.Q := (E.i : P →+* E.Q).comp Y.T.K'.subtype
  let φ : Y.T.K' →+* E.Q := (γ.symm.toRingHom).comp ((jj : H →+* E.Q).comp (T₂.comp (compTaylorHom Y G)))
  have hι : ∀ x, ι x = γ.symm (jj (T₁ (compTaylorHom Y G x))) := fun x => by
    rw [← hγι x, γ.symm_apply_apply]; rfl
  have hφ : ∀ x, φ x = γ.symm (jj (T₂ (compTaylorHom Y G x))) := fun x => rfl
  have hφι : ∀ x, ‖φ x - ι x‖ ≤ max d 0 * ‖x‖ := fun x => by
    rw [hφ, hι, ← map_sub, hγs, ← map_sub, hjj]
    exact (hdist' _).trans (le_of_eq (by rw [norm_compTaylorHom]; rfl))
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    ((Y.T.opb.2 0 fun _ => ⟨0, (Fact.out : p.Prime).pos⟩).2 i)
  let z : Fin j → E.Q := fun m => φ (Y.T.u m) - ι (Y.T.u m)
  have hz : ∀ m, ‖z m‖ ≤ max d 0 := fun m =>
    (hφι _).trans (mul_le_of_le_one_right hc0 (hu1 m))
  have hTay := isTaylorMap_taylorCoeffFieldHom Y.T.K' Y.tay' h5 Y.T.u Y.tay'_c Y.tay'_u Y.tay'_le
  obtain ⟨φ', hφ'u, hφ'd, hφ'sum⟩ := (ringHomUniqueAndDisplaced (p := p) Y.T.K' (Fin j) Y.T.u Y.T.opb E.Q ι
    (fun x => le_of_eq (E.iso _))).2 inferInstance _ hTay z (max d 0) hc0 hc1 hz
  have hφeq : φ' = φ := (ringHomUniqueAndDisplaced (p := p) Y.T.K' (Fin j) Y.T.u Y.T.opb E.Q φ
    (fun x => le_of_eq (by rw [hφ, hγs, hjj, (hag.1 _).2, norm_compTaylorHom]; rfl))).1 φ' (max d 0) hc1
    (fun x => by
      have h1 := hφ'd x
      have h2 := hφι x
      have : φ' x - φ x = (φ' x - ι x) - (φ x - ι x) := by ring
      rw [this]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2)))
    (fun m => by rw [hφ'u]; simp [z])
  have hev : ∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (Y.tay' x)) := fun x => by
    rw [← hφeq]; unfold Desingularization.NonarchimedeanAnalysis.evalTsum; rw [← (hφ'sum x).tsum_eq]
    congr 1
  have hφE : ∀ x, T₁ (compTaylorHom Y G x) = T₂ (compTaylorHom Y G x) → φ x = E.i x := fun x h => by
    rw [hφ, ← h, ← hγι, γ.symm_apply_apply]
  let ρ : H →+* E.Q := (γ.symm.toRingHom).comp (jj : H →+* E.Q)
  have hρ : ∀ y, ‖ρ y‖ = ‖y‖ := fun y => by
    show ‖γ.symm (jj y)‖ = _; rw [hγs, hjj]
  have hA : F.A.map E.i = ((flagMatrixImage Y G F).map T₁).map ρ := by
    ext a l
    simp only [Matrix.map_apply, flagMatrixImage, Matrix.of_apply]
    exact hι ⟨F.A a l, F.A_mem a l⟩
  have hB : (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) = ((flagMatrixImage Y G F).map T₂).map ρ := by
    ext a l; rfl
  have hz0 := hsep E z φ (fun m => (hz m).trans_lt hc1) hev
    (by
      rintro x ⟨h, hh, hx⟩
      obtain ⟨hx', h'⟩ := (mem_eqLocusSubfield_iff Y G T₁ T₂ _).1 (map_mem_eqLocusSubfield_of_mem_baseField Y G h4 h6 β hβ T₁ T₂ hag.2.1 hag.2.2 h hh)
      have hxe : (⟨η h, hx'⟩ : Y.T.K') = x := Subtype.ext hx
      rw [hxe] at h'
      exact hφE x h')
    (fun r l => by
      have hx : (⟨F.a r l, F.a_mem r l⟩ : Y.T.K') =
          Δ.Fr.a (Fin.cast Δ.M1_eq.symm r) (Fin.cast Δ.em.symm l) :=
        Subtype.ext (by rw [Δ.a_eq]; simp)
      have h := hb (Fin.castAdd 0 (finProdFinEquiv (Fin.cast Δ.M1_eq.symm r, Fin.cast Δ.em.symm l)))
      simp only [imageAppend, Fin.append_left, dependentCoeffList, Equiv.symm_apply_apply] at h
      exact hφE ⟨F.a r l, F.a_mem r l⟩ (by rw [hx]; exact h))
    (by
      rw [hA, hB]
      intro a l
      rw [matrix_map_mul_map_inv, matrix_map_mul_map_inv, Matrix.map_apply, Matrix.map_apply, hρ, hρ]
      exact ⟨(hdl.2 a l).2, (hdl.2 a l).1⟩)
  have hTu : ∀ m, T₂ (G.ψ (G.u m)) = T₁ (G.ψ (G.u m)) := fun m => by
    have h1 : z m = 0 := congrFun hz0 m
    have h2 : φ (Y.T.u m) = ι (Y.T.u m) := sub_eq_zero.1 h1
    rw [hφ, hι] at h2
    have h3 := jj.injective (γ.symm.injective h2)
    rw [compTaylorHom_baseCoords, map_add, map_add, hag.2.1] at h3
    exact add_left_cancel h3
  have := charP_gaussField (k := k) G
  exact ((ringHomUniqueAndDisplaced (p := p) G.E (Fin j) (fun m => G.ψ (G.u m)) G.opb H T₁
    (fun x => (hag.1 x).1.le)).1 T₂ (max d 0) hc1 hdist' hTu).symm

end
end Desingularization.LogResolution.DeckTransformations.FrameMatrixStability

end RelationCoeffRigidity

end RelationCoeffRigidity

section LargeValuedField

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma charP_of_algebra [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

lemma isMaximalValuedField_of_isLargeValuedField (h : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : IsMaximalValuedField P := ⟨h.ac, h.sph, h.onto⟩

theorem setOf_sameBetaValues_finite [CharP k p] (hT : TowerProperties.{u} p) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p ι t j) (hj : j ≤ n)
    {κ : QuotientKind} {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hst : IsQuotientCoordinates S hj κ w β') (hF : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β').Finite) :
    {a | SameBetaValues S hj 0 a}.Finite := by
  have : CharP P p := charP_of_algebra (k := k)
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hb.sph
  obtain ⟨r, htow⟩ := hst.tow
  have hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hst.quot.1
  have hT' := ((hT j P (isMaximalValuedField_of_isLargeValuedField hb) r w htow).2.2.2 P (RingHom.id P) (fun x => rfl)).2.1
  have hsub : {a | SameBetaValues S hj 0 a} ⊆ ⋃ z ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β',
      {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (RingHom.id P) (w m)) = (z : Fin j → P) m} := by
    intro a ha
    obtain ⟨-, ha1, ha2⟩ := ha
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine ⟨mapPoint w a, ⟨inOpenUnitPolydisc_mapPoint (ArtinSchreierTowerFiber.isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs hw) ha1, fun m => ?_⟩, ha1, fun m => by simp [mapPoint]⟩
    have h1 := ha2 m
    rw [(hst.fac m).2, ArtinSchreierTowerFiber.evalTsum_subst hw inOpenUnitPolydisc_zero (hst.fac m).1,
      ArtinSchreierTowerFiber.evalTsum_subst hw ha1 (hst.fac m).1, ArtinSchreierTowerFiber.mapPoint_zero hw, evalTsum_zero] at h1
    exact h1.symm
  refine Set.Finite.subset (Set.Finite.biUnion hF fun z _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (hT' z)

end
end Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

end LargeValuedField

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
open Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

theorem sphericallyComplete_top {E : Type u} [NormedField E] (h : Desingularization.AbsorbingWords.SphericallyComplete E) :
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) := by
  intro S hS hP
  obtain ⟨c, hc⟩ := h ((fun a : (⊤ : Subfield E) × ℝ => ((a.1 : E), a.2)) '' S) (hS.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hP a ha b hb
    exact ⟨(w : E), by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw1,
      by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw2⟩)
  refine ⟨⟨c, Subfield.mem_top c⟩, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc ((a.1 : E), a.2) ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this

theorem of_perfectBaseField_of_taylorMapsCompatible {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorMapsCompatible : TaylorMapsCompatible k p .inv) (hIsHomogeneousPolydisc : IsHomogeneousPolydisc k p .inv) (hSK : TaylorPointFixingFrameIsOrigin k p) (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p)
    (hLR : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.SeparatedOfSeparatedAtOne k p) (hFH : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsFiniteFiberOfSeparated k p) (hW : FrameMatrixStableOfWound.{u} p)
    (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p) (hRC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusionAtLevelsOfKind p k .inv)
    (hZ : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsSmallFrameCoordsAtLevelsOfKind p k .inv) (hEx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.AnchorDistLEOfRowIdentity.{u} p)
    (hT : FiberSystems.TowerProperties.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension.{u} k) : FinitePairsOfWound k p := by
  intro K P _ _ _ _ _ v G₀ η n t s e' j hj hv hFr hsj Y hs he hk _hD F Δ hΔ
  obtain ⟨-, -, -, h4, h5, h6⟩ := hTaylorMapsCompatible K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk
  obtain ⟨G⟩ := hGaussField j P Y.T.big
  obtain ⟨β, hβ, hHomogeneousPolydisc⟩ := hIsHomogeneousPolydisc K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk G
  have := charP_coeffField (k := k) Y
  have : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have hON' : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : Y.T.K' →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → Δ.Fr.PreservesResidueOrthonormality T := fun H _ _ _ T hT =>
    hON Y.T.K' Y.T.an.kst Δ.Fr (sphericallyComplete_top Y.T.sph) H T hT
  have hS1 := separatedAt_flagMatrixImage_of_eq_zero Y G hBE hUE h4 h5 h6 β hβ F Δ
    (hSK K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk F Δ)
  have hFm := isFramed_flagMatrixImage Y G h4 F
  have hWin := distBoundImprovesOfLinked_of_imageFlagMatrixStable Y G h6 β hβ F Δ (imageFlagMatrixStable_of_isWound Y G hW h4 β F Δ hΔ hON' (Fin.elim0 : Fin 0 → Y.T.K'))
  have hRel := relationCoeffsRigid_of_relationConclusion Y G h6 β hβ F Δ (hRC K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk F Δ)
  obtain ⟨ze, hze, hrow⟩ := hZ K P v G₀ η n t s e' j hj hv hFr hsj Y hs he hk F Δ
  have hExc := movingBasisDisplacementLe_of_rowIdentity Y G h6 β hβ hEx F Δ ze hze hrow
  obtain ⟨c, hc, hSc⟩ := hLR j P G β hHomogeneousPolydisc (anchorAtGenericPoint Y G h6 β hβ) F.M _ (flagMatrixImage Y G F)
    (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) hFm hWin hRel hS1
  have hFib := hFH j P G β hHomogeneousPolydisc (anchorAtGenericPoint Y G h6 β hβ) F.M _ (flagMatrixImage Y G F)
    (imageAppend Y G (dependentCoeffList Y Δ) (Fin.elim0 : Fin 0 → Y.T.K')) c hFm hWin hRel hExc hc hSc
  have hβ' : (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Y.β' := funext hβ
  rw [hβ'] at hFib
  exact setOf_sameBetaValues_finite hT Y.T.big Y.S hj Y.st hFib

end Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
