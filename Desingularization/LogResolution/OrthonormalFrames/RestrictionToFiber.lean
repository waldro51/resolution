module

public import Desingularization.PowerSeriesOrder.SubstCoeffBounds
public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
public import Desingularization.LogResolution.ContractionFlows.UniversalPolydisc
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisReindex
public import Desingularization.LogResolution.ContractionFlows.JacobianChainRule

@[expose] public section

section SeparatingBasisOfPBasis

universe u
namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

theorem isPBasis_apply_ne_pow {L : Type u} [Field L] (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : ι → L} (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ) (i0 : ι) (u : L) (hu : τ i0 = u ^ p) : False := by
  classical
  have hp1 : 1 < p := hp.out.one_lt
  let one : Fin p := ⟨1, hp1⟩
  let I1 : ι → Fin p := Function.update (fun _ => (⟨0, hp.out.pos⟩ : Fin p)) i0 one
  let I0 : ι → Fin p := fun _ => ⟨0, hp.out.pos⟩
  have hI10 : I1 ≠ I0 := by
    intro h
    have := congrFun h i0
    simp only [I1, I0, Function.update_self, one, Fin.mk.injEq] at this
    exact one_ne_zero this
  have hpM1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I1 = τ i0 := by
    unfold Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial
    rw [Finset.prod_eq_single i0 (fun j _ hj => by simp [I1, Function.update_of_ne hj])
      (fun h => absurd (Finset.mem_univ i0) h)]
    simp [I1, one]
  have hpM0 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I0 = 1 := by
    unfold Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial; simp [I0]
  obtain ⟨a, -, huniq⟩ := hτ (τ i0)
  have h1 := huniq (fun I => if I = I1 then 1 else 0) (by
    beta_reduce
    rw [Finset.sum_eq_single I1 (fun J _ hJ => by simp [hJ, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ I1) h)]
    simp [hpM1])
  have h0 := huniq (fun I => if I = I0 then u else 0) (by
    beta_reduce
    rw [Finset.sum_eq_single I0 (fun J _ hJ => by simp [hJ, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ I0) h)]
    simp [hpM0, hu])
  have := congrFun (h1.trans h0.symm) I1
  simp [hI10] at this

theorem isSeparatingBasis_of_isRelativePBasis_perfectField {k L : Type u} [Field k] [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    [Field L] [Algebra k L] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (x : ι → L) (e : Fin n ≃ ι)
    (h : Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k L) x) : Desingularization.LogResolution.AlgClosedValuedFields.IsSeparatingBasis k (x ∘ e) := by
  classical
  haveI : CharP L p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k L
  obtain ⟨l, tb, htb, hpbf⟩ := h
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (Sum.elim tb x) := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isPBasis_char_of_isPBasis p hpbf
  have hl : l = 0 := by
    by_contra hl0
    let i0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
    have hmem : tb i0 ∈ (⊥ : IntermediateField k L) := by
      rw [htb]; exact IntermediateField.subset_adjoin k _ ⟨i0, rfl⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
    haveI : ExpChar k p := ExpChar.prime hp.out
    haveI : PerfectRing k p := PerfectField.toPerfectRing p
    obtain ⟨d, hd⟩ := surjective_frobenius k p c
    refine isPBasis_apply_ne_pow p hpb (Sum.inl i0) (algebraMap k L d) ?_
    rw [Sum.elim_inl, ← hc, ← hd, frobenius_def, map_pow]
  subst hl
  let σ : Fin n ≃ Fin 0 ⊕ ι := e.trans (Equiv.emptySum (Fin 0) ι).symm
  have hσ : (Sum.elim tb x) ∘ σ = x ∘ e := by
    funext m; simp [σ, Equiv.emptySum]
  have h2 := Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_equiv p (Sum.elim tb x) σ hpb
  rw [hσ] at h2
  show Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (x ∘ e)
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
  rw [Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.ringExpChar_eq_of_charP p L]
  exact h2

end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end SeparatingBasisOfPBasis

section VirtualCoordinateConjugation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {k : Type u} [Field k]

theorem isSeparatingBasis_comp_of_isRelativePBasis [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] {L : Type u} [Field L] [Algebra k L]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (x : ι → L)
    (e : Fin n ≃ ι) (h : IsRelativePBasis (⊥ : IntermediateField k L) x) : IsSeparatingBasis k (x ∘ e) :=
  isSeparatingBasis_of_isRelativePBasis_perfectField p x e h

def finEquivBaseSumVertical (n j : ℕ) : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun m := if h : (m : ℕ) < j then Sum.inl ⟨m, h⟩ else Sum.inr ⟨m, not_lt.1 h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv m := by by_cases h : (m : ℕ) < j <;> simp [h]
  right_inv x := by
    rcases x with ⟨m, h⟩ | ⟨m, h⟩
    · simp [h]
    · simp [not_lt.2 h]

lemma finEquivBaseSumVertical_of_lt {n j : ℕ} (m : Fin n) (h : (m : ℕ) < j) : finEquivBaseSumVertical n j m = Sum.inl ⟨m, h⟩ := by
  simp [finEquivBaseSumVertical, h]

end

section
variable {k : Type u} [Field k] {p : ℕ}
variable {L Q : Type u} [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n : ℕ}

lemma isContractingPolydisc_of_isVirtualCoordinates (η' : L →ₐ[k] Q) (Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hΦ' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ')
    (i : Q →ₐ[k] Q) (η : L →ₐ[k] Q) (hi : ∀ h, i (η h) = η' h) : IsContractingPolydisc ⊥ (i.comp η) Φ' where
  const h := by rw [hΦ'.const, AlgHom.comp_apply, hi]
  contr h I := by rw [AlgHom.comp_apply, hi]; exact hΦ'.contr h I
  cst b hb := by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes,
      MvPowerSeries.algebraMap_apply]

theorem exists_subst_map_eq_both_ways (hVC : VirtualCoordinatesIsFiberSystem k p) (η η' : L →ₐ[k] Q) (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (hΦ' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ') (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) (hgη : ∀ h, g (η h) = η' h)
    (t : Fin n → L) (ht : IsSeparatingBasis k t) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (hsm' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η')) :
    ∃ τ τ₂ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      (∀ m, CoeffNormLeOne (τ₂ m) ∧ constantCoeff (τ₂ m) = 0) ∧
      (∀ h, Φ' h = subst τ (map (g : Q →+* Q) (Φ h))) ∧
      (∀ h, Φ h = subst τ₂ (map (g.symm : Q →+* Q) (Φ' h))) ∧
      jacobianAtOrigin (fun a => Φ (t a)) ≠ 0 ∧ jacobianAtOrigin (fun a => Φ' (t a)) ≠ 0 := by
  have hF := (hVC L Q n η Φ hΦ hsm).1 t ht
  have hF' := (hVC L Q n η' Φ' hΦ' hsm').1 t ht
  have hgs : IsIsometric (g.symm : Q → Q) := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  obtain ⟨τ, hτ, heq⟩ := hF.univ Q g.toAlgHom hg (Fin n) Φ'
    (isContractingPolydisc_of_isVirtualCoordinates η' Φ' hΦ' g.toAlgHom η hgη)
  obtain ⟨τ₂, hτ₂, heq₂⟩ := hF'.univ Q g.symm.toAlgHom hgs (Fin n) Φ
    (isContractingPolydisc_of_isVirtualCoordinates η Φ hΦ g.symm.toAlgHom η' (fun h => by
      simp [← hgη]))
  exact ⟨τ, τ₂, hτ, hτ₂, heq, heq₂, hF.et, hF'.et⟩

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n : ℕ}

noncomputable def linearPart (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : Matrix (Fin n) (Fin n) Q :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)

lemma constantCoeff_jacobian (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = (linearPart τ).det := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearPart]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, Finsupp.coe_zero,
    Pi.zero_apply, zero_add, Nat.cast_one, one_mul]

lemma linearPart_subst (τ A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hA : ∀ i, constantCoeff (A i) = 0) :
    linearPart (fun a => subst A (τ a)) = linearPart τ * linearPart A := by
  ext a b
  simp only [linearPart, Matrix.of_apply, Matrix.mul_apply]
  exact Desingularization.FiniteGeneration.SubstitutionOrder.coeff_subst_of_degree_eq_one A hA (τ a) _ (Finsupp.degree_single b 1)

lemma linearPart_X : linearPart (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) = 1 := by
  ext a b
  simp only [linearPart, Matrix.of_apply, coeff_X, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm

lemma norm_det_linearPart_le_one {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) : ‖(linearPart τ).det‖ ≤ 1 := by
  rw [← constantCoeff_jacobian]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian h)

lemma isAutFixingOrigin_of_subst_eq_X {A B : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hA : ∀ m, CoeffNormLeOne (A m) ∧ constantCoeff (A m) = 0)
    (hB : ∀ m, CoeffNormLeOne (B m) ∧ constantCoeff (B m) = 0)
    (hc : (fun m => subst A (B m)) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) : IsAutFixingOrigin A := by
  have hdet : (linearPart B).det * (linearPart A).det = 1 := by
    rw [← Matrix.det_mul, ← linearPart_subst B A (fun i => (hA i).2), hc, linearPart_X, Matrix.det_one]
  have h1 := norm_det_linearPart_le_one (τ := B) fun m => (hB m).1
  have h2 := norm_det_linearPart_le_one (τ := A) fun m => (hA m).1
  have hn : ‖(linearPart B).det‖ * ‖(linearPart A).det‖ = 1 := by rw [← norm_mul, hdet, norm_one]
  refine ⟨⟨fun m => ⟨(hA m).1, by rw [(hA m).2, norm_zero]; exact zero_lt_one⟩, ?_⟩, fun m => (hA m).2⟩
  rw [constantCoeff_jacobian]
  refine le_antisymm h2 ?_
  by_contra hlt
  push_neg at hlt
  have : ‖(linearPart B).det‖ * ‖(linearPart A).det‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hlt
  linarith

end

section
variable {k : Type u} [Field k] {p : ℕ}
variable {L Q : Type u} [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n : ℕ}

lemma map_map_symm (g : Q ≃ₐ[k] Q) {σ : Type} (f : MvPowerSeries σ Q) :
    map (g : Q →+* Q) (map (g.symm : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma map_symm_map (g : Q ≃ₐ[k] Q) {σ : Type} (f : MvPowerSeries σ Q) :
    map (g.symm : Q →+* Q) (map (g : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma coeffNormLeOne_map (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {σ : Type} {f : MvPowerSeries σ Q} (hf : CoeffNormLeOne f) :
    CoeffNormLeOne (map (g : Q →+* Q) f) := fun I => by
  rw [coeff_map]; exact (hg _).le.trans (hf I)

lemma constantCoeff_map_eq_zero (g : Q ≃ₐ[k] Q) {σ : Type} {f : MvPowerSeries σ Q} (hf : constantCoeff f = 0) :
    constantCoeff (map (g : Q →+* Q) f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf, map_zero]

lemma isIsometric_symm (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) : IsIsometric (g.symm : Q → Q) := fun x => by
  have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

lemma subst_map_comp_eq_X {ι : Type} [Fintype ι] [DecidableEq ι] (g : Q ≃ₐ[k] Q) (F : ι → MvPowerSeries ι Q)
    (hF : jacobianAtOrigin F ≠ 0)
    (τ τ₂ : ι → MvPowerSeries ι Q) (hτ : ∀ m, constantCoeff (τ m) = 0) (hτ₂ : ∀ m, constantCoeff (τ₂ m) = 0)
    (G : ι → MvPowerSeries ι Q) (h1 : ∀ a, F a = subst τ (map (g : Q →+* Q) (G a)))
    (h2 : ∀ a, G a = subst τ₂ (map (g.symm : Q →+* Q) (F a))) :
    (fun m => subst τ (map (g : Q →+* Q) (τ₂ m))) = fun m => (X m : MvPowerSeries ι Q) := by
  have hs₂ : HasSubst (fun m => map (g : Q →+* Q) (τ₂ m)) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_map_eq_zero g (hτ₂ m)
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  refine Desingularization.FiniteGeneration.SubstitutionOrder.eq_of_subst_eq_of_det_ne_zero hF (fun m => constantCoeff_subst_eq_zero hs hτ (constantCoeff_map_eq_zero g (hτ₂ m)))
    (fun m => constantCoeff_X m) fun a => ?_
  rw [subst_self, id]
  conv_rhs => rw [h1 a, h2 a, map_subst (hasSubst_of_constantCoeff_zero hτ₂), map_map_symm]
  rw [subst_comp_subst_apply hs₂ hs]

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end VirtualCoordinateConjugation

section BaseEmbeddingConjugation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_det_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Q)
    (h : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : Q)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  refine mul_le_one₀ hs (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

variable {n j : ℕ}

lemma coeff_single_castLE_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj b) 1) (DeckTransformations.baseToAll hj f) = coeff (Finsupp.single b 1) f := by
  have := coeff_embDomain_rename (R := Q) (baseEmbedding hj) f (Finsupp.single b 1)
  rw [Finsupp.embDomain_single] at this
  rw [baseToAll_eq_rename]; exact this

lemma coeff_single_vertical_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin n) (hb : j ≤ (b : ℕ)) :
    coeff (Finsupp.single b 1) (DeckTransformations.baseToAll hj f) = 0 := by
  rw [baseToAll_eq_rename, coeff_rename_eq_zero]
  rintro ⟨I', hI'⟩
  have h1 : (Finsupp.mapDomain (baseEmbedding hj) I') b = 1 := by rw [hI']; simp
  rw [Finsupp.mapDomain_of_notMem_range] at h1
  · exact one_ne_zero h1.symm
  · rintro ⟨y, rfl⟩; exact absurd y.2 (not_lt.2 hb)

theorem exists_det_linearPart_eq_mul_of_base (hj : j ≤ n) (F : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hFG : ∀ m, F (Fin.castLE hj m) = DeckTransformations.baseToAll hj (G m)) :
    ∃ d : Q, (linearPart F).det = (linearPart G).det * d ∧ ((∀ m, CoeffNormLeOne (F m)) → ‖d‖ ≤ 1) := by
  classical
  set p : Fin n → Prop := fun i => (i : ℕ) < j
  have hz : ∀ i, p i → ∀ i', ¬p i' → linearPart F i i' = 0 := by
    intro i hi i' hi'
    have : i = Fin.castLE hj ⟨i, hi⟩ := rfl
    simp only [linearPart, Matrix.of_apply]
    rw [this, hFG]
    exact coeff_single_vertical_baseToAll hj _ i' (not_lt.1 hi')
  refine ⟨(Matrix.toSquareBlockProp (linearPart F) fun i => ¬p i).det, ?_, ?_⟩
  · rw [Matrix.twoBlockTriangular_det' (linearPart F) p hz]
    congr 1
    let e : Fin j ≃ {a : Fin n // p a} :=
      { toFun := fun m => ⟨Fin.castLE hj m, m.2⟩
        invFun := fun a => ⟨a.1, a.2⟩
        left_inv := fun m => rfl
        right_inv := fun a => rfl }
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.toSquareBlockProp_def,
      Matrix.of_apply, linearPart]
    show coeff (Finsupp.single (Fin.castLE hj b) 1) (F (Fin.castLE hj a)) = _
    rw [hFG, coeff_single_castLE_baseToAll]
  · intro hF
    exact norm_det_le_one _ fun a b => hF a.1 _

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

lemma constantCoeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : constantCoeff (DeckTransformations.baseToAll hj f) = constantCoeff f := by
  rw [baseToAll_eq_rename, constantCoeff_rename]

lemma subst_baseToAll (hj : j ≤ n) (A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hA : ∀ m, constantCoeff (A m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    subst A (DeckTransformations.baseToAll hj f) = subst (fun m => A (Fin.castLE hj m)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)
    (hasSubst_of_constantCoeff_zero hA)]
  congr 1; funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero hA)]

lemma baseToAll_subst (hj : j ≤ n) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    DeckTransformations.baseToAll hj (subst σ f) = subst (fun m => DeckTransformations.baseToAll hj (σ m)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hσ)
    (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]

theorem exists_isAutFixingOrigin_base_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0)
    (hτd : ‖(linearPart τ).det‖ = 1) (β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : (linearPart β).det ≠ 0)
    (h : ∀ a, DeckTransformations.baseToAll hj (β' a) = subst τ (DeckTransformations.baseToAll hj (β a))) :
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, IsAutFixingOrigin σ ∧ (∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) ∧
      ∀ a, β' a = subst σ (β a) := by
  set σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => killCompl (baseEmbedding hj) (τ (Fin.castLE hj m)) with hσdef
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    rw [hσdef, constantCoeff_killCompl, (hτ _).2]
  have hσI : ∀ m, CoeffNormLeOne (σ m) := fun m I => by
    rw [hσdef, coeff_killCompl]; exact (hτ _).1 _
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have h1 : ∀ a, β' a = subst σ (β a) := by
    intro a
    have := congrArg (killCompl (baseEmbedding hj)) (h a)
    rw [baseToAll_eq_rename, killCompl_rename_app] at this
    rw [this, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, baseToAll_eq_rename, Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.killCompl_comp_rename hj τ (β a)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0 _
  have h2 : (fun m => τ (Fin.castLE hj m)) = fun m => DeckTransformations.baseToAll hj (σ m) := by
    refine Desingularization.FiniteGeneration.SubstitutionOrder.eq_of_subst_eq_of_det_ne_zero hβ (fun m => hτ0 _) (fun m => by rw [constantCoeff_baseToAll, hσ0]) fun a => ?_
    rw [← subst_baseToAll hj τ hτ0, ← h a, h1 a, baseToAll_subst hj σ hσ0]
  refine ⟨σ, ⟨⟨fun m => ⟨hσI m, by rw [hσ0, norm_zero]; exact zero_lt_one⟩, ?_⟩, hσ0⟩,
    fun m => congrFun h2 m, h1⟩
  obtain ⟨d, hd, hdn⟩ := exists_det_linearPart_eq_mul_of_base hj τ σ (fun m => congrFun h2 m)
  have hd1 := hdn fun m => (hτ m).1
  have hs1 := norm_det_linearPart_le_one (τ := σ) hσI
  rw [constantCoeff_jacobian]
  rw [hd, norm_mul] at hτd
  refine le_antisymm hs1 ?_
  by_contra hlt
  push Not at hlt
  have : ‖(linearPart σ).det‖ * ‖d‖ ≤ ‖(linearPart σ).det‖ := mul_le_of_le_one_right (norm_nonneg _) hd1
  linarith

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end BaseEmbeddingConjugation

section RestrictionToFiber

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {σ τ : Type} {R : Type u} [CommRing R] (e : σ ↪ τ)

open Classical in
noncomputable def substOfEmbedding (t : τ) : MvPowerSeries σ R :=
  if h : ∃ s, e s = t then X (Classical.choose h) else 0

lemma substOfEmbedding_apply (s : σ) : substOfEmbedding (R := R) e (e s) = X s := by
  have h : ∃ s', e s' = e s := ⟨s, rfl⟩
  rw [substOfEmbedding, dif_pos h]
  congr 1
  exact e.injective (Classical.choose_spec h)

lemma substOfEmbedding_of_not_mem_range (t : τ) (h : t ∉ Set.range e) : substOfEmbedding (R := R) e t = 0 := by
  rw [substOfEmbedding, dif_neg]
  rintro ⟨s, rfl⟩
  exact h ⟨s, rfl⟩

lemma constantCoeff_substOfEmbedding (t : τ) : constantCoeff (substOfEmbedding (R := R) e t) = 0 := by
  by_cases h : t ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    rw [substOfEmbedding_apply, constantCoeff_X]
  · rw [substOfEmbedding_of_not_mem_range e t h, map_zero]

lemma prod_substOfEmbedding_embDomain (x : σ →₀ ℕ) :
    ((Finsupp.embDomain e x).prod fun s k => substOfEmbedding (R := R) e s ^ k) = monomial x 1 := by
  rw [Finsupp.prod_embDomain, MvPowerSeries.monomial_one_eq]
  simp only [substOfEmbedding_apply]

lemma prod_substOfEmbedding_of_not_mem_range (d : τ →₀ ℕ) (hd : d ∉ Set.range (Finsupp.embDomain e)) :
    (d.prod fun s k => substOfEmbedding (R := R) e s ^ k) = 0 := by
  classical
  have : ¬ (↑d.support ⊆ Set.range e) := by
    intro hs
    exact hd ⟨_, Finsupp.embDomain_comapDomain hs⟩
  rw [Set.not_subset] at this
  obtain ⟨t, ht, htr⟩ := this
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero ht ?_
  rw [substOfEmbedding_of_not_mem_range e t htr, zero_pow (Finsupp.mem_support_iff.1 ht)]

theorem killCompl_eq_subst_substOfEmbedding [Finite τ] (f : MvPowerSeries τ R) :
    killCompl e f = subst (substOfEmbedding e) f := by
  classical
  have hs : HasSubst (substOfEmbedding (R := R) e) := hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding e)
  ext x
  rw [coeff_killCompl, coeff_subst hs, finsum_eq_single _ (Finsupp.embDomain e x)]
  · rw [prod_substOfEmbedding_embDomain, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hr : d ∈ Set.range (Finsupp.embDomain e)
    · obtain ⟨d', rfl⟩ := hr
      rw [prod_substOfEmbedding_embDomain, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd rfl
    · rw [prod_substOfEmbedding_of_not_mem_range e d hr, map_zero, smul_zero]

theorem killCompl_subst [Finite τ] {ι : Type} [Finite ι] (A : ι → MvPowerSeries τ R)
    (hA : ∀ m, constantCoeff (A m) = 0) (f : MvPowerSeries ι R) :
    killCompl e (subst A f) = subst (fun m => killCompl e (A m)) f := by
  rw [killCompl_eq_subst_substOfEmbedding, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hA)
    (hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding e))]
  congr 1
  funext m
  rw [killCompl_eq_subst_substOfEmbedding]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

def verticalEmbedding (n j : ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ↪ Fin n := Function.Embedding.subtype _

lemma restrictToFiber_eq_killCompl (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiber (j := j) f = killCompl (verticalEmbedding n j) f := by
  ext I
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma restrictToFiber_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : restrictToFiber (j := j) (DeckTransformations.baseToAll hj f) = C (constantCoeff f) := by
  ext I
  rw [restrictToFiber_eq_killCompl, coeff_killCompl, coeff_C]
  split_ifs with hI
  · subst hI
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, NormDetectingFibers.constantCoeff_baseToAll]
  · rw [ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, coeff_rename_eq_zero]
    rintro ⟨I', hI'⟩
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have h1 : (Finsupp.embDomain (verticalEmbedding n j) I) l.1 ≠ 0 := by
      rw [show l.1 = verticalEmbedding n j l from rfl, Finsupp.embDomain_apply_self]
      exact hl
    rw [← hI', Finsupp.mapDomain_of_notMem_range] at h1
    · exact h1 rfl
    · rintro ⟨y, hy⟩
      have := l.2
      rw [← hy] at this
      exact absurd y.2 (not_lt.2 this)

lemma restrictToFiber_map (g : Q →+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiber (j := j) (map g f) = map g (restrictToFiber (j := j) f) := by
  ext I
  rfl

theorem restrictToFiber_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, constantCoeff (τ m) = 0)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) :
    restrictToFiber (j := j) (subst τ f) = subst (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => restrictToFiber (j := j) (τ l.1)) (restrictToFiber (j := j) f) := by
  have hρ : ∀ l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, constantCoeff (restrictToFiber (j := j) (τ l.1)) = 0 := fun l => by
    rw [restrictToFiber_eq_killCompl, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hτ]
  rw [restrictToFiber_eq_killCompl, killCompl_subst _ τ hτ, restrictToFiber_eq_killCompl, killCompl_eq_subst_substOfEmbedding,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding _))
      (hasSubst_of_constantCoeff_zero hρ)]
  congr 1
  funext m
  by_cases hm : j ≤ (m : ℕ)
  · have : m = verticalEmbedding n j ⟨m, hm⟩ := rfl
    rw [this, substOfEmbedding_apply, subst_X (hasSubst_of_constantCoeff_zero hρ), ← restrictToFiber_eq_killCompl]
    rfl
  · have hm' : m = Fin.castLE hj ⟨m, not_le.1 hm⟩ := rfl
    have hnr : m ∉ Set.range (verticalEmbedding n j) := by
      rintro ⟨y, hy⟩
      rw [← hy] at hm
      exact hm y.2
    rw [substOfEmbedding_of_not_mem_range _ _ hnr, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hρ), map_zero, hm', hτσ,
      ← restrictToFiber_eq_killCompl, restrictToFiber_baseToAll, hσ, map_zero]

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end RestrictionToFiber
