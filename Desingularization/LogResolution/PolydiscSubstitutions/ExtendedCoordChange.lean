module

public import Desingularization.LogResolution.PolydiscSubstitutions.NegatedVariableSubst
public import Desingularization.LogResolution.UniformizationStates.PowerSeriesAlgHomExt
public import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
public import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
public import Desingularization.LogResolution.ContractionFlows.BaseSeriesCoordinateChange
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section SumFinZeroRename

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

noncomputable def sumFinZeroToFin (F : MvPowerSeries (Fin n ⊕ Fin 0) Q) : MvPowerSeries (Fin n) Q :=
  subst (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) F

lemma sumElim_X_finZeroElim_eq_X_comp : (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) =
    (X ∘ (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)) := by
  funext v; rcases v with a | a
  · rfl
  · exact a.elim0

lemma sumElim_id_finZeroElim_injective : Function.Injective (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) := by
  rintro (a | a) (b | b) h
  · simpa using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

lemma coeff_embDomain_sumFinZeroToFin (F : MvPowerSeries (Fin n ⊕ Fin 0) Q) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨_, sumElim_id_finZeroElim_injective⟩ K) (sumFinZeroToFin F) = coeff K F := by
  haveI : Filter.TendstoCofinite (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) :=
    ⟨sumElim_id_finZeroElim_injective.tendsto_cofinite⟩
  rw [sumFinZeroToFin, sumElim_X_finZeroElim_eq_X_comp, ← rename_eq_subst]
  exact coeff_embDomain_rename ⟨_, sumElim_id_finZeroElim_injective⟩ F K

lemma exists_embDomain_sumElim_eq (L : Fin n →₀ ℕ) : ∃ K : Fin n ⊕ Fin 0 →₀ ℕ,
    Finsupp.embDomain ⟨_, sumElim_id_finZeroElim_injective⟩ K = L := by
  refine ⟨Finsupp.comapDomain _ L sumElim_id_finZeroElim_injective.injOn, ?_⟩
  ext a
  have : a = (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) (Sum.inl a) := rfl
  rw [this]
  exact (Finsupp.embDomain_apply_self (f := ⟨_, sumElim_id_finZeroElim_injective⟩) _ (Sum.inl a)).trans
    (Finsupp.comapDomain_apply (M := ℕ) _ L _ (Sum.inl a))

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

lemma hasSubst_sumElim_X_finZeroElim : HasSubst (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero fun (v : Fin n ⊕ Fin 0) => by
    rcases v with a | a
    · simp
    · exact a.elim0

lemma coeffNormLeOne_sumFinZeroToFin {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : CoeffNormLeOne F) : CoeffNormLeOne (sumFinZeroToFin F) := fun L => by
  obtain ⟨K, rfl⟩ := exists_embDomain_sumElim_eq L
  rw [coeff_embDomain_sumFinZeroToFin]; exact hF K

lemma constantCoeff_sumFinZeroToFin {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : constantCoeff F = 0) :
    constantCoeff (sumFinZeroToFin F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have : (0 : Fin n →₀ ℕ) = Finsupp.embDomain ⟨_, sumElim_id_finZeroElim_injective⟩ 0 := by simp
  rw [this, coeff_embDomain_sumFinZeroToFin, coeff_zero_eq_constantCoeff_apply, hF]

lemma supNorm_le_supNorm_sumFinZeroToFin {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm F ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumFinZeroToFin F) := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumFinZeroToFin F) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm F, fun L => by
    obtain ⟨K, rfl⟩ := exists_embDomain_sumElim_eq L
    rw [coeff_embDomain_sumFinZeroToFin]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF K⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => by rw [← coeff_embDomain_sumFinZeroToFin]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb _

noncomputable def baseSeriesNegVarSubst (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) :
    Option (Fin J) → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  fun o => o.elim (-(X (Sum.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q))
    fun l => subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) (Sy l)

lemma baseSeriesNegVarSubst_eq_subst_liftSubst (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (o : Option (Fin J)) : baseSeriesNegVarSubst Sy o = subst (liftSubst fun l => sumFinZeroToFin (Sy l)) (negNoneSubst (Q := Q) o) := by
  have hs : HasSubst (liftSubst fun l => sumFinZeroToFin (Sy l)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_liftSubst fun l => constantCoeff_sumFinZeroToFin (hS0 l))
  cases o with
  | none =>
    simp only [baseSeriesNegVarSubst, negNoneSubst, Option.elim]
    rw [← coe_substAlgHom hs, map_neg, coe_substAlgHom hs, subst_X hs]; rfl
  | some l =>
    simp only [baseSeriesNegVarSubst, negNoneSubst, Option.elim]
    rw [subst_X hs]
    simp only [liftSubst, Option.elim, sumFinZeroToFin]
    rw [rename_eq_subst, subst_comp_subst_apply hasSubst_sumElim_X_finZeroElim (HasSubst.X_comp _)]
    congr 1
    funext v
    rcases v with a | a
    · simp only [Sum.elim_inl]; rw [subst_X (HasSubst.X_comp _)]; rfl
    · exact a.elim0

lemma constantCoeff_baseSeriesNegVarSubst {Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (o : Option (Fin J)) : constantCoeff (baseSeriesNegVarSubst Sy o) = 0 := by
  cases o with
  | none => simp [baseSeriesNegVarSubst]
  | some l =>
    simp only [baseSeriesNegVarSubst, Option.elim]
    have h0 : ∀ v : Fin n ⊕ Fin 0, constantCoeff
        ((Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) v) = 0 := by
      intro v
      rcases v with a | a
      · simp
      · exact a.elim0
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0 (hS0 l)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n J : ℕ}

theorem supNorm_subst_baseSeriesNegVarSubst_comp_eq (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (hSi : ∀ l, CoeffNormLeOne (Sy l)) (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst Sy c))
    (φ : Fin J → MvPowerSeries (Option (Fin J)) Q) (hφ : ∀ m, CoeffNormLeOne (φ m) ∧ constantCoeff (φ m) = 0)
    (hφX : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries (Fin J) Q))
    (χ : Fin J → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q) (hχ : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin χ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst (fun m => subst (fun l => subst (baseSeriesNegVarSubst Sy) (φ l)) (χ m)) g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  set R : Fin J → MvPowerSeries (Fin n) Q := fun l => sumFinZeroToFin (Sy l) with hR
  have hR0 : ∀ l, constantCoeff (R l) = 0 := fun l => constantCoeff_sumFinZeroToFin (hS0 l)
  have hRi : ∀ l, CoeffNormLeOne (R l) := fun l => coeffNormLeOne_sumFinZeroToFin (hSi l)
  have hRiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst R c) := by
    intro c hc
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Sy c) := hasBoundedCoeffs_subst_of_coeffNormLeOne hS0 hSi hc
    have : subst R c = sumFinZeroToFin (subst Sy c) := by
      simp only [hR, sumFinZeroToFin]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hS0) hasSubst_sumElim_X_finZeroElim]
    rw [this]; exact (hiso c hc).trans (supNorm_le_supNorm_sumFinZeroToFin hb)
  have hsχ : HasSubst χ := hasSubst_of_constantCoeff_zero hχ.2
  have hsφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hφ m).2
  have hsPsi : HasSubst (baseSeriesNegVarSubst Sy) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS0)
  have hsN : HasSubst (negNoneSubst (α := Fin J) (Q := Q)) := hasSubst_of_constantCoeff_zero fun o => by
    cases o <;> simp [negNoneSubst]
  have hsL : HasSubst (liftSubst R) := hasSubst_of_constantCoeff_zero (constantCoeff_liftSubst hR0)
  have e1 : subst (fun m => subst (fun l => subst (baseSeriesNegVarSubst Sy) (φ l)) (χ m)) g =
      subst (liftSubst R) (subst (negNoneSubst (Q := Q)) (subst φ (subst χ g))) := by
    rw [subst_comp_subst_apply hsN hsL, ← funext (baseSeriesNegVarSubst_eq_subst_liftSubst Sy hS0), subst_comp_subst_apply hsφ hsPsi,
      subst_comp_subst_apply hsχ (hasSubst_of_constantCoeff_zero fun l =>
        constantCoeff_subst_eq_zero hsPsi (constantCoeff_baseSeriesNegVarSubst hS0) (hφ l).2)]
  rw [e1]
  have hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst χ g) := hasBoundedCoeffs_subst_of_coeffNormLeOne hχ.2 (fun m => (hχ.1.1 m).1) hg
  have hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst φ (subst χ g)) :=
    hasBoundedCoeffs_subst_of_coeffNormLeOne (fun m => (hφ m).2) (fun m => (hφ m).1) hh
  have hH' := hasBoundedCoeffs_subst_negNoneSubst hH
  have hLi : ∀ o, CoeffNormLeOne (liftSubst R o) := coeffNormLeOne_liftSubst hRi
  refine le_antisymm ?_ ?_
  · calc _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (negNoneSubst (Q := Q)) (subst φ (subst χ g))) :=
          supNorm_subst_le_of_coeffNormLeOne (constantCoeff_liftSubst hR0) hLi hH'
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst φ (subst χ g)) := supNorm_subst_negNoneSubst hH
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) := supNorm_subst_le_of_coeffNormLeOne (fun m => (hφ m).2) (fun m => (hφ m).1) hh
      _ = Desingularization.NonarchimedeanAnalysis.supNorm g := supNorm_subst_of_isAutFixingOrigin hχ hg
  · calc Desingularization.NonarchimedeanAnalysis.supNorm g = Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) := (supNorm_subst_of_isAutFixingOrigin hχ hg).symm
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst φ (subst χ g)) :=
          supNorm_le_supNorm_subst_of_coeff_some_eq_X (fun m => (hφ m).2) (fun m => (hφ m).1) hφX hh
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst (negNoneSubst (Q := Q)) (subst φ (subst χ g))) := (supNorm_subst_negNoneSubst hH).symm
      _ ≤ _ := supNorm_le_supNorm_subst_liftSubst hR0 hRi hRiso hH'

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

end SumFinZeroRename

section ExtensionComposition

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {K R : Type u} [Field K] [CommRing R] {N m p : ℕ} [Fact p.Prime] [CharP R p]

theorem ringHom_eq_of_constantCoeff_eq_of_pBasis (Ψ₁ Ψ₂ : K →+* MvPowerSeries (Fin N) R) (τ : Fin m → K)
    (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p)
    (hc : ∀ g, constantCoeff (Ψ₁ g) = constantCoeff (Ψ₂ g)) (hτ : ∀ i, Ψ₁ (τ i) = Ψ₂ (τ i)) :
    Ψ₁ = Ψ₂ := by
  have hall : ∀ M g, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p M (Ψ₁ g) (Ψ₂ g) := by
    intro M
    induction M with
    | zero =>
      intro g I hI
      have : I = 0 := Finsupp.ext fun i => by have := hI i; simp at this; simp [this]
      subst this
      simpa [coeff_zero_eq_constantCoeff_apply] using hc g
    | succ M ih =>
      intro g
      obtain ⟨a, rfl⟩ := hspan g
      simp only [map_sum, map_mul, map_pow]
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.sum _ fun I _ => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.mul ?_ (ih (a I)).pow_char
      have : Ψ₁ (evalMonomial τ I) = Ψ₂ (evalMonomial τ I) := by simp [evalMonomial, map_prod, map_pow, hτ]
      rw [this]; exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.refl _ _ _
  ext g I
  exact hall (I.degree + 1) g I (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isInBox_degree_add_one p (Fact.out : p.Prime).two_le I)

noncomputable def substRenameSucc {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (ψ : Fin J → MvPowerSeries (Option (Fin J)) R)
    (hs : HasSubst ψ) : K →+* MvPowerSeries (Fin (J + 1)) R :=
  ((renameEquiv R (finSuccEquiv J).symm).toAlgHom.comp (substAlgHom hs)).toRingHom.comp T'

lemma substRenameSucc_apply {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (ψ : Fin J → MvPowerSeries (Option (Fin J)) R)
    (hs : HasSubst ψ) (x : K) : substRenameSucc T' ψ hs x = rename (finSuccEquiv J).symm (subst ψ (T' x)) := by
  simp [substRenameSucc, coe_substAlgHom]

theorem eq_of_subst_pBasis_eq {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (u : Fin J → K) (c : Fin J → R)
    (hu : ∀ l, T' (u l) = C (c l) + X l)
    (tt : Fin m → K) (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, evalMonomial tt I * a I ^ p)
    (ψ₁ ψ₂ : Fin J → MvPowerSeries (Option (Fin J)) R) (h1 : ∀ l, constantCoeff (ψ₁ l) = 0)
    (h2 : ∀ l, constantCoeff (ψ₂ l) = 0) (ht : ∀ i, subst ψ₁ (T' (tt i)) = subst ψ₂ (T' (tt i))) :
    ψ₁ = ψ₂ := by
  have hs1 : HasSubst ψ₁ := hasSubst_of_constantCoeff_zero h1
  have hs2 : HasSubst ψ₂ := hasSubst_of_constantCoeff_zero h2
  have key := ringHom_eq_of_constantCoeff_eq_of_pBasis (substRenameSucc T' ψ₁ hs1) (substRenameSucc T' ψ₂ hs2) tt hspan (fun x => by
      rw [substRenameSucc_apply, substRenameSucc_apply, constantCoeff_rename, constantCoeff_rename,
        Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero h1, Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero h2])
    (fun i => by rw [substRenameSucc_apply, substRenameSucc_apply, ht])
  funext l
  have h3 := congrArg (fun F => F (u l)) key
  simp only [substRenameSucc_apply] at h3
  have h4 := (rename_injective (R := R) (finSuccEquiv J).symm.toEmbedding) h3
  rw [hu, ← coe_substAlgHom hs1, ← coe_substAlgHom hs2, map_add, map_add,
    coe_substAlgHom, coe_substAlgHom, subst_X hs1, subst_X hs2, subst_C, subst_C] at h4
  exact add_left_cancel h4
end

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P]

abbrev extensionComp (E₀ : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P) (E : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k E₀.Q) : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P where
  Q := E.Q
  big := E.big
  i := E.i.comp E₀.i
  iso := fun x => by rw [AlgHom.comp_apply, E.iso, E₀.iso]

abbrev extensionId (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) :
    Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k Q where
  Q := Q
  big := hQ
  i := AlgHom.id k Q
  iso := fun _ => rfl
end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

end ExtensionComposition

section SurjectiveIsometryTransport

open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_imageAmbientField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact ⟨x, x.2, rfl⟩

lemma imageAmbientField_le_ambientField : Z.N₀ ≤ Z.N := by
  intro x hx
  have h := Z.Z.cst ⟨x, hx⟩ ⟨PowerSeries.C ⟨x, hx⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Z.mem ⟨PowerSeries.C ⟨x, hx⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rw [h] at h2; exact h2

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := embedding_mem_imageAmbientField Z ⟨x, Y.T.le₂ x.2⟩
  have h1 := Z.κ_eq x ⟨PowerSeries.C ⟨_, hm⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ (fun m => by
    rw [hx]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · simp [PowerSeries.coeff_C, hm0.ne'])
  rw [h1, Z.Z.cst ⟨_, hm⟩ _ rfl]

lemma coeffFieldEmbedding_mem_ambientField (x : Y.T.K') : Z.κ x ∈ Z.N := by
  let c : ℕ → Z.N₀ := fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem (Z.N₀.one_mem)) _)
      (embedding_mem_imageAmbientField Z ⟨_, Y.T.le₂ (PowerSeries.coeff m (W.ψ x)).2⟩)⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.mk c) := by
    refine ⟨‖x‖, fun I => ?_⟩
    change ‖c (I ())‖ ≤ _
    show ‖(-1) ^ (I ()) * Z.E.i _‖ ≤ _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
    exact W.le x _
  have h1 := Z.κ_eq x ⟨PowerSeries.mk c, hb⟩ (fun m => by simp [c])
  rw [h1]; exact Z.Z.mem _

end

section
variable {A B : Type*}

lemma sphericallyComplete_of_surjective_isometry [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B) (hf : Function.Surjective f)
    (hd : ∀ x y, dist (f x) (f y) = dist x y) (hA : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete B := by
  intro S hne hpair
  obtain ⟨⟨b, r⟩, hbr⟩ := hne
  obtain ⟨a, rfl⟩ := hf b
  let S' : Set (A × ℝ) := {q | (f q.1, q.2) ∈ S}
  obtain ⟨c, hc⟩ := hA S' ⟨(a, r), hbr⟩ (fun q hq q' hq' => by
    obtain ⟨y, hy1, hy2⟩ := hpair _ hq _ hq'
    obtain ⟨z, rfl⟩ := hf y
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hd]; exact hy1
    · rw [Metric.mem_closedBall, ← hd]; exact hy2)
  refine ⟨f c, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  rintro ⟨q1, q2⟩ hq
  obtain ⟨b', rfl⟩ := hf q1
  have := hc (b', q2) hq
  rw [Metric.mem_closedBall] at this ⊢
  rw [hd]; exact this

lemma isOrthonormalPBasis_map_of_surjective_isometry [NormedField A] [NormedField B] (f : A →+* B) (hf : Function.Surjective f)
    (hn : ∀ x, ‖f x‖ = ‖x‖) {p : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → A}
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => f (u m)) := by
  refine ⟨fun y => ?_, fun a J => ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨a, ha⟩ := hu.1 x
    exact ⟨fun I => f (a I), by rw [ha]; simp [map_sum, map_prod, map_mul, map_pow]⟩
  · choose a' ha' using fun I => hf (a I)
    have e : a = fun I => f (a' I) := funext fun I => (ha' I).symm
    subst e
    obtain ⟨h1, h2⟩ := hu.2 a' J
    refine ⟨?_, fun m => by rw [hn]; exact h2 m⟩
    have : (∑ I, (∏ m, f (u m) ^ (I m : ℕ)) * f (a' I) ^ p) = f (∑ I, (∏ m, u m ^ (I m : ℕ)) * a' I ^ p) := by
      simp [map_sum, map_prod, map_mul, map_pow]
    rw [this, hn, hn]; exact h1
end

end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

end SurjectiveIsometryTransport

section SumFinZeroFinOneRename

section RescaledLineSubst

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P Q : Type u} [NormedField P] [NormedField Q]

lemma hasBoundedCoeffs_map_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun I => ?_⟩
  rw [coeff_map, hi]
  exact hC I

lemma coeffNormLeOne_map_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) :
    CoeffNormLeOne (map i f) := by
  intro I
  rw [coeff_map, hi]
  exact hf I

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat}

lemma constantCoeff_fieldSetup_baseSeries (i : Fin (j + 1)) : constantCoeff (Y.T.st i) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma coeffNormLeOne_fieldSetup_baseSeries [Fact p.Prime] (i : Fin (j + 1)) : CoeffNormLeOne (Y.T.st i) := by
  intro I
  rw [Y.T.st_eq, map_sub, coeff_C]
  split_ifs with h
  · subst h
    rw [coeff_zero_eq_constantCoeff_apply, Y.T.constantCoeff_taylor, sub_self, norm_zero]
    exact zero_le_one
  · rw [sub_zero]
    exact (Y.T.norm_coeff_taylor_le _ I).trans
      ((Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i)

theorem subst_map_normalFormSeries_of_isometry [Fact p.Prime] (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q) (τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (σ₀ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q) (hτ₀ : ∀ m, CoeffNormLeOne (τ₀ m) ∧ constantCoeff (τ₀ m) = 0)
    (hσ₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ₀) (hσ₀0 : ∀ i, constantCoeff (σ₀ i) = 0)
    (htay : ∀ h, subst τ₀ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (Y.T.taylor ⟨η h, Y.T.L_le h⟩)) =
        map (E.i : P →+* E.Q) (Y.T.taylor ⟨η h, Y.T.L_le h⟩))
    (hst : ∀ i, subst τ₀ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (Y.T.st i)) =
        subst (fun i' => map (E.i : P →+* E.Q) (Y.T.st i')) (σ₀ i))
    (horth : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c →
        Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (fun i => map (E.i : P →+* E.Q) (Y.T.st i)) c : MvPowerSeries (Fin n ⊕ Fin 0) E.Q))
    (hgi : ∀ x, ‖g x‖ = ‖x‖)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (htay' : ∀ m, Y.tay' (tt m) = Y.β' m) (m : Fin (j + 1)) :
    subst σ₀ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (Y.β' m)) = map (E.i : P →+* E.Q) (Y.β' m) := by
  set g' : P →+* E.Q := (g : E.Q →+* E.Q).comp (E.i : P →+* E.Q) with hg'
  set e₁ : P →+* E.Q := (E.i : P →+* E.Q) with he₁
  have hg'i : ∀ x, ‖g' x‖ = ‖x‖ := fun x => by
    show ‖g (E.i x)‖ = _
    rw [hgi, E.iso]
  have he₁i : ∀ x, ‖e₁ x‖ = ‖x‖ := fun x => E.iso x
  have hsst : HasSubst Y.T.st := hasSubst_of_constantCoeff_zero constantCoeff_fieldSetup_baseSeries
  have hsg : HasSubst fun i => map g' (Y.T.st i) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, constantCoeff_fieldSetup_baseSeries, map_zero]
  have hse : HasSubst fun i => map e₁ (Y.T.st i) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, constantCoeff_fieldSetup_baseSeries, map_zero]
  have hsτ : HasSubst τ₀ := hasSubst_of_constantCoeff_zero fun m => (hτ₀ m).2
  have hsσ : HasSubst σ₀ := hasSubst_of_constantCoeff_zero hσ₀0
  have A : Y.T.taylor ⟨η (t (Fin.castLE hj m)), Y.T.L_le _⟩ = subst Y.T.st (Y.β' m) := by
    rw [← htay', ← Y.tay'_eq]
    congr 1
    exact Subtype.ext (htt m).symm
  have h1 := htay (t (Fin.castLE hj m))
  rw [A, map_subst hsst, map_subst hsst, subst_comp_subst_apply hsg hsτ] at h1
  simp_rw [hst] at h1
  rw [← subst_comp_subst_apply hsσ hse] at h1
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst σ₀ (map g' (Y.β' m))) :=
    hasBoundedCoeffs_subst_of_coeffNormLeOne hσ₀0 (fun i => (hσ₀.1 i).1) (hasBoundedCoeffs_map_of_isometry g' hg'i (Y.st.fac m).1)
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map e₁ (Y.β' m)) := hasBoundedCoeffs_map_of_isometry e₁ he₁i (Y.st.fac m).1
  have hd := horth _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 hb2)
  rw [← coe_substAlgHom hse, map_sub, coe_substAlgHom, h1, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hd
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 hb2) (le_antisymm hd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)))

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat}

noncomputable def rescaledLineSubst {Q : Type u} [CommRing Q] {J : ℕ} (c : Q) (σ₀ : Fin J → MvPowerSeries (Fin J) Q) :
    Option (Fin J) → MvPowerSeries (Option (Fin J)) Q :=
  fun o => o.elim (C c * X none) fun l => subst (fun m => (X (some m) : MvPowerSeries (Option (Fin J)) Q)) (σ₀ l)

lemma hasSubst_X_some {Q : Type u} [CommRing Q] {J : ℕ} :
    HasSubst (fun m : Fin J => (X (some m) : MvPowerSeries (Option (Fin J)) Q)) :=
  hasSubst_of_constantCoeff_zero fun m => by simp

lemma constantCoeff_rescaledLineSubst {Q : Type u} [CommRing Q] {J : ℕ} (c : Q) {σ₀ : Fin J → MvPowerSeries (Fin J) Q}
    (h0 : ∀ l, constantCoeff (σ₀ l) = 0) (o : Option (Fin J)) : constantCoeff (rescaledLineSubst c σ₀ o) = 0 := by
  cases o with
  | none => simp [rescaledLineSubst]
  | some l =>
    simp only [rescaledLineSubst, Option.elim]
    exact constantCoeff_subst_eq_zero hasSubst_X_some (fun m => by simp) (h0 l)

theorem subst_rescaledLineSubst_map_flowSeries [Fact p.Prime] (W : LineFlow Y) {Q : Type u} [Field Q] [Algebra k Q] [CharP Q p]
    (g' e₁ : P →+* Q) (σ₀ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Q) (hσ₀0 : ∀ i, constantCoeff (σ₀ i) = 0)
    (hbeta : ∀ m, subst σ₀ (map g' (Y.β' m)) = map e₁ (Y.β' m))
    (hlam : g' (W.lam : P) ≠ 0)
    (tt : Fin (j + 1) → Y.T.K') (htay' : ∀ m, Y.tay' (tt m) = Y.β' m)
    (hspan : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p) :
    (fun l => subst (rescaledLineSubst (e₁ (W.lam : P) / g' (W.lam : P)) σ₀) (map g' (W.φ l))) =
      fun l => subst (fun m => map e₁ (W.φ m)) (σ₀ l) := by
  set c := e₁ (W.lam : P) / g' (W.lam : P) with hc
  have hsω : HasSubst (rescaledLineSubst c σ₀) := hasSubst_of_constantCoeff_zero (constantCoeff_rescaledLineSubst c hσ₀0)
  have hφ0 : ∀ m, constantCoeff (W.φ m) = 0 := fun m => (W.flow.1 m).2
  have hsφ : HasSubst W.φ := hasSubst_of_constantCoeff_zero hφ0
  have hsg : HasSubst fun m => map g' (W.φ m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hφ0, map_zero]
  have hse : HasSubst fun m => map e₁ (W.φ m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hφ0, map_zero]
  have hsσ : HasSubst σ₀ := hasSubst_of_constantCoeff_zero hσ₀0
  have hmapXs : ∀ (h : P →+* Q) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P),
      map h (subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) P)) F) =
        subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) (map h F) := by
    intro h F
    rw [map_subst hasSubst_X_some]
    congr 1
    funext m
    simp
  have hflow : ∀ (h : P →+* Q) m, subst (fun m => map h (W.φ m)) (map h (Y.β' m)) =
      subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) (map h (Y.β' m)) +
        if m = Fin.last j then C (h (W.lam : P)) * X none else 0 := by
    intro h m
    rw [← map_subst hsφ, W.flow.2.2 m, map_add, hmapXs]
    split_ifs <;> simp
  refine eq_of_subst_pBasis_eq ((MvPowerSeries.map g').comp Y.tay') Y.T.u (fun l => g' (Y.T.u l))
    (fun l => by simp [Y.tay'_u]) tt hspan _ _
    (fun l => constantCoeff_subst_eq_zero hsω (constantCoeff_rescaledLineSubst c hσ₀0) (by rw [constantCoeff_map, hφ0, map_zero]))
    (fun l => constantCoeff_subst_eq_zero hse (fun m => by rw [constantCoeff_map, hφ0, map_zero]) (hσ₀0 l))
    (fun m => ?_)
  simp only [RingHom.comp_apply, htay']
  rw [← subst_comp_subst_apply hsg hsω, ← subst_comp_subst_apply hsσ hse, hbeta m, hflow g' m, hflow e₁ m,
    subst_add hsω, subst_comp_subst_apply hasSubst_X_some hsω]
  have hωs : (fun m => subst (rescaledLineSubst c σ₀) (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) =
      fun l => subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) (σ₀ l) := by
    funext l
    rw [subst_X hsω]
    rfl
  rw [hωs, ← subst_comp_subst_apply hsσ hasSubst_X_some, hbeta m]
  congr 1
  split_ifs
  · rw [subst_mul hsω, subst_C, subst_X hsω]
    simp only [rescaledLineSubst, Option.elim]
    rw [← mul_assoc, ← map_mul, hc, mul_div_cancel₀ _ hlam]
  · rw [← coe_substAlgHom hsω, map_zero]

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

end RescaledLineSubst

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def renameSumFinZeroFinOne (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : MvPowerSeries (Fin n ⊕ Fin 1) R :=
  subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) F

lemma constantCoeff_sumElim_X_inl_finZeroElim : ∀ v : Fin n ⊕ Fin 0, constantCoeff
    ((Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) v) = 0 := by
  intro v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma hasSubst_sumElim_X_inl_finZeroElim : HasSubst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero constantCoeff_sumElim_X_inl_finZeroElim

def sumFinZeroToFinOne : Fin n ⊕ Fin 0 → Fin n ⊕ Fin 1 := Sum.elim Sum.inl Fin.elim0

lemma sumFinZeroToFinOne_injective : Function.Injective (sumFinZeroToFinOne (n := n)) := by
  rintro (a | a) (b | b) h
  · simpa [sumFinZeroToFinOne] using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

instance instTendstoCofiniteSumFinZeroToFinOne : Filter.TendstoCofinite (sumFinZeroToFinOne (n := n)) :=
  ⟨sumFinZeroToFinOne_injective.tendsto_cofinite⟩

lemma renameSumFinZeroFinOne_eq_rename (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : renameSumFinZeroFinOne F = rename sumFinZeroToFinOne F := by
  rw [rename_eq_subst, renameSumFinZeroFinOne]
  congr 1
  funext v
  rcases v with a | a
  · rfl
  · exact a.elim0

lemma coeff_embDomain_renameSumFinZeroFinOne (F : MvPowerSeries (Fin n ⊕ Fin 0) R) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ K) (renameSumFinZeroFinOne F) = coeff K F := by
  rw [renameSumFinZeroFinOne_eq_rename]
  exact coeff_embDomain_rename ⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ F K

lemma coeff_renameSumFinZeroFinOne_of_not_mem_range (F : MvPowerSeries (Fin n ⊕ Fin 0) R) {L : Fin n ⊕ Fin 1 →₀ ℕ}
    (hL : L ∉ Set.range (Finsupp.mapDomain sumFinZeroToFinOne)) : coeff L (renameSumFinZeroFinOne F) = 0 := by
  rw [renameSumFinZeroFinOne_eq_rename]
  exact coeff_rename_eq_zero sumFinZeroToFinOne F hL

lemma constantCoeff_renameSumFinZeroFinOne {F : MvPowerSeries (Fin n ⊕ Fin 0) R} (hF : constantCoeff F = 0) : constantCoeff (renameSumFinZeroFinOne F) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_sumElim_X_inl_finZeroElim constantCoeff_sumElim_X_inl_finZeroElim hF

lemma map_renameSumFinZeroFinOne {S : Type u} [CommRing S] (h : R →+* S) (F : MvPowerSeries (Fin n ⊕ Fin 0) R) :
    map h (renameSumFinZeroFinOne F) = renameSumFinZeroFinOne (map h F) := by
  rw [renameSumFinZeroFinOne, map_subst hasSubst_sumElim_X_inl_finZeroElim, renameSumFinZeroFinOne]
  congr 1
  funext v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma subst_renameSumFinZeroFinOne {τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) R}
    {τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) R} (hτ : HasSubst τ)
    (hτ₀ : ∀ m, constantCoeff (τ₀ m) = 0) (he : ∀ m, τ (Sum.inl m) = renameSumFinZeroFinOne (τ₀ (Sum.inl m)))
    (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : subst τ (renameSumFinZeroFinOne F) = renameSumFinZeroFinOne (subst τ₀ F) := by
  rw [renameSumFinZeroFinOne, subst_comp_subst_apply hasSubst_sumElim_X_inl_finZeroElim hτ, renameSumFinZeroFinOne,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ₀) hasSubst_sumElim_X_inl_finZeroElim]
  congr 1
  funext v
  rcases v with a | a
  · simp only [Sum.elim_inl]
    rw [subst_X hτ, he]
    rfl
  · exact a.elim0

end

section
variable {Q : Type u} [NormedField Q] {n : ℕ}

lemma coeffNormLeOne_renameSumFinZeroFinOne {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : CoeffNormLeOne F) : CoeffNormLeOne (renameSumFinZeroFinOne F) := by
  intro L
  by_cases hL : L ∈ Set.range (Finsupp.mapDomain sumFinZeroToFinOne)
  · obtain ⟨K, rfl⟩ := hL
    have h1 := coeff_embDomain_renameSumFinZeroFinOne F K
    rw [Finsupp.embDomain_eq_mapDomain] at h1
    rw [show (⇑(⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ : Fin n ⊕ Fin 0 ↪ Fin n ⊕ Fin 1)) = sumFinZeroToFinOne from rfl] at h1
    rw [h1]
    exact hF K
  · rw [coeff_renameSumFinZeroFinOne_of_not_mem_range F hL, norm_zero]
    exact zero_le_one

end

end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

end SumFinZeroFinOneRename

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q Q' : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField Q'] [IsUltrametricDist Q']
  {n J : ℕ}

noncomputable def baseSeriesOfFlow (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (φ : Fin J → MvPowerSeries (Option (Fin J)) Q)
    (χ : Fin J → MvPowerSeries (Fin J) Q) (l : Fin J) : MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  subst (fun l' => subst (baseSeriesNegVarSubst Sy) (φ l')) (χ l)

lemma baseSeriesNegVarSubst_some (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (l : Fin J) : baseSeriesNegVarSubst Sy (some l) = renameSumFinZeroFinOne (Sy l) := rfl

lemma map_baseSeriesNegVarSubst (h : Q →+* Q') (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (o : Option (Fin J)) :
    map h (baseSeriesNegVarSubst Sy o) = baseSeriesNegVarSubst (fun l => map h (Sy l)) o := by
  cases o with
  | none => simp [baseSeriesNegVarSubst]
  | some l => rw [baseSeriesNegVarSubst_some, baseSeriesNegVarSubst_some, map_renameSumFinZeroFinOne]

lemma map_baseSeriesOfFlow (h : Q →+* Q') {Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    {φ : Fin J → MvPowerSeries (Option (Fin J)) Q} (hφ0 : ∀ l, constantCoeff (φ l) = 0)
    (χ : Fin J → MvPowerSeries (Fin J) Q) (l : Fin J) :
    map h (baseSeriesOfFlow Sy φ χ l) = baseSeriesOfFlow (fun l => map h (Sy l)) (fun l => map h (φ l)) (fun l => map h (χ l)) l := by
  have hsP : HasSubst (baseSeriesNegVarSubst Sy) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS0)
  have hsG : HasSubst fun l' => subst (baseSeriesNegVarSubst Sy) (φ l') := hasSubst_of_constantCoeff_zero fun l' =>
    constantCoeff_subst_eq_zero hsP (constantCoeff_baseSeriesNegVarSubst hS0) (hφ0 l')
  rw [baseSeriesOfFlow, map_subst hsG, baseSeriesOfFlow]
  congr 1; funext l'
  rw [map_subst hsP]
  congr 1; funext o
  exact map_baseSeriesNegVarSubst h Sy o

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

theorem subst_baseSeriesOfFlow (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Q)
    (τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) Q) (c : Q)
    (hτ₀0 : ∀ m, constantCoeff (τ₀ m) = 0) (hτc : ∀ v, constantCoeff (τ v) = 0)
    (hτl : ∀ m, τ (Sum.inl m) = renameSumFinZeroFinOne (τ₀ (Sum.inl m))) (hτr : τ (Sum.inr 0) = C c * X (Sum.inr 0))
    {Sy₁ Sy₂ : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS1 : ∀ l, constantCoeff (Sy₁ l) = 0)
    (hS2 : ∀ l, constantCoeff (Sy₂ l) = 0) {σ₀ : Fin J → MvPowerSeries (Fin J) Q}
    (hσ0 : ∀ l, constantCoeff (σ₀ l) = 0) (hst0 : ∀ l, subst τ₀ (Sy₁ l) = subst Sy₂ (σ₀ l))
    {φ₁ φ₂ : Fin J → MvPowerSeries (Option (Fin J)) Q} (hφ1 : ∀ l, constantCoeff (φ₁ l) = 0)
    (hφ2 : ∀ l, constantCoeff (φ₂ l) = 0) (hflow : ∀ l, subst (rescaledLineSubst c σ₀) (φ₁ l) = subst φ₂ (σ₀ l))
    (χ₁ : Fin J → MvPowerSeries (Fin J) Q) (hχ1 : ∀ l, constantCoeff (χ₁ l) = 0) (l : Fin J) :
    subst τ (baseSeriesOfFlow Sy₁ φ₁ χ₁ l) =
      subst (fun l' => subst (fun m => subst (baseSeriesNegVarSubst Sy₂) (φ₂ m)) (σ₀ l')) (χ₁ l) := by
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτc
  have hsP1 : HasSubst (baseSeriesNegVarSubst Sy₁) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS1)
  have hsP2 : HasSubst (baseSeriesNegVarSubst Sy₂) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS2)
  have hsω : HasSubst (rescaledLineSubst c σ₀) := hasSubst_of_constantCoeff_zero (constantCoeff_rescaledLineSubst c hσ0)
  have hsS2 : HasSubst Sy₂ := hasSubst_of_constantCoeff_zero hS2
  have hsφ2 : HasSubst φ₂ := hasSubst_of_constantCoeff_zero hφ2
  have hsG1 : HasSubst fun l' => subst (baseSeriesNegVarSubst Sy₁) (φ₁ l') := hasSubst_of_constantCoeff_zero fun l' =>
    constantCoeff_subst_eq_zero hsP1 (constantCoeff_baseSeriesNegVarSubst hS1) (hφ1 l')
  have hpsi : ∀ o, subst τ (baseSeriesNegVarSubst Sy₁ o) = subst (baseSeriesNegVarSubst Sy₂) (rescaledLineSubst c σ₀ o) := by
    intro o
    cases o with
    | none =>
      simp only [baseSeriesNegVarSubst, rescaledLineSubst, Option.elim]
      rw [← coe_substAlgHom (R := Q) hsτ, map_neg, coe_substAlgHom (R := Q) hsτ, subst_X hsτ, hτr,
        subst_mul hsP2, subst_C, subst_X hsP2]
      simp [baseSeriesNegVarSubst]
    | some l =>
      rw [baseSeriesNegVarSubst_some, subst_renameSumFinZeroFinOne hsτ hτ₀0 hτl, hst0]
      simp only [rescaledLineSubst, Option.elim]
      rw [subst_comp_subst_apply hasSubst_X_some hsP2, renameSumFinZeroFinOne, subst_comp_subst_apply hsS2 hasSubst_sumElim_X_inl_finZeroElim]
      congr 1; funext m
      rw [subst_X hsP2]; rfl
  have hb : ∀ F : MvPowerSeries (Option (Fin J)) Q,
      subst τ (subst (baseSeriesNegVarSubst Sy₁) F) = subst (baseSeriesNegVarSubst Sy₂) (subst (rescaledLineSubst c σ₀) F) := by
    intro F
    rw [subst_comp_subst_apply hsP1 hsτ, subst_comp_subst_apply hsω hsP2]
    congr 1; funext o; exact hpsi o
  rw [baseSeriesOfFlow, subst_comp_subst_apply hsG1 hsτ]
  congr 1; funext l'
  rw [hb, hflow, subst_comp_subst_apply hsφ2 hsP2]

end

section
variable {Q : Type u} [NormedField Q] {n : ℕ}

noncomputable def extendedCoordChange (τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) Q) (c : Q) :
    Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  Sum.elim (fun m => renameSumFinZeroFinOne (τ₀ (Sum.inl m))) fun _ => C c * X (Sum.inr 0)

variable {τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) Q} {c : Q}

lemma constantCoeff_extendedCoordChange (h0 : ∀ m, constantCoeff (τ₀ m) = 0) (v : Fin n ⊕ Fin 1) :
    constantCoeff (extendedCoordChange τ₀ c v) = 0 := by
  rcases v with m | a
  · exact constantCoeff_renameSumFinZeroFinOne (h0 _)
  · simp [extendedCoordChange]

lemma coeffNormLeOne_extendedCoordChange (hi : ∀ m, CoeffNormLeOne (τ₀ m)) (hc : ‖c‖ ≤ 1) (v : Fin n ⊕ Fin 1) : CoeffNormLeOne (extendedCoordChange τ₀ c v) := by
  classical
  rcases v with m | a
  · exact coeffNormLeOne_renameSumFinZeroFinOne (hi _)
  · intro I
    simp only [extendedCoordChange, Sum.elim_inr, coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]; exact hc
    · rw [mul_zero, norm_zero]; exact zero_le_one

lemma single_inl_eq_embDomain (b : Fin n) : (Finsupp.single (Sum.inl b) 1 : Fin n ⊕ Fin 1 →₀ ℕ) =
    Finsupp.embDomain ⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ (Finsupp.single (Sum.inl b) 1) := by
  rw [Finsupp.embDomain_single]; rfl

lemma single_inr_not_mem_range_mapDomain : (Finsupp.single (Sum.inr 0) 1 : Fin n ⊕ Fin 1 →₀ ℕ) ∉
    Set.range (Finsupp.mapDomain (sumFinZeroToFinOne (n := n))) := by
  rintro ⟨K, hK⟩
  have := congrArg (fun L => L (Sum.inr 0)) hK
  simp only [Finsupp.single_eq_same] at this
  rw [Finsupp.mapDomain_notin_range] at this
  · exact zero_ne_one this
  · rintro ⟨v, hv⟩
    rcases v with a | a
    · simp [sumFinZeroToFinOne] at hv
    · exact a.elim0

theorem norm_det_extendedCoordChange :
    ‖(Matrix.of fun l m => coeff (Finsupp.single m 1) (extendedCoordChange τ₀ c l)).det‖ =
      ‖(Matrix.of fun l m => coeff (Finsupp.single m 1) (τ₀ l)).det‖ * ‖c‖ := by
  classical
  let A : Matrix (Fin n) (Fin n) Q :=
    Matrix.of fun a b => coeff (Finsupp.single (Sum.inl b) 1) (τ₀ (Sum.inl a))
  let D : Matrix (Fin 1) (Fin 1) Q := Matrix.of fun _ _ => c
  have hM : (Matrix.of fun l m => coeff (Finsupp.single m 1) (extendedCoordChange τ₀ c l)) =
      Matrix.fromBlocks A 0 0 D := by
    ext l m
    rcases l with a | a <;> rcases m with b | b
    · rw [Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inl, A]
      rw [single_inl_eq_embDomain, coeff_embDomain_renameSumFinZeroFinOne]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inl]
      rw [Subsingleton.elim b 0]
      exact coeff_renameSumFinZeroFinOne_of_not_mem_range _ single_inr_not_mem_range_mapDomain
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inr, coeff_C_mul, coeff_X]
      rw [if_neg, mul_zero]
      intro h
      have := congrArg (fun L => L (Sum.inl b)) h
      simp at this
    · rw [Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inr, coeff_C_mul, coeff_X, D]
      rw [Subsingleton.elim b 0, if_pos rfl, mul_one]
  have hA : (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ₀ l)).det = A.det := by
    rw [← Matrix.det_reindex_self (Equiv.sumEmpty (Fin n) (Fin 0))]
    congr 1
  rw [hM, Matrix.det_fromBlocks_zero₂₁, hA, norm_mul, Matrix.det_unique D]
  rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
