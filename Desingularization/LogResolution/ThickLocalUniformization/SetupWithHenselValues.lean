module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.SetupWithInverseBase
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
public import Desingularization.LogResolution.ThickLocalUniformization.EvaluationAtBase
public import Desingularization.LogResolution.HahnFieldEmbeddings.HenselSolutions
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AdmissibleValueSubring
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ExtensionWithPointLetters
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationOver

@[expose] public section

section HenselFunctionValues

open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.AdditiveWords.HenselianValues Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)
universe u

section
variable {k₁ κ 𝒜 Y Ξ I : Type*} [Field k₁] [Field κ] [Algebra k₁ κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k₁ κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

def letterStep (α : Fin M → Fin N → κ) (s : κ) (y : Y) : ((I × Bool) × Fin M) ⊕ Bool → Y
  | .inl (l, j) => S.mv l (α j) y
  | .inr b => R.rho (if b then s else -s) y

theorem letterStep_inl (α : Fin M → Fin N → κ) (s : κ) (y : Y) (l : I × Bool) (j : Fin M) :
    letterStep R α s y (.inl (l, j)) = S.mv l (α j) y := rfl

theorem letterStep_inr (α : Fin M → Fin N → κ) (s : κ) (y : Y) (b : Bool) :
    letterStep R α s y (.inr b) = R.rho (if b then s else -s) y := rfl

theorem evalShape_cons (x : ((I × Bool) × Fin M) ⊕ Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Y) :
    S.evalShape R (x :: l) α s y = S.evalShape R l α s (letterStep R α s y x) := rfl

theorem isLegalShape_of_cons {x : ((I × Bool) × Fin M) ⊕ Bool} {l : List (((I × Bool) × Fin M) ⊕ Bool)}
    {α : Fin M → Fin N → κ} {s : κ} {y : Y} (h : S.IsLegalShape R (x :: l) α s y) :
    S.IsLegalShape R l α s (letterStep R α s y x) := by
  intro p q l' j e
  have := h (x :: p) q l' j (by rw [e]; rfl)
  rwa [evalShape_cons] at this

theorem move_false_eq_toFun_neg (y : Y) (a : Fin N → κ) (ha : S.IsLegal y a) :
    S.mv (i₀, false) a y = R.rho (-(a j₀)) y := by
  set y' := R.rho (-(a j₀)) y
  have hxi : S.xi y' = S.xi y := R.rho_xi _ _
  have ha' : S.IsLegal y' a := ha.of_index_eq hxi
  have h1 : S.mv (i₀, true) a y' = y := by
    rw [R.rho_mv y' a ha', ← R.rho_add, add_neg_cancel, R.rho_zero]
  have h2 := S.mv_inv i₀ true a y' ha'
  rw [h1] at h2
  exact h2

end

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}

def toResidueFieldOfPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q →+* residueFieldOfPoint h where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ofResidueFieldOfPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) : residueFieldOfPoint h →+* Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isGenericOver_fieldRange_iff_algebraicIndependent {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) {J : Type*} {a : J → κ} :
    Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage Q) a ↔ AlgebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) a :=
  (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (residueFieldOfPoint h)).trans ⟨algebraicIndependent_of_ringHom_compat (toResidueFieldOfPoint h) fun _ => rfl, algebraicIndependent_of_ringHom_compat (ofResidueFieldOfPoint h) fun _ => rfl⟩

noncomputable def residueSubfieldOver {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ P₀) {n : ℕ} (α₀ : Fin n → κ) :
    IntermediateField ι₀.fieldRange κ :=
  (residueBound P₀ α₀).toSubfield.toIntermediateField fun c =>
    (le_sup_left : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ ≤ residueBound P₀ α₀) (mem_residueIntermediateField_of_mem_fieldRange h (c : κ) c.2)

theorem residueBound_subset_closure (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) {n : ℕ} (α₀ : Fin n → κ) :
    (residueBound P₀ α₀ : Set κ) ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) := by
  have h1 : ∀ c ∈ Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀,
      c ∈ (IntermediateField.adjoin ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀)).restrictScalars k := fun c hc =>
    (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin ι₀.fieldRange _ hc)
  have h : residueBound P₀ α₀ ≤ (IntermediateField.adjoin ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀)).restrictScalars k :=
    sup_le (fun c hc => h1 c (Or.inl hc)) (IntermediateField.adjoin_le_iff.2 fun c hc => h1 c (Or.inr hc))
  exact subset_trans (SetLike.coe_subset_coe.2 h) (Desingularization.AbsorbingWords.adjoin_subset_algebraicMatroid_closure (k := ι₀.fieldRange) _)

end

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}
  {v : AbsoluteValue K ℝ} {I : Type*} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem exists_moveChain_evalShape_of_hasResidueMap (hc : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.IsAttachedSystem T S) {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP₀g : HasResidueMap ι₀ P₀) (α₀ : Fin (M * N) → κ)
    (dv : Fin N → κ) (hdv : ∀ y : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀, S.L (S.xi y) ≤ residueSubfieldOver hP₀g α₀ → S.IsLegal y dv) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg : HasResidueMap ι₀ Q),
    S.IsLegalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (pointClass v Q hQ hg) →
    S.L (S.xi (pointClass v Q hQ hg)) ≤ residueSubfieldOver hP₀g α₀ →
    ∃ (Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg' : HasResidueMap ι₀ Q'),
      pointClass v Q' hQ' hg' = S.evalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (pointClass v Q hQ hg) ∧
      S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ ∧ MoveChain T i₀ α₀ dv (IsOverWithResidueIn (v := v) P₀ α₀) l Q Q'
  | [], Q, hQ, hg, _, hL => ⟨Q, hQ, hg, rfl, hL, rfl⟩
  | x :: l, Q, hQ, hg, hleg, hL => by
    have hok : ∀ Q' (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg' : HasResidueMap ι₀ Q'), S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ →
        IsOverWithResidueIn (v := v) P₀ α₀ Q' := fun Q' hQ' hg' h => ⟨hQ', fun c hc' => by
      rw [← hc.2.1 Q' hQ' hg'] at hc'; exact h hc'⟩
    have hleg' := isLegalShape_of_cons R hleg
    rw [evalShape_cons]
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · have hl0 : S.IsLegal (pointClass v Q hQ hg) fun m => α₀ (finProdFinEquiv (j, m)) := by
        have := hleg [] l (i, b) j rfl
        exact this
      have hl1 : S.IsLegal (pointClass v Q hQ hg) fun m => (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ (finProdFinEquiv (j, m)))).coeff 0 := by
        simpa only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] using hl0
      obtain ⟨Q', hQ', hg', hmv, hcl⟩ := hc.2.2.2.2 i b Q hQ hg
        (fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ (finProdFinEquiv (j, m)))) (fun m => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) hl1
      simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] at hcl
      have hL' : S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ := by
        rw [← hcl]
        refine (S.L_mv (i, b) _ (pointClass v Q hQ hg) hl0).trans (sup_le hL ?_)
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨m, rfl⟩
        exact le_sup_right (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩)
      rw [letterStep_inl, hcl] at hleg'
      obtain ⟨Q'', hQ'', hg'', e, hL'', hch⟩ := exists_moveChain_evalShape_of_hasResidueMap hc hP₀g α₀ dv hdv l Q' hQ' hg' hleg' hL'
      exact ⟨Q'', hQ'', hg'', e.trans (by rw [letterStep_inl, hcl]), hL'', Q', hok Q' hQ' hg' hL', hmv, hch⟩
    · have hl0 : S.IsLegal (pointClass v Q hQ hg) dv := hdv _ hL
      have hl1 : S.IsLegal (pointClass v Q hQ hg) fun m => (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)).coeff 0 := by
        simpa only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] using hl0
      obtain ⟨Q', hQ', hg', hmv, hcl⟩ := hc.2.2.2.2 i₀ b Q hQ hg (fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (dv m))
        (fun m => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) hl1
      simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] at hcl
      have hrho : S.mv (i₀, b) dv (pointClass v Q hQ hg) = R.rho (if b then dv j₀ else -dv j₀) (pointClass v Q hQ hg) := by
        cases b
        · exact move_false_eq_toFun_neg R _ dv hl0
        · exact R.rho_mv _ dv hl0
      have hL' : S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ := by
        rw [← hcl, hrho, R.rho_xi]; exact hL
      rw [letterStep_inr, ← hrho, hcl] at hleg'
      obtain ⟨Q'', hQ'', hg'', e, hL'', hch⟩ := exists_moveChain_evalShape_of_hasResidueMap hc hP₀g α₀ dv hdv l Q' hQ' hg' hleg' hL'
      exact ⟨Q'', hQ'', hg'', e.trans (by rw [letterStep_inr, ← hrho, hcl]), hL'', Q', hok Q' hQ' hg' hL', hmv,
        hch⟩

end

section
variable {k g K : Type*} [Field k] [Field g] [Field K] [Algebra k K] [Algebra g K] {v : AbsoluteValue K ℝ}

theorem norm_sub_le_of_isTransformedEmbedding {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F] {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) {θ : ℝ} (hθ : ∀ c : g, ‖T.Φ (T.ι (algebraMap g K c)) - T.ι (algebraMap g K c)‖ ≤ θ)
    {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F} (h : T.IsTransformedEmbedding b a Q Q') (c : g) :
    ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ θ := by
  obtain ⟨j, h1, h2, -, h4⟩ := h
  rw [h4, ← h2, ← map_sub, h1]
  cases b
  · show ‖T.Φ.symm _ - _‖ ≤ θ
    rw [← T.norm_Φ, map_sub, AlgEquiv.apply_symm_apply, norm_sub_rev]
    exact hθ c
  · exact hθ c

end

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k K] [Algebra g K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {i₀ : I} {M : ℕ} {α₀ : Fin (M * N) → κ}
  {dv : Fin N → κ} {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop}

theorem exists_norm_sub_le_of_moveChain (hθ : ∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g,
      ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), MoveChain T i₀ α₀ dv OK l Q Q' →
      ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ θ
  | [], Q, Q', h => ⟨0, zero_lt_one, fun c => by rw [show Q' = Q from h, sub_self, norm_zero]⟩
  | x :: l, Q, Q', ⟨Q₁, _, hs, hc⟩ => by
    obtain ⟨θ₁, h1, hθ₁⟩ := exists_norm_sub_le_of_moveChain hθ l Q₁ Q' hc
    have h2 : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖Q₁ (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ θ := by
      rcases x with ⟨⟨i, b⟩, j⟩ | b
      · obtain ⟨θ, hθ1, hθc⟩ := hθ i
        exact ⟨θ, hθ1, fun c => norm_sub_le_of_isTransformedEmbedding (T i) hθc hs c⟩
      · obtain ⟨θ, hθ1, hθc⟩ := hθ i₀
        exact ⟨θ, hθ1, fun c => norm_sub_le_of_isTransformedEmbedding (T i₀) hθc hs c⟩
    obtain ⟨θ₂, h2, hθ₂⟩ := h2
    refine ⟨max θ₁ θ₂, max_lt h1 h2, fun c => ?_⟩
    have e : Q' (algebraMap g K c) - Q (algebraMap g K c) =
        (Q' (algebraMap g K c) - Q₁ (algebraMap g K c)) + (Q₁ (algebraMap g K c) - Q (algebraMap g K c)) := by
      ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hθ₁ c) (hθ₂ c))

end

theorem map_mem_of_isClosed_of_norm_sub_le {g F : Type u} [Field g] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {p e : ℕ}
    [Fact p.Prime] [CharP g p] (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (π χ : g →+* F) (hπ : ∀ c, ‖π c‖ ≤ 1)
    (hχ : ∀ c, ‖χ c‖ ≤ 1) {θ : ℝ} (hθ : θ < 1) (hcl : ∀ c, ‖χ c - π c‖ ≤ θ) (𝒯 : Subring F)
    (hT : IsClosed (𝒯 : Set F)) (hπT : ∀ c, π c ∈ 𝒯) (hs : ∀ b, χ (tay.s b) ∈ 𝒯) (c : g) : χ c ∈ 𝒯 := by
  have : CharP F p := charP_of_injective_ringHom π.injective p
  set σ : Fin e → F := fun b => χ (tay.s b) - π (tay.s b) with hσ
  set r : ℝ := max θ 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt hθ one_pos
  have hrσ : ∀ b, ‖σ b‖ ≤ r := fun b => (hcl _).trans (le_max_left _ _)
  have hχ'c := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.norm_taylorHom_sub_le tay π σ hπ r hr0 hr1 hrσ
  have hχ'1 : ∀ c, ‖Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c‖ ≤ 1 := fun c => by
    have e : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c =
        (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c - π c) + π c := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hχ'c c).trans hr1.le) (hπ c))
  have hEq : χ = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorUniqueness.eq_of_eq_on_pBasis_of_norm_sub_le_decidableEq p tay.s tay.pb _ χ hχ'1 hχ
      (fun b => by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom_pBasis]; simp only [hσ]; ring) r hr1 fun c => by
        have e : χ c - Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c =
            (χ c - π c) + -(Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c - π c) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hcl c).trans (le_max_left _ _)) ?_)
        rw [norm_neg]; exact hχ'c c
  rw [hEq, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom_apply]
  refine tsum_mem hT fun n => ?_
  simp only [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorTerm, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.monomialValue]
  exact 𝒯.mul_mem (hπT _) (Subring.prod_mem _ fun b _ => Subring.pow_mem _ (𝒯.sub_mem (hs b) (hπT _)) _)

theorem coeff_zero_apply_eq_of_mem_grTrivialAut {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : g ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {z : Desingularization.AbsorbingWords.RealHahnSeries κ} (hz : ‖z‖ ≤ 1) : (g z).coeff 0 = z.coeff 0 := by
  by_cases z0 : z = 0
  · rw [z0, map_zero]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one ((hg z z0).trans_le hz)

theorem henselFunctionValueMem : HenselFunctionValueMem.{u} := fun G h1 h2 _ _ _ _ _ hf Q a b s c d =>
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership.apply_mem_admissibleValueSubring G h1 h2 hf Q a b s c d

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra g K]
  [Algebra k K] [Algebra k κ] {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {I : Type*} {N : ℕ} {E : I → Type u}
  [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {i₀ : I} {M : ℕ} {dv : Fin N → κ} [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem integralValuesMem_of_moveChain (G : GaussPointContext k κ v v' (M * N)) (hG : G.γg = (algebraMap g K).fieldRange) (hγ : PushedBall.IsFFiniteSubfield G.γg)
    (hle : G.γg.toSubring ≤ v'.integer) (hH : ∀ i, (T i).HasHenselPresentationOver v' G.γg)
    (hθ : ∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ)
    (ρ ρi : PushedBall.ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (hgr : ρ.gr = G.γg ∧ ρi.gr = G.γg) {j₀ : Fin N}
    (hρ : ∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then ρ else ρi).act Q ![a' j₀]) (hdv : dv j₀ = G.t₀) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
      MoveChain T i₀ G.α₀ dv (IsOverWithResidueIn (v := v) G.P₀ G.α₀) l Q Q' → IsOverWithResidueIn (v := v) G.P₀ G.α₀ Q →
        G.IntegralValuesMem Q → G.IsUniformlyLinkedOnGround Q → G.IntegralValuesMem Q'
  | [], Q, Q', h, _, hg, _ => by rw [h]; exact hg
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩, hQ, hg, hl => by
    have h1 : MoveChain T i₀ G.α₀ dv (IsOverWithResidueIn (v := v) G.P₀ G.α₀) [x] Q Q₁ := ⟨Q₁, hOK₁, hs, rfl⟩
    have hl₁ : G.IsUniformlyLinkedOnGround Q₁ := by
      obtain ⟨θ₁, a₁, b₁⟩ := exists_norm_sub_le_of_moveChain (g := g) hθ [x] Q Q₁ h1
      obtain ⟨θ₂, a₂, b₂⟩ := hl
      refine ⟨max θ₁ θ₂, max_lt a₁ a₂, fun c hc' => ?_⟩
      have hc'' := hc'
      rw [hG] at hc''
      obtain ⟨c₀, rfl⟩ := hc''
      have e : Q₁ (algebraMap g K c₀) - G.P₀ (algebraMap g K c₀) =
          (Q₁ (algebraMap g K c₀) - Q (algebraMap g K c₀)) + (Q (algebraMap g K c₀) - G.P₀ (algebraMap g K c₀)) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (b₁ c₀) (b₂ _ hc'))
    refine integralValuesMem_of_moveChain G hG hγ hle hH hθ ρ ρi hgr hρ hdv l Q₁ Q' hc hOK₁ ?_ hl₁
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact G.integralValuesMem_of_isTransformedEmbedding henselFunctionValueMem hγ hle (T i) (hH i) b hQ.1 hg hl (fun f hf => hQ.2 ⟨f, hf, rfl⟩)
        (fun m => finProdFinEquiv (j, m)) hs
    · have e := hρ b _ Q Q₁ hQ.1 hs
      simp only [hdv] at e
      rw [e]
      refine G.integralValuesMem_act henselFunctionValueMem hγ hle _ ?_ hQ.1 hg hl
      cases b
      · exact hgr.2
      · exact hgr.1
end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves

end HenselFunctionValues

section SetupWithHenselValuesDefs

open Set MvPolynomial
open scoped NNReal
namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
universe u x

def ExistsSetupWithHenselValues : Prop :=
  ∀ (k g K κ : Type u) [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
    [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType g K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) → (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
      (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n), Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.IsAttachedSystem T S →
      (∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g,
        ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ) →
      (∀ i, (T i).HasHenselPresentationOver v' (algebraMap g K).fieldRange) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), PreservesResidueClass ρ → PreservesResidueClass ρi →
      ρ.gr = (algebraMap g K).fieldRange → ρi.gr = (algebraMap g K).fieldRange →
      (∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      (∃ P₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v, HasResidueMap ι₀ P₀) →
      ∃ (St : ClassMapData S R sh) (U₀ : MvPolynomial (Fin (M * N)) v'.integer)
        (_ : St.Ũ = map v'.integer.subtype U₀) (B' : GaussBase k κ v (rename Fin.castSucc St.Ũ))
        (A : Finset K), B'.P₀ = St.B.P₀ ∧ B'.c₀ = St.B.c₀ ∧ IsIntegralGeneratingSet v' g A ∧
        (∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
          IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f)) ∧
        (∀ Q c (h : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) Q c),
          (∀ h' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.pointOf h) c, B'.pointOf h' = Q) ∧
          ∀ h' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.pointOf h) c, St.B.pointOf h' = Q) ∧
        (∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
            (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
          St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f) ∧
        (∀ b, algebraMap g K (tay.s b) ∈ A) ∧
        (∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖St.B.W₀ (algebraMap g K c) - St.B.P₀ (algebraMap g K c)‖ ≤ θ) ∧
        ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B'.W₀ (algebraMap g K c) - St.B.P₀ (algebraMap g K c)‖ ≤ θ

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains

end SetupWithHenselValuesDefs

open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.HenselianValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves
universe u x

theorem existsSetupWithHenselValues : ExistsSetupWithHenselValues.{u, x} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ e tay ι₀ hcard v v' hv hvg I N n E _ _ _ T S hc hθ hH i₀ j₀ R ρ ρi _ _ hgr1 hgr2
    hρ M sh hbal hsh hZ
  classical
  have hgr := And.intro hgr1 hgr2
  obtain ⟨P₀, hP₀, hP₀g⟩ := hZ
  have : CharP g p := charP_of_injective_algebraMap (algebraMap k g).injective p
  simp only [Cardinal.lift_id] at hcard
  have hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ := by
    have hκ : Cardinal.aleph0 < Cardinal.mk κ := (le_max_right _ _).trans_lt hcard
    have e1 : Cardinal.mk ι₀.fieldRange ≤ Cardinal.mk K :=
      Cardinal.mk_le_of_injective (f := fun c => algebraMap g K ((AlgEquiv.ofInjectiveField ι₀).symm c))
        fun a b hab => (AlgEquiv.ofInjectiveField ι₀).symm.injective ((algebraMap g K).injective hab)
    exact not_isRkFinite_univ_of_card_lt hκ (e1.trans_lt ((le_max_left _ _).trans_lt hcard))
  have hFieldEqResidueImage : (S.L (S.xi (pointClass v P₀ hP₀ hP₀g)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage P₀ := hc.2.1 P₀ hP₀ hP₀g
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.residueFieldImage P₀) := by rw [← hFieldEqResidueImage]; exact S.L_fin _
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB (Fin (M * N) ⊕ Fin N)
  set α₀ : Fin (M * N) → κ := w ∘ Sum.inl
  set dv : Fin N → κ := w ∘ Sum.inr
  have hgenB : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi (pointClass v P₀ hP₀ hP₀g))) fun i j => α₀ (finProdFinEquiv (i, j)) := by
    have := hw.comp (fun x : Fin M × Fin N => Sum.inl (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    rw [Desingularization.AbsorbingWords.IsGenericFamilyOver, hFieldEqResidueImage]; exact this
  obtain ⟨hall, -⟩ := hsh _ _ hgenB
  obtain ⟨hleg, hxi⟩ := hall (dv j₀)
  have hw' : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) dv := by
    have := (Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hB (a := α₀) (b := dv)).1 (by rwa [Sum.elim_comp_inl_inr])
    exact this.2
  have hB' : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) := hB.union (Desingularization.AbsorbingWords.isRkFinite_range _ α₀)
  have hdv : ∀ y : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀, S.L (S.xi y) ≤ Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.residueSubfieldOver hP₀g α₀ → S.IsLegal y dv := fun y hy =>
    S.isLegal_of_isGenericOver hw' hB' (subset_trans hy (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.residueBound_subset_closure (ι₀ := ι₀) P₀ α₀))
  have hL0 : S.L (S.xi (pointClass v P₀ hP₀ hP₀g)) ≤ Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.residueSubfieldOver hP₀g α₀ := fun c hc' => by
    have : c ∈ Desingularization.AbsorbingWords.residueFieldImage P₀ := by rw [← hFieldEqResidueImage]; exact hc'
    exact le_sup_left (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) this
  obtain ⟨W₀, hW₀, hW₀g, hcl, -, hch⟩ := Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_moveChain_evalShape_of_hasResidueMap R hc hP₀g α₀ dv hdv sh P₀ hP₀ hP₀g hleg hL0
  have hsg : Desingularization.AbsorbingWords.SameGraded P₀ W₀ := by
    have h1 : S.xi (pointClass v W₀ hW₀ hW₀g) = S.xi (pointClass v P₀ hP₀ hP₀g) := by rw [hcl]; exact hxi
    have h2 := congrArg Subtype.val h1
    rw [hc.1, hc.1] at h2
    exact (Quotient.exact h2).symm
  have hgauss : Desingularization.AbsorbingWords.IsGaussPoint P₀ (constParams α₀ (dv j₀)) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (norm_constParams_le_one α₀ (dv j₀)) ?_
    let gi : Fin (M * N + 1) → Fin (M * N) ⊕ Fin N := fun i => Fin.lastCases (Sum.inr j₀) Sum.inl i
    have hgi : Function.Injective gi := by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp_all [gi]
    have e : (fun i => (constParams α₀ (dv j₀) i).coeff 0) = w ∘ gi := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [gi, constParams_last, dv]
      | cast i => simp [gi, constParams_castSucc, α₀]
    rw [e]
    exact (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.isGenericOver_fieldRange_iff_algebraicIndependent hP₀g).1 (hw.comp gi hgi)
  have hgen' : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀) (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) := by
    have e : (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) = fun i => (constParams α₀ (dv j₀) i).coeff 0 := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [constParams_last]
      | cast i => simp [constParams_castSucc]
    rw [e]
    exact (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.isGenericOver_fieldRange_iff_algebraicIndependent hP₀g).2 (Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint hgauss)
  have hPv' : ∀ f, ‖P₀ f‖ = v' f := fun f => (hP₀ f).trans (hv f)
  let G : GaussPointContext k κ v v' (M * N) := ⟨P₀, α₀, dv j₀, hv, hPv', hgauss, (algebraMap g K).fieldRange⟩
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hγ : PushedBall.IsFFiniteSubfield G.γg := by
    have := ρ.gr_ok.1
    rw [hgr.1] at this
    exact this
  have hle : G.γg.toSubring ≤ v'.integer := by
    rintro _ ⟨c, rfl⟩
    have := hvg c; rw [hv] at this
    show v' _ ≤ 1
    exact_mod_cast this
  have hL₀ : G.IsUniformlyLinkedOnGround P₀ := ⟨0, zero_lt_one, fun c _ => by show ‖P₀ c - P₀ c‖ ≤ 0; rw [sub_self, norm_zero]⟩
  have hOK₀ : IsOverWithResidueIn (v := v) P₀ α₀ P₀ := ⟨hP₀, fun c hc' => by
    rw [← hFieldEqResidueImage] at hc'; exact hL0 hc'⟩
  have hG₀ : G.IntegralValuesMem P₀ := fun f hf => by
    have hf' : v' f ≤ 1 := by have h := hf; rw [hv] at h; exact_mod_cast h
    exact G.basePoint_mem ⟨f, hf'⟩
  have hGW : G.IntegralValuesMem W₀ := Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.integralValuesMem_of_moveChain (g := g) G rfl hγ hle hH hθ ρ ρi hgr hρ (dv := dv) rfl sh P₀ W₀ hch hOK₀ hG₀ hL₀
  let w' : Fin (M * N + N) → κ := w ∘ finSumFinEquiv.symm
  have hgw : Desingularization.AbsorbingWords.IsGaussPoint P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w' i) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
    simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.isGenericOver_fieldRange_iff_algebraicIndependent hP₀g).1 (hw.comp _ finSumFinEquiv.symm.injective)
  obtain ⟨γ, hγG, hγP, hγw⟩ := exists_grTrivialAut_comp_eq w' hgw hsg
  have hγn : ∀ x, ‖γ x‖ = ‖x‖ := Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hγG
  have hγα : ∀ i, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := fun i => by
    have := hγw (Fin.castAdd N i)
    simpa [w', α₀] using this
  have hγd : ∀ m, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) = Desingularization.AbsorbingWords.RealHahnSeries.C (dv m) := fun m => by
    have := hγw (Fin.natAdd (M * N) m)
    simpa [w', dv] using this
  have hγi : γ.symm ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).inv_mem hγG
  have hγin : ∀ x, ‖γ.symm x‖ = ‖x‖ := Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hγi
  have hγiα : ∀ i, γ.symm (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := fun i => by
    conv_lhs => rw [← hγα i]
    exact γ.symm_apply_apply _
  have hγid : ∀ m, γ.symm (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) = Desingularization.AbsorbingWords.RealHahnSeries.C (dv m) := fun m => by
    conv_lhs => rw [← hγd m]
    exact γ.symm_apply_apply _
  have hγPc : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀ = W₀ := AlgHom.ext hγP
  have hγW : (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W₀ = P₀ := by
    rw [← hγPc]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  set W₀' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀ with hW₀'
  have hOKmap : ∀ Q, IsOverWithResidueIn (v := v) P₀ α₀ Q → IsOverWithResidueIn (v := v) P₀ α₀ ((γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) :=
    fun Q hQ => ⟨fun f => (hγin _).trans (hQ.1 f), fun c ⟨f, hf, e⟩ => by
      have hf' : ‖Q f‖ ≤ 1 := by rw [← hγin]; exact hf
      refine hQ.2 ⟨f, hf', ?_⟩
      rw [e]; exact Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.coeff_zero_apply_eq_of_mem_grTrivialAut hγi hf'⟩
  have hch' : MoveChain T i₀ α₀ dv (IsOverWithResidueIn (v := v) P₀ α₀) (invWord sh) P₀ W₀' := by
    have := moveChain_map γ.symm hγin hγiα hγid hOKmap _ _ _ (moveChain_invWord sh P₀ W₀ hOK₀ hch)
    rwa [hγW] at this
  have hGW' : G.IntegralValuesMem W₀' := Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.integralValuesMem_of_moveChain (g := g) G rfl hγ hle hH hθ ρ ρi hgr hρ (dv := dv) rfl _ P₀ W₀' hch' hOK₀ hG₀ hL₀
  have hW₀'Z : W₀' ∈ Desingularization.AbsorbingWords.pointsOver k κ v := fun f => (hγin _).trans (hP₀ f)
  obtain ⟨A₁, hA₁, hgen₁⟩ := exists_finset_le_one_eq_div_adjoin g K v
  set A₀ : Finset K := A₁ ∪ Finset.univ.image (fun b => algebraMap g K (tay.s b)) with hA₀def
  have hsA : ∀ b, algebraMap g K (tay.s b) ∈ A₀ := fun b =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hA₀ : ∀ a ∈ A₀, v a ≤ 1 := fun a ha => by
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hA₁ a ha
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
      rw [← hP₀ _]; exact (hP₀g _).1
  have hgen : ∀ z : K, ∃ a ∈ Algebra.adjoin g (A₀ : Set K), ∃ b ∈ Algebra.adjoin g (A₀ : Set K),
      b ≠ 0 ∧ z = a / b := fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen₁ z
    have hm : Algebra.adjoin g (A₁ : Set K) ≤ Algebra.adjoin g (A₀ : Set K) :=
      Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left)
    exact ⟨a, hm ha, b, hm hb, hb0, rfl⟩
  obtain ⟨U₀, hU, hallU⟩ := G.exists_common_isAdmissibleDenominator (A₀.image W₀ ∪ A₀.image W₀') (fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW a (hA₀ a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW' a (hA₀ a ha))
  set Ũ : MvPolynomial (Fin (M * N)) K := map v'.integer.subtype U₀ with hŨ
  have hUe : rename Fin.castSucc Ũ = map v'.integer.subtype (rename Fin.castSucc U₀) :=
    (map_rename _ _ _).symm
  have hnormU : ‖evalAt P₀ (constParams α₀ (dv j₀)) (rename Fin.castSucc Ũ)‖ = 1 := by
    have := G.evalAtBase_rename_eq_evalAt_map U₀; rw [← this]; exact hU
  have adm : LetterSetup.IsAdmissible v (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) := ⟨hP₀, norm_constParams_le_one α₀ (dv j₀), hnormU⟩
  have memT : ∀ x ∈ A₀.image W₀ ∪ A₀.image W₀',
      x ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := hallU x hx
    exact ClosureEvaluation.apply_pointAway_mem_rangeClosure hv hUe adm hgauss hg
  have hground : ∀ W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, W ∈ Desingularization.AbsorbingWords.pointsOver k κ v →
      (∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖W (algebraMap g K c) - P₀ (algebraMap g K c)‖ ≤ θ) →
      (∀ b, W (algebraMap g K (tay.s b)) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) →
      ∀ c : g, W (algebraMap g K c) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) :=
    fun W hW ⟨θ, hθ1, hθc⟩ hs c =>
      Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.map_mem_of_isClosed_of_norm_sub_le tay ((P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) ((W : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K))
        (fun c => (hP₀g c).1)
        (fun c => show ‖W (algebraMap g K c)‖ ≤ 1 from ((hW _).trans (hP₀ _).symm).trans_le (hP₀g c).1)
        hθ1 hθc _ (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _)
        (fun c => show P₀ (algebraMap g K c) ∈ _ by
          have := evalAt_mem_rangeClosure P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero (C (algebraMap g K c))
          rwa [evalAt_C] at this)
        hs c
  have hfrac : ∀ W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ a ∈ A₀, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀
      (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) →
      (∀ c : g, W (algebraMap g K c) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) →
      ∀ z : K, ∃ a b : K,
      W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b :=
    fun W hWA hWg z => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen z
      have hle : ∀ y ∈ Algebra.adjoin g (A₀ : Set K),
          W y ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun y hy => by
        induction hy using Algebra.adjoin_induction with
        | mem y hy => exact hWA y hy
        | algebraMap c => exact hWg c
        | add y z _ _ hy hz => rw [map_add]; exact Subring.add_mem _ hy hz
        | mul y z _ _ hy hz => rw [map_mul]; exact Subring.mul_mem _ hy hz
      exact ⟨a, b, hle a ha, hle b hb, hb0, rfl⟩
  have hWA : ∀ a ∈ A₀, W₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun a ha =>
    memT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ ha))
  have hWA' : ∀ a ∈ A₀, W₀' a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun a ha =>
    memT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' ha))
  have frac := hfrac W₀ hWA (hground W₀ hW₀ (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ sh P₀ W₀ hch) fun b => hWA _ (hsA b))
  have frac' := hfrac W₀' hWA'
    (hground W₀' hW₀'Z (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ (invWord sh) P₀ W₀' hch') fun b => hWA' _ (hsA b))
  let B : LetterSetup.GaussBase k κ v (rename Fin.castSucc Ũ) :=
    { P₀ := P₀, c₀ := constParams α₀ (dv j₀), adm := adm, gauss := hgauss, W₀ := W₀, sg := hsg,
      frac := frac }
  let St : ClassMapData S R sh := ⟨Ũ, B, α₀, dv j₀, rfl, hP₀, hW₀, hP₀g, hW₀g, hgen', hcl⟩
  have sg' : Desingularization.AbsorbingWords.SameGraded P₀ W₀' := fun f hf => hγi (P₀ f) ((map_ne_zero _).2 hf)
  let B' := withEndPoint B W₀' sg' frac'
  have hc₀ : ∀ i, γ (B.c₀ i) = B.c₀ i := fun i => by
    induction i using Fin.lastCases with
    | last => show γ (constParams α₀ (dv j₀) _) = constParams α₀ (dv j₀) _; rw [constParams_last]; exact hγd j₀
    | cast i => show γ (constParams α₀ (dv j₀) _) = constParams α₀ (dv j₀) _; rw [constParams_castSucc]; exact hγα i
  have hγW' : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W₀' = P₀ := AlgHom.ext fun f => γ.apply_symm_apply _
  obtain ⟨hb1, hb2⟩ := pointOf_endPoint_eq_basePoint_of_isometry B W₀' sg' frac' γ hγn hc₀ hγPc hγW'
  refine ⟨St, U₀, rfl, B', A₀, rfl, rfl, ⟨fun a ha => ?_, hgen⟩, fun f hf => ⟨?_, ?_⟩,
    fun Q c h => ⟨fun h' => pointOf_withEndPoint_pointOf B W₀' sg' frac' hb1 h h',
      fun h' => pointOf_withEndPoint_pointOf B' W₀ hsg frac hb2 h h'⟩, ?_, hsA, Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ sh P₀ W₀ hch,
    Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ (invWord sh) P₀ W₀' hch'⟩
  · have := hA₀ a ha; rw [hv] at this; exact_mod_cast this
  · exact hallU _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ hf))
  · exact hallU _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' hf))
  · intro f hχ hΦ
    choose χ hχ using hχ
    obtain ⟨e1, e2⟩ := moveChain_mul_wordWeight_eq (OK := IsOverWithResidueIn (v := v) P₀ α₀) (fun Q hQ => hQ.1) hχ hΦ sh P₀ W₀ hP₀ hch
    rw [← wordWeight_true_eq_false_of_isBalancedWord χ α₀ hbal] at e1
    have hW : W₀ f = P₀ f := by
      by_cases f0 : f = 0
      · rw [f0, map_zero, map_zero]
      · exact mul_right_cancel₀ (e2 f0) e1
    refine ⟨hW, ?_⟩
    have h1 : γ (P₀ f) = P₀ f := (hγP f).trans hW
    show γ.symm (P₀ f) = P₀ f
    calc γ.symm (P₀ f) = γ.symm (γ (P₀ f)) := by rw [h1]
      _ = P₀ f := γ.symm_apply_apply _

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
