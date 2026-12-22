module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealStability
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorMapBall

@[expose] public section

section BoundedMove

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]

theorem gaussNorm_eq_fam_gaussNorm (u : SeminormPoint k K) (F : MvPowerSeries σ K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u F = BallFamilies.gaussNorm u.v F := rfl

theorem hasCoeffsIn_mul {z : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => z.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_add {z : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact z.add_mem (hF _) (hG _)

variable {z : Subalgebra k K} {u : SeminormPoint k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)

def IsBoundedMove (z : Subalgebra k K) (u : SeminormPoint k K) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (t : ℝ) (x : K) : Prop :=
  HasCoeffsIn (z : Set K) (τ x) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u (τ x) ≤ t

theorem gaussNorm_nonneg_of_hasCoeffsIn (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : 0 ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u F :=
  (FC.gauss.le_gaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hF).2.2

theorem gaussNorm_le_one_of_hasCoeffsIn (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u F ≤ 1 :=
  (FC.gauss.le_gaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hF).2.1

theorem isBoundedMove_one_of_hasCoeffsIn (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {x : K} (hx : HasCoeffsIn (z : Set K) (τ x)) : IsBoundedMove z u τ 1 x :=
  ⟨hx, gaussNorm_le_one_of_hasCoeffsIn FC hu hx⟩

theorem isBoundedMove_mono {t t' : ℝ} (h : t ≤ t') {x : K} (hx : IsBoundedMove z u τ t x) : IsBoundedMove z u τ t' x := ⟨hx.1, hx.2.trans h⟩

theorem isBoundedMove_mul (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {t t' : ℝ} {x y : K} (hx : IsBoundedMove z u τ t x)
    (hy : IsBoundedMove z u τ t' y) : IsBoundedMove z u τ (t * t') (x * y) := by
  refine ⟨by rw [map_mul]; exact hasCoeffsIn_mul hx.1 hy.1, ?_⟩
  rw [map_mul, gaussNorm_eq_fam_gaussNorm, (FC.gauss.gs_mul hN (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hx.1 hy.1).1, ← gaussNorm_eq_fam_gaussNorm, ← gaussNorm_eq_fam_gaussNorm]
  exact mul_le_mul hx.2 hy.2 (gaussNorm_nonneg_of_hasCoeffsIn FC hu hy.1) ((gaussNorm_nonneg_of_hasCoeffsIn FC hu hx.1).trans hx.2)

theorem isBoundedMove_add (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {t : ℝ} {x y : K} (hx : IsBoundedMove z u τ t x)
    (hy : IsBoundedMove z u τ t y) : IsBoundedMove z u τ t (x + y) := by
  refine ⟨by rw [map_add]; exact hasCoeffsIn_add hx.1 hy.1, ?_⟩
  rw [map_add, gaussNorm_eq_fam_gaussNorm]
  exact (FC.gauss.gs_mul hN (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hx.1 hy.1).2.trans (max_le hx.2 hy.2)

theorem isBoundedMove_zero (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {t : ℝ} (ht : 0 ≤ t) : IsBoundedMove z u τ t 0 := by
  have h0 : HasCoeffsIn (z : Set K) (τ 0) := by
    rw [map_zero]
    intro d
    simp
  refine ⟨h0, ?_⟩
  have : u.v 0 = 0 := (u.supp 0 u.R.zero_mem).2 (fun h => h.2.1 rfl)
  rw [map_zero]
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  simp only [map_zero, this, ciSup_const]
  exact ht

theorem isBoundedMove_of_mem_spanIn (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {t : ℝ} (ht : 0 ≤ t) {S : Set K} (hS : ∀ x ∈ S, IsBoundedMove z u τ t x) :
    ∀ f ∈ spanIn R₀ S, IsBoundedMove z u τ t f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact isBoundedMove_zero τ FC hu ht
  | add x y _ _ hx hy => exact isBoundedMove_add τ FC hN hu hx hy
  | smul r x _ hx =>
    rw [smul_eq_coe_mul]
    have := isBoundedMove_mul τ FC hN hu (isBoundedMove_one_of_hasCoeffsIn τ FC hu (hR₀ r r.2)) hx
    rwa [one_mul] at this
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ballTranslationProperties (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : BallFamilies.BallTranslationProperties k :=
  BallFamilies.ballProperties_of_taylorMap_logChart k L.taylorPt L.sepBasis L.monoForm L.chartTaylor L.chartGood L.base FC.keep FC.hSeriesHomExtension

theorem exists_logTaylor_of_isBallPresentation (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (i : K →ₐ[k] K') (π : IdealSheaf k K) {y : Subalgebra k K}
    (hy : BirationalSubalgebras.IsPoint y) {T : K'} {p : LocalPresentation k K'} (hp : IsBallPresentation i π y ![T] T p) :
    ∃ (c : LogCoordinates y (π y)) (τ₀ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
      (e : Fin p.N ≃ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)),
      (∀ f, constantCoeff (τ₀ f) = f) ∧ IsLogTaylorTranslation c 1 τ₀ ∧ (∀ f ∈ y, HasCoeffsIn (y : Set K) (τ₀ f)) ∧
      ∀ f d, coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have BF := ballTranslationProperties L FC
  obtain ⟨c, e, hball⟩ := (BF.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hτ0, hτT, hkeep⟩ := (L.taylorPt K π y hy c).1 1
  have htr : BallFamilies.Translates τ₀ (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordFlags c.r c.c c.d) X 1 := by
    intro a
    rcases a with a | a | a
    · simp [BallFamilies.logCoords, BallFamilies.logCoordFlags, hτT.1 a]
    · simp [BallFamilies.logCoords, BallFamilies.logCoordFlags, hτT.2.1 a]
    · simp [BallFamilies.logCoords, BallFamilies.logCoordFlags, hτT.2.2 a]
  have hsep : BallFamilies.GeneratesOverPthPowers k (BallFamilies.logCoords c.e c.y c.W) :=
    Desingularization.LogResolution.FFiniteRings.PDegree.isPGenerating_top_of_pBasis c.dim.1 _ (L.sepBasis K π y hy c).2
  refine ⟨c, τ₀, e, hτ0, hτT, hkeep (Subalgebra.one_mem _), fun f d => ?_⟩
  exact BF.coef i T (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordFlags c.r c.c c.d) τ₀ p e hτ0 htr hsep hball f d
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end BoundedMove

section ExpansionCoefficients

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isPoint_of_mem_variety (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalSubalgebras.IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

theorem le_of_mem_spec (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem span_pow_le_one {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (n : ℕ) :
    (Submodule.span R S) ^ n ≤ (1 : Submodule R K) := by
  have h1 : Submodule.span R S ≤ 1 := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_one]
    exact ⟨⟨x, hS hx⟩, rfl⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])

theorem mem_of_mem_powIdeal {R : Subalgebra k K} {I : IdealSheaf k K} (hI : I R ⊆ R) {n : ℕ} {f : K} (hf : f ∈ powIdeal I n R) :
    f ∈ R := by
  have := span_pow_le_one hI n hf
  rw [Submodule.mem_one] at this
  obtain ⟨r, rfl⟩ := this
  exact r.2

theorem isFractionSubalgebra_of_adjoin_eq_top {D : Subalgebra k K} (h : IntermediateField.adjoin k (D : Set K) = ⊤) : BirationalSubalgebras.IsFractionSubalgebra D := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k (D : Set K) := by rw [h]; trivial
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨r, hr, s, hs, rfl⟩ := hx
  by_cases h0 : s = 0
  · exact ⟨0, D.zero_mem, 1, D.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem apply_subset_of_isCoherentIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (L.idls.at_pt (isOpenIn_self L.var hX) hJ hR).1

theorem expansion_inv_eq_C (p : LocalPresentation k K) {T : K} (hT : T ≠ 0) (h : p.τ T = C T) : p.τ T⁻¹ = C T⁻¹ := by
  have h1 : p.τ T⁻¹ * C T = 1 := by rw [← h, ← map_mul, inv_mul_cancel₀ hT, map_one]
  calc p.τ T⁻¹ = p.τ T⁻¹ * (C T * C T⁻¹) := by rw [← map_mul, mul_inv_cancel₀ hT, map_one, mul_one]
    _ = C T⁻¹ := by rw [← mul_assoc, h1, one_mul]
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem dominates_of_dominates_map (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k A.K} {y : Subalgebra k A.K} (hy : y ∈ normalizedBlowup A.space s) {z : Subalgebra k B.K}
    (hzl : BirationalSubalgebras.IsLocalSubalgebra z) (hyz : Dominates z (y.map i)) {R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ A.space)
    (h1 : Dominates z (R₁.map i)) : Dominates y R₁ := by
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hy
  have := L.var.dom_eq A.F.var hR₂ hR₁ (isLocalSubalgebra_comap hzl) (dominates_trans (dominates_comap_of_dominates_map hyz) hd) (dominates_comap_of_dominates_map h1)
  rw [← this]; exact hd

theorem hasCoeffsIn_expansion_of_mem_dominated (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (Fm : FamilyProperties k) (hcube : IsCubeOneVariable A B i T N) {s : IdealSheaf k A.K}
    {y : Subalgebra k A.K} (hyV : y ∈ normalizedBlowup A.space s) (hyPt : BirationalSubalgebras.IsPoint y) {p : LocalPresentation k B.K}
    (hp : IsBallPresentation i A.boundaryIdeal y ![T] T p) {z : Subalgebra k B.K} (hzPt : BirationalSubalgebras.IsPoint z) (hyz : Dominates z (y.map i))
    {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hR₀z : Dominates z R₀) :
    ∀ f ∈ R₀, HasCoeffsIn (z : Set B.K) (p.τ f) := by
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := exists_logTaylor_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have hTz : T ∈ z := hR₀z.1 (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R₀ hR₀).1
  have hT0 : T ≠ 0 := (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R₀ hR₀).2.1
  have hpT : p.τ T = C T := by rw [← hp.1]; exact p.apply_radius
  have hR₀' := hR₀
  change R₀ ∈ B.F.X at hR₀'
  rw [hcube.X_eq] at hR₀'
  obtain ⟨R₁, hR₁, h01, hspec⟩ := hR₀'
  have h1z := dominates_trans hR₀z h01
  have hy1 := dominates_of_dominates_map L hyV hzl hyz hR₁ h1z
  have hDR₀ := le_of_mem_spec L.base hspec
  apply (ballTranslationProperties L FC).into p.τ _ R₀ z p.id0 hzPt ?_ ?_ hspec hR₀z.1
  · apply isFractionSubalgebra_of_adjoin_eq_top
    rw [eq_top_iff, ← hcube.gen, IntermediateField.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, rfl⟩)
    · obtain ⟨r, hr, t, ht, -, rfl⟩ := (L.base.pt (isPoint_of_mem_variety L.var A.F.var hR₁)).2.2.1 a
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inl
        ((map_mem_map_iff (i := i)).2 hr))))) (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin
        (Or.inl (Or.inl ((map_mem_map_iff (i := i)).2 ht)))))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  · apply FC.keep.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) p.τ
    rintro x ((hx | hx) | hx)
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      intro d
      rw [hcoef]
      exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((map_mem_map_iff (i := i)).2 (hkeep r (hy1.1 hr) _)))
    · obtain ⟨_, rfl⟩ := hx
      intro d
      rw [hpT, coeff_C]
      split_ifs
      · exact hTz
      · exact z.zero_mem
    · rw [Set.mem_iUnion] at hx
      obtain ⟨_, f, hf, rfl⟩ := hx
      have hfR₁ : f ∈ R₁ := mem_of_mem_powIdeal (apply_subset_of_isCoherentIdeal L A.F.var A.F.idl hR₁) hf
      have hmem : i f / T ∈ R₀ := hDR₀ (le_normalization _ (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2
        ⟨(), f, hf, rfl⟩))))
      intro d
      show coeff d (p.τ (i f / T)) ∈ (z : Set B.K)
      rw [div_eq_mul_inv, map_mul, expansion_inv_eq_C p hT0 hpT, coeff_mul_C, hcoef]
      by_cases hd : d = 0
      · subst hd
        rw [Finsupp.equivMapDomain_zero, coeff_zero_eq_constantCoeff_apply, hτ0, map_zero, pow_zero,
          one_mul, ← div_eq_mul_inv]
        exact hR₀z.1 hmem
      · have h1 : 1 ≤ Finsupp.degree d := by
          rw [Nat.one_le_iff_ne_zero]; intro h; exact hd ((Finsupp.degree_eq_zero_iff d).1 h)
        have : T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) * T⁻¹ =
            T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
          rw [hm, pow_add, pow_one, Nat.add_sub_cancel_left]
          field_simp
        rw [this]
        exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((map_mem_map_iff (i := i)).2 (hkeep f (hy1.1 hfR₁) _)))
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end ExpansionCoefficients

section RoundSpaceRestriction

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem degree_equivMapDomain {σ τ : Type*} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem hasCenter_of_dominates {u : SeminormPoint k K} {z R : Subalgebra k K} (hu : u.HasCenterOn z) (hd : Dominates z R) : u.HasCenterOn R := by
  refine ⟨hd.1.trans hu.1, fun f hf => ⟨(hu.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hu.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h hU
    exact (hd.2 ⟨hf, h⟩).2 hU

theorem hasCenter_of_isRestriction {i : K →ₐ[k] K'} {u : SeminormPoint k K'} {w : SeminormPoint k K} (hr : IsRestriction i u w) {z : Subalgebra k K'}
    {y : Subalgebra k K} (hu : u.HasCenterOn z) (hyz : Dominates z (y.map i)) : w.HasCenterOn y := by
  refine ⟨?_, fun f hf => ?_⟩
  · intro x hx
    rw [hr.1, Subalgebra.mem_comap]
    exact hu.1 (hyz.1 ((map_mem_map_iff (i := i)).2 hx))
  · have hfz : i f ∈ z := hyz.1 ((map_mem_map_iff (i := i)).2 hf)
    rw [hr.2]
    refine ⟨(hu.2 _ hfz).1, ?_⟩
    rw [(hu.2 _ hfz).2]
    constructor
    · intro h hU
      apply h
      have := (isUnitIn_map_iff (i := i) (R := y)).2 hU
      exact ⟨hyz.1 this.1, this.2.1, hyz.1 this.2.2⟩
    · intro h hU
      have : i f ∈ nonUnitsIn (y.map i) := ⟨(map_mem_map_iff (i := i)).2 hf, by rw [isUnitIn_map_iff]; exact h⟩
      exact (hyz.2 this).2 hU

theorem toFun_pow (u : SeminormPoint k K) {x : K} (hx : x ∈ u.R) (n : ℕ) : u.v (x ^ n) = u.v x ^ n := by
  induction n with
  | zero => simp [u.one]
  | succ n ih => rw [pow_succ, u.mul _ (u.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem idealNorm_eq_toFun_of_pullback_eq_spanIn (L : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J X : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hX : IsCoherentIdeal W X)
    {z : Subalgebra k K} (hz : z ∈ normalizedBlowup W J) {u : SeminormPoint k K} (hu : u.HasCenterOn z) {g : K}
    (hpull : pullback W X z = spanIn z {g}) (hg : g ∈ z) : idealNorm W X u = u.v g := by
  have hvar := (L.normalizedBlowup.var hW hJ).1
  have hover : BirationalSubalgebras.LiesOver (normalizedBlowup W J) W := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  rw [← L.valuation_point.norm_pull hW hvar hover hX ⟨z, hz, hu⟩]
  obtain ⟨⟨g', hg', h⟩, -⟩ := L.valuation_point.norm hvar hz hu (Set.finite_singleton g) (Set.singleton_nonempty g)
    (Set.singleton_subset_iff.2 hg) hpull
  rw [h, Set.mem_singleton_iff.1 hg']

theorem spanIn_subset_self_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [smul_eq_coe_mul]; exact R.mul_mem r.2 hx

theorem toFun_eq_one_of_isUnitIn {u : SeminormPoint k K} {z : Subalgebra k K} (hu : u.HasCenterOn z) {x : K} (hx : IsUnitIn z x) : u.v x = 1 := by
  have h := hu.2 x hx.1
  exact le_antisymm h.1 (not_lt.1 (fun hl => h.2.1 hl hx))
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem pullbackIdeal_subset_of_dominates (L : CommutativeAlgebraHypotheses k) (hcube : IsCubeOneVariable A B i T N) {g : IdealSheaf k A.K} (hg : IsCoherentIdeal A.space g)
    {z : Subalgebra k B.K} (hzl : BirationalSubalgebras.IsLocalSubalgebra z) {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hd : Dominates z R') :
    pullbackIdeal i A.space g z ⊆ z := by
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeOneVariable hcube R' hR'
  rw [pullbackIdeal_apply_eq_spanIn_image L.var A.F.var hR₀ hzl (dominates_trans hd h₀)]
  apply spanIn_subset_self_of_subset
  rintro _ ⟨x, hx, rfl⟩
  exact (dominates_trans hd h₀).1 ((map_mem_map_iff (i := i)).2 (apply_subset_of_isCoherentIdeal L A.F.var hg hR₀ hx))

theorem exists_isRestriction_of_mem_tube_roundSpace (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s H a b c : IdealSheaf k A.K}
    {V : BirationalSpace k A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) {z : Subalgebra k B.K}
    (hz : z ∈ roundSpace A B i T s V a b c M) {u : SeminormPoint k B.K} (hu : u ∈ B.F.tube {z}) :
    ∃ R' ∈ B.space, Dominates z R' ∧ u ∈ B.F.tube B.space ∧ u.HasCenterOn z ∧ T ∈ z ∧ ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧
      (∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w) ∧ u.v T ^ M * A.idealNorm b w = A.idealNorm a w ∧
      B.idealNorm (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hz1 := hz.1
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  obtain ⟨huX, hπ, _, hzz, huz⟩ := hu
  rw [Set.mem_singleton_iff] at hzz
  subst hzz
  have huB : u ∈ B.F.tube B.space := ⟨huX, hπ, R', hR', hasCenter_of_dominates huz hd⟩
  have hTz : T ∈ _ := hd.1 (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R' hR').1
  obtain ⟨w, hw, hr, -, hnm, -⟩ := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.1 u huB
  refine ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, ?_, ?_⟩
  · obtain ⟨f, g, hf, hg, hU⟩ := hz.2.2
    have hJ := isStable_roundIdeal Fm C hcube hs ha hb hc M
    have hE := isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl
    have hfz : f ∈ _ := pullbackIdeal_subset_of_dominates L hcube ha.1.1 hzl hR' hd (by rw [hf]; exact mem_spanIn_of_mem rfl)
    have hgz : g ∈ _ := pullbackIdeal_subset_of_dominates L hcube hb.1.1 hzl hR' hd (by rw [hg]; exact mem_spanIn_of_mem rfl)
    rw [← hnm a ha.1.1, ← hnm b hb.1.1]
    unfold LocalizedFrame.idealNorm
    rw [idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube ha).1.1 hz.1 huz
        (by rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE a)]; exact hf) hfz,
      idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb).1.1 hz.1 huz
        (by rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE b)]; exact hg) hgz]
    have h1 := toFun_eq_one_of_isUnitIn huz hU
    have hf0 : f ≠ 0 := by rintro rfl; exact hU.2.1 (by simp)
    have e1 : T ^ M * g = (T ^ M * g / f) * f := by field_simp
    have := u.mul _ (huz.1 hU.1) _ (huz.1 hfz)
    rw [← e1, h1, one_mul, u.mul _ (u.R.pow_mem (huz.1 hTz) M) _ (huz.1 hgz), toFun_pow u (huz.1 hTz)] at this
    exact this
  · have hJ := isStable_principalIdeal_pow Fm C hcube M
    have hJr := isStable_roundIdeal Fm C hcube hs ha hb hc M
    exact (idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz M)).trans
      (toFun_pow u (huz.1 hTz) M)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end RoundSpaceRestriction
