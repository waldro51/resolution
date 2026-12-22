module

public import Desingularization.LogResolution.IsometricExtensions.PolydiscSeriesTranslation
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section GradedTrivialAutomorphism

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ}

lemma hasBoundedCoeffs_of_isContractingPolydisc {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractingPolydisc B η Ψ) (h : L) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h) := ⟨_, hΨ.contr h⟩

lemma supNorm_le_of_isContractingPolydisc {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) (h : L) : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h) ≤ ‖η h‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΨ.contr h)

lemma algebraMap_mvPowerSeries_apply (c : k) :
    algebraMap k (MvPowerSeries (Fin m) P) c = C (algebraMap k P c) := by
  rw [MvPowerSeries.algebraMap_apply]

variable [CompleteSpace P]

noncomputable def evalAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} (ha : ∀ l, ‖a l‖ < 1) :
    L →ₐ[k] P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hasBoundedCoeffs_of_isContractingPolydisc hΨ x) (hasBoundedCoeffs_of_isContractingPolydisc hΨ y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hasBoundedCoeffs_of_isContractingPolydisc hΨ x) (hasBoundedCoeffs_of_isContractingPolydisc hΨ y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ (algebraMap k L c)) = _
    rw [AlgHom.commutes, algebraMap_mvPowerSeries_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma evalAlgHom_apply {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} (ha : ∀ l, ‖a l‖ < 1)
    (h : L) : evalAlgHom hΨ ha h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) := rfl

lemma norm_evalTsum_sub_le {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) (ha : ∀ l, ‖a l‖ < 1) (h : L) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) - η h‖ ≤ ‖η h‖ * ρ := by
  have key := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1.le hρ ha (hasBoundedCoeffs_of_isContractingPolydisc hΨ h) (norm_nonneg (η h))
    (fun I _ => hΨ.contr h I)
  rwa [hΨ.const h] at key

noncomputable def translateAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) : L →ₐ[k] MvPowerSeries (Fin m) P where
  toFun h := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) (Ψ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  map_mul' x y := by
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_translate hρ hρ1.le) hρ0 hρ1 (hasBoundedCoeffs_of_isContractingPolydisc hΨ x) (hasBoundedCoeffs_of_isContractingPolydisc hΨ y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  map_add' x y := by
    rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_translate hρ hρ1.le) hρ0 hρ1 (hasBoundedCoeffs_of_isContractingPolydisc hΨ x) (hasBoundedCoeffs_of_isContractingPolydisc hΨ y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) (Ψ (algebraMap k L c)) = _
    rw [AlgHom.commutes, algebraMap_mvPowerSeries_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma translateAlgHom_apply {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ) (h : L) :
    translateAlgHom hΨ hρ0 hρ1 hρ h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) (Ψ h) := rfl

theorem exists_trivialOnGraded_algEquiv_apply_eq_evalTsum (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {B : IntermediateField k L}
    {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ < 1) : ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have := hP.ac
  let Q := evalAlgHom hΨ ha
  let S : Subfield P := (η : L →+* P).fieldRange
  let e0 : L →+* S := (η : L →+* P).rangeRestrictField
  have hinj : Function.Injective e0 := e0.injective
  have hsurj : Function.Surjective e0 := by
    rintro ⟨x, h, rfl⟩
    exact ⟨h, rfl⟩
  let e : L ≃+* S := RingEquiv.ofBijective e0 ⟨hinj, hsurj⟩
  let σ' : S →+* P := (Q : L →+* P).comp (e.symm : S →+* L)
  have key : ∀ h, σ' (e h) = Q h := fun h => by simp [σ']
  have key2 : ∀ h, ((e h : S) : P) = η h := fun h => rfl
  obtain ⟨r, hr1, hr2⟩ := hL P hP.sph S σ' (by
    intro x hx
    obtain ⟨h, rfl⟩ := e.surjective x
    rw [key, key2]
    have hne : η h ≠ 0 := by
      intro h0
      apply hx
      exact Subtype.ext (by rw [key2]; exact h0)
    have h1 := norm_evalTsum_sub_le hΨ hρ0 hρ1 hρ ha h
    have h2 := norm_pos_iff.2 hne
    calc ‖Q h - η h‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) - η h‖ := rfl
      _ ≤ ‖η h‖ * ρ := h1
      _ < ‖η h‖ := by nlinarith)
  have hrη : ∀ h, r (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h) := fun h => by
    have h3 := hr2 (e h)
    rw [key] at h3
    exact h3
  refine ⟨AlgEquiv.ofRingEquiv (f := r) (fun c => ?_), hr1, hrη⟩
  have h1 := hrη (algebraMap k L c)
  rw [AlgHom.commutes] at h1
  rw [h1, ← evalAlgHom_apply hΨ ha, AlgHom.commutes]

lemma isIsometric_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : IsIsometric (g : P →ₐ[k] P) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

lemma isContractingPolydisc_translateAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ)
    {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (hgη : ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)) :
    IsContractingPolydisc B ((g : P →ₐ[k] P).comp η) (translateAlgHom hΨ hρ0 hρ1 hρ) where
  const h := by
    rw [translateAlgHom_apply, constantCoeff_comp_translate, AlgHom.comp_apply, ← hgη]; rfl
  contr h I := by
    rw [translateAlgHom_apply, AlgHom.comp_apply, isIsometric_of_trivialOnGraded hg]
    have hA := isAdmissibleSubst_translate hρ hρ1.le
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le (hasBoundedCoeffs_of_isContractingPolydisc hΨ h)) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA hρ0 hρ1.le (hasBoundedCoeffs_of_isContractingPolydisc hΨ h)).trans (supNorm_le_of_isContractingPolydisc hΨ h))
  cst b hb := by
    rw [translateAlgHom_apply, hΨ.cst b hb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, AlgHom.comp_apply]
    congr 1
    have h4 := hgη b
    rw [hΨ.cst b hb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at h4
    exact h4.symm

lemma jacobianAtOrigin_translateAlgHom {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractingPolydisc B η Ψ) {a : Fin m → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : ∀ l, ‖a l‖ ≤ ρ)
    (ha : ∀ l, ‖a l‖ < 1) (y : Fin m → L) :
    jacobianAtOrigin (fun i => translateAlgHom hΨ hρ0 hρ1 hρ (y i)) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i)) := by
  rw [evalTsum_jacobian _ (fun x => hasBoundedCoeffs_of_isContractingPolydisc hΨ _) ha]
  unfold jacobianAtOrigin
  congr 1
  ext i b
  simp only [Matrix.of_apply, translateAlgHom_apply, coeff_single_one_comp_translate ha (hasBoundedCoeffs_of_isContractingPolydisc hΨ _)]

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end GradedTrivialAutomorphism

section RecenteredFiberSystem

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

variable {k : Type u} [Field k] {p : ℕ}

theorem norm_jacobian_le_and_exists_recentered_isFiberSystem (hV : FiberSystemBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hsep : IsRelativePBasis B y) (hF : IsFiberSystem B y η Ψ) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (a : Fin m → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i))‖ ≤ ‖jacobianAtOrigin fun i => Ψ (y i)‖ ∧
    (‖jacobianAtOrigin fun i => Ψ (y i)‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i))‖ →
      ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
        (Ψa : L →ₐ[k] MvPowerSeries (Fin m) P), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)) ∧
        Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
        (∀ h, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Ψ h) = map (g : P →+* P) (Ψ h)) ∧
        (∀ h, Ψa h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (Ψ h)) ∧
        IsFiberSystem B y ((g : P →ₐ[k] P).comp η) Ψa) := by
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  obtain ⟨g, hg, hgη⟩ := exists_trivialOnGraded_algEquiv_apply_eq_evalTsum hL hP hF.ctr ha
  obtain ⟨ΨG, hΨG, hGfib⟩ := (hV L P m B y η Ψ hP hsep hF hSm).1 P (g : P →ₐ[k] P) (isIsometric_of_trivialOnGraded hg)
  have hctr := isContractingPolydisc_translateAlgHom hF.ctr hρ0 hρ1 hρ hg hgη
  have hV3 := (hV L P m B y ((g : P →ₐ[k] P).comp η) ΨG hP hsep hGfib
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_range_comp_algEquiv η g hSm)).2.2.1 _ hctr
  have hlinG : ‖jacobianAtOrigin fun i => ΨG (y i)‖ = ‖jacobianAtOrigin fun i => Ψ (y i)‖ := by
    have : (jacobianAtOrigin fun i => ΨG (y i)) = g (jacobianAtOrigin fun i => Ψ (y i)) := by
      simp only [hΨG]; exact jacobianAtOrigin_map _ _
    rw [this]; exact isIsometric_of_trivialOnGraded hg _
  have hlin := jacobianAtOrigin_translateAlgHom hF.ctr hρ0 hρ1 hρ ha y
  refine ⟨?_, fun hge => ?_⟩
  · rw [← hlin, ← hlinG]; exact hV3.1
  · have hfa := hV3.2 (by rw [hlinG, hlin]; exact hge)
    obtain ⟨τ₃, hτ₃, hτeq⟩ := hfa.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ΨG
      (by rw [AlgHom.id_comp]; exact hGfib.ctr)
    have hτeq' : ∀ h, ΨG h = subst τ₃ (translateAlgHom hF.ctr hρ0 hρ1 hρ h) := fun h => by
      rw [hτeq h]; congr 1
    have hchain : (jacobianAtOrigin fun i => ΨG (y i)) =
        (jacobianAtOrigin fun i => translateAlgHom hF.ctr hρ0 hρ1 hρ (y i)) * jacobianAtOrigin τ₃ := by
      simp only [hτeq']; exact jacobianAtOrigin_subst (fun l => (hτ₃ l).2) _
    have hne : (jacobianAtOrigin fun i => Ψ (y i)) ≠ 0 := hF.et
    have heq : ‖jacobianAtOrigin fun i => translateAlgHom hF.ctr hρ0 hρ1 hρ (y i)‖ = ‖jacobianAtOrigin fun i => Ψ (y i)‖ := by
      rw [hlin]; exact le_antisymm (by rw [← hlin, ← hlinG]; exact hV3.1) hge
    have hτ1 : ‖jacobianAtOrigin τ₃‖ = 1 := by
      have h1 := congrArg norm hchain
      rw [norm_mul, hlinG, heq] at h1
      exact ((mul_eq_left₀ (norm_ne_zero_iff.2 hne)).1 h1.symm)
    refine ⟨g, fun l => C (a l) + τ₃ l, translateAlgHom hF.ctr hρ0 hρ1 hρ, hg, hgη, ⟨fun l =>
      ⟨hasIntegralCoeffs_C_add (ha l).le (fun I => (hτ₃ l).1 I) (hτ₃ l).2, ?_⟩, ?_⟩, fun l => ?_, fun h => ?_,
      fun h => rfl, hfa⟩
    · simp [(hτ₃ l).2]; exact ha l
    · rw [jacobian_C_add, constantCoeff_jacobian]; exact hτ1
    · simp [(hτ₃ l).2]
    · rw [← subst_comp_translate ha (fun l => fun I => (hτ₃ l).1 I) (fun l => (hτ₃ l).2)
        (hasBoundedCoeffs_of_isContractingPolydisc hF.ctr h), ← translateAlgHom_apply hF.ctr hρ0 hρ1 hρ h, ← hτeq' h, hΨG h]
      rfl

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end RecenteredFiberSystem

section VariableSubsetPowExpansion

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {σ : Type} {R : Type u} [CommRing R]

lemma coeff_pow_expChar_pow_eq_zero_of_not_dvd (p : ℕ) [ExpChar R p] (G : MvPowerSeries σ R) (N : ℕ)
    {K : σ →₀ ℕ} {i : σ} (h : ¬ p ^ N ∣ K i) : coeff K (G ^ p ^ N) = 0 := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p) G N, coeff_map,
    coeff_expand_of_not_dvd _ _ _ h, map_zero]

lemma varsSubset_mul {S : Set σ} {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f * g) := by
  classical
  intro K hK m hm
  rw [coeff_mul] at hK
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hKm : K m ≠ 0 := Finsupp.mem_support_iff.1 hm
  by_cases h1 : x.1 m = 0
  · have h2 : x.2 m ≠ 0 := by
      intro h2; apply hKm; rw [← hx, Finsupp.add_apply, h1, h2]
    exact hg x.2 (right_ne_zero_of_mul hne) m (Finsupp.mem_support_iff.2 h2)
  · exact hf x.1 (left_ne_zero_of_mul hne) m (Finsupp.mem_support_iff.2 h1)

lemma varsSubset_add {S : Set σ} {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f + g) := by
  intro K hK m hm
  rw [map_add] at hK
  by_cases h : coeff K f = 0
  · rw [h, zero_add] at hK; exact hg K hK m hm
  · exact hf K h m hm

lemma varsSubset_C {S : Set σ} (c : R) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (C c : MvPowerSeries σ R) := by
  classical
  intro K hK m hm
  rw [coeff_C] at hK
  split_ifs at hK with h
  · subst h; simp at hm
  · exact absurd rfl hK

lemma varsSubset_one {S : Set σ} : Desingularization.NonarchimedeanAnalysis.VarsSubset S (1 : MvPowerSeries σ R) := by
  simpa using varsSubset_C (σ := σ) (S := S) (1 : R)

lemma varsSubset_X {S : Set σ} {m : σ} (hm : m ∈ S) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (X m : MvPowerSeries σ R) := by
  classical
  intro K hK m' hm'
  rw [coeff_X] at hK
  split_ifs at hK with h
  · subst h
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hm'
    split_ifs at hm' with h'
    · rw [← h']; exact hm
    · exact absurd rfl hm'
  · exact absurd rfl hK

lemma varsSubset_pow {S : Set σ} {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact varsSubset_one
  | succ n ih => rw [pow_succ]; exact varsSubset_mul ih hf

lemma varsSubset_prod {S : Set σ} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.VarsSubset S (f i)) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact varsSubset_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact varsSubset_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma varsSubset_of_forall_eq_sum_mul_pow (p : ℕ) [ExpChar R p] (hp : 2 ≤ p) {S : Set σ} (F : MvPowerSeries σ R)
    (h : ∀ N : ℕ, ∃ (ι : Type) (s : Finset ι) (A G : ι → MvPowerSeries σ R),
      (∀ i, Desingularization.NonarchimedeanAnalysis.VarsSubset S (A i)) ∧ F = ∑ i ∈ s, A i * G i ^ p ^ N) : Desingularization.NonarchimedeanAnalysis.VarsSubset S F := by
  classical
  intro K hK m hm
  by_contra hmS
  have hKm : K m ≠ 0 := Finsupp.mem_support_iff.1 hm
  obtain ⟨ι, s, A, G, hA, hF⟩ := h (K m)
  apply hK
  rw [hF, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 m = 0
  · have h2 : x.2 m = K m := by rw [← hx, Finsupp.add_apply, h1, zero_add]
    have hlt : K m < p ^ K m := Nat.lt_pow_self (by omega)
    rw [coeff_pow_expChar_pow_eq_zero_of_not_dvd p (G i) (K m) (i := m) (by
      rw [h2]; intro hd; exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hKm) hd) (by omega)),
      mul_zero]
  · have : coeff x.1 (A i) = 0 := by
      by_contra hne; exact hmS (hA i x.1 hne m (Finsupp.mem_support_iff.2 h1))
    rw [this, zero_mul]

end


section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def exponentOfFin {q : ℕ} (I : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (I l : ℕ)

lemma exponentOfFin_apply {q : ℕ} (I : σ → Fin q) (l : σ) : exponentOfFin I l = I l := rfl

lemma finset_prod_X_pow_eq_monomial (n : σ → ℕ) (s : Finset σ) :
    (∏ l ∈ s, (X l : MvPowerSeries σ P) ^ n l) = monomial (∑ l ∈ s, Finsupp.single l (n l)) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

lemma prod_X_pow_eq_monomial (n : σ → ℕ) :
    (∏ l, (X l : MvPowerSeries σ P) ^ n l) = monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
  have h : (∑ l, Finsupp.single l (n l)) = Finsupp.equivFunOnFinite.symm n := by
    ext l; rw [Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]
  rw [finset_prod_X_pow_eq_monomial, h]

theorem exists_sum_monomial_mul_pow_expChar_pow [IsAlgClosed P] (p : ℕ) [ExpChar P p] (N : ℕ) {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : (σ → Fin (p ^ N)) → MvPowerSeries σ P, (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I)) ∧
      f = ∑ I, (∏ l, X l ^ (I l : ℕ)) * c I ^ p ^ N := by
  have hp0 : p ≠ 0 := expChar_ne_zero P p
  have hq : 0 < p ^ N := pow_pos (Nat.pos_of_ne_zero hp0) N
  choose r hr using fun x : P => IsAlgClosed.exists_pow_nat_eq x hq
  obtain ⟨C0, hC0⟩ := hf
  let c : (σ → Fin (p ^ N)) → MvPowerSeries σ P := fun I K => r (coeff (exponentOfFin I + p ^ N • K) f)
  have hnr : ∀ x, ‖r x‖ ≤ max 1 ‖x‖ := by
    intro x
    by_contra hlt
    push Not at hlt
    have h1 : 1 < ‖r x‖ := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : ‖r x‖ ≤ ‖r x‖ ^ (p ^ N) := le_self_pow₀ h1.le hq.ne'
    rw [← norm_pow, hr] at h2
    linarith [le_max_right 1 ‖x‖]
  refine ⟨c, fun I => ⟨max 1 C0, fun K => (hnr _).trans (max_le_max le_rfl (hC0 _))⟩, ?_⟩
  have hcq : ∀ I J, coeff J (c I ^ p ^ N) =
      if ∀ l, p ^ N ∣ J l then coeff (exponentOfFin I + J) f else 0 := by
    intro I J
    rw [← map_iterateFrobenius_expand p hp0 (c I) N, coeff_map]
    split_ifs with hJ
    · let K : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => J l / p ^ N
      have hK : J = p ^ N • K := by
        ext l; simp [K, Nat.mul_div_cancel' (hJ l)]
      rw [hK, coeff_expand_smul, iterateFrobenius_def]
      exact hr _
    · push Not at hJ
      obtain ⟨l, hl⟩ := hJ
      rw [coeff_expand_of_not_dvd _ _ _ hl, map_zero]
  ext J
  rw [map_sum]
  simp_rw [prod_X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  let I₀ : σ → Fin (p ^ N) := fun l => ⟨J l % p ^ N, Nat.mod_lt _ hq⟩
  have hle : exponentOfFin I₀ ≤ J := fun l => Nat.mod_le _ _
  rw [Finset.sum_eq_single I₀]
  · show coeff J f = if exponentOfFin I₀ ≤ J then coeff (J - exponentOfFin I₀) (c I₀ ^ p ^ N) else 0
    rw [if_pos hle, hcq, if_pos (fun l => by
      rw [Finsupp.tsub_apply]; exact Nat.dvd_sub_mod _), add_tsub_cancel_of_le hle]
  · intro I _ hI
    show (if exponentOfFin I ≤ J then coeff (J - exponentOfFin I) (c I ^ p ^ N) else 0) = 0
    split_ifs with h1
    · rw [hcq, if_neg]
      intro hd
      apply hI
      funext l
      apply Fin.ext
      have h2 := hd l
      rw [Finsupp.tsub_apply] at h2
      obtain ⟨t, ht⟩ := h2
      have h3 : J l = I l + p ^ N * t := by
        have := h1 l; rw [exponentOfFin_apply] at this ht; omega
      show (I l : ℕ) = J l % p ^ N
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (I l).2]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

end VariableSubsetPowExpansion
