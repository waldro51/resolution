module

public import Desingularization.LogResolution.HahnFieldEmbeddings.NearCoefficientMaps
public import Desingularization.HahnEmbedding.AlgebraicSpecialization

@[expose] public section

section Specialization

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

theorem exists_subring_ringHom_of_specialization {F₀ κ : Type*} [Field F₀] [Field κ] [Algebra F₀ κ] {ι : Type}
    (z z' : ι → κ) (hsp : ∀ p : MvPolynomial ι F₀, aeval z p = 0 → aeval z' p = 0)
    (G : Set (MvPolynomial ι F₀)) (hG : ∀ g ∈ G, aeval z g ≠ 0 ∧ aeval z' g ≠ 0) :
    ∃ (Rs : Subring κ) (φ : Rs →+* κ),
      (∀ c : F₀, ∃ h : algebraMap F₀ κ c ∈ Rs, φ ⟨_, h⟩ = algebraMap F₀ κ c) ∧
      (∀ i, ∃ h : z i ∈ Rs, φ ⟨z i, h⟩ = z' i) ∧
      (∀ g ∈ G, ∃ e ∈ Rs, e * aeval z g = 1) := by
  classical
  let A := MvPolynomial ι F₀
  let Mon : Submonoid A := Submonoid.closure G
  let e₁ : A →+* κ := (aeval z : A →ₐ[F₀] κ)
  let e₂ : A →+* κ := (aeval z' : A →ₐ[F₀] κ)
  have hM₁ : Mon ≤ (IsUnit.submonoid κ).comap e₁ :=
    Submonoid.closure_le.2 fun g hg => isUnit_iff_ne_zero.2 (hG g hg).1
  have hM₂ : Mon ≤ (IsUnit.submonoid κ).comap e₂ :=
    Submonoid.closure_le.2 fun g hg => isUnit_iff_ne_zero.2 (hG g hg).2
  let ε₁ : Localization Mon →+* κ := IsLocalization.lift (M := Mon) (g := e₁) fun m => hM₁ m.2
  let ε₂ : Localization Mon →+* κ := IsLocalization.lift (M := Mon) (g := e₂) fun m => hM₂ m.2
  have hε₁ : ∀ a, ε₁ (algebraMap A _ a) = e₁ a := IsLocalization.lift_eq _
  have hε₂ : ∀ a, ε₂ (algebraMap A _ a) = e₂ a := IsLocalization.lift_eq _
  have hker : ∀ a, ε₁ a = 0 → ε₂ a = 0 := fun a ha => by
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective Mon a
    have s := IsLocalization.mk'_spec (Localization Mon) p m
    have h1 := congrArg ε₁ s
    have h2 := congrArg ε₂ s
    rw [map_mul, hε₁, hε₁] at h1
    rw [map_mul, hε₂, hε₂] at h2
    simp only at ha
    rw [ha, zero_mul] at h1
    have hp : e₂ p = 0 := hsp p h1.symm
    rw [hp] at h2
    exact (mul_eq_zero.1 h2).resolve_right (hM₂ m.2).ne_zero
  let f : Localization Mon →+* ε₁.range := ε₁.rangeRestrict
  have hf : Function.Surjective f := ε₁.rangeRestrict_surjective
  have hk : RingHom.ker f ≤ RingHom.ker ε₂ := fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    exact hker a (congrArg Subtype.val ha)
  let φ : ε₁.range →+* κ :=
    (RingHom.liftOfRightInverse f (Function.surjInv hf) (Function.rightInverse_surjInv hf)) ⟨ε₂, hk⟩
  have hφ : ∀ a, φ (f a) = ε₂ a := fun a =>
    RingHom.liftOfRightInverse_comp_apply f _ _ ⟨ε₂, hk⟩ a
  have key : ∀ a : A, ∃ h : e₁ a ∈ ε₁.range, φ ⟨_, h⟩ = e₂ a := fun a =>
    ⟨⟨algebraMap A _ a, hε₁ a⟩, by
      have := hφ (algebraMap A _ a)
      rw [hε₂] at this
      rw [← this]
      congr 1
      exact Subtype.ext (hε₁ a).symm⟩
  refine ⟨ε₁.range, φ, fun c => ?_, fun i => ?_, fun g hg => ?_⟩
  · obtain ⟨h, e⟩ := key (C c)
    have e1 : e₁ (C c) = algebraMap F₀ κ c := aeval_C _ _
    have e2 : e₂ (C c) = algebraMap F₀ κ c := aeval_C _ _
    refine ⟨e1 ▸ h, ?_⟩
    have : (⟨algebraMap F₀ κ c, e1 ▸ h⟩ : ε₁.range) = ⟨e₁ (C c), h⟩ := Subtype.ext e1.symm
    rw [this, e, e2]
  · obtain ⟨h, e⟩ := key (X i)
    have e1 : e₁ (X i) = z i := aeval_X _ _
    have e2 : e₂ (X i) = z' i := aeval_X _ _
    refine ⟨e1 ▸ h, ?_⟩
    have : (⟨z i, e1 ▸ h⟩ : ε₁.range) = ⟨e₁ (X i), h⟩ := Subtype.ext e1.symm
    rw [this, e, e2]
  · let m : Mon := ⟨g, Submonoid.subset_closure hg⟩
    refine ⟨ε₁ (IsLocalization.mk' (Localization Mon) (1 : A) m), ⟨_, rfl⟩, ?_⟩
    have s := IsLocalization.mk'_spec (Localization Mon) (1 : A) m
    have := congrArg ε₁ s
    rw [map_mul, hε₁, hε₁, map_one] at this
    exact this

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end Specialization

section SpecializationOfClassComposite

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem not_isRkFinite_closureField {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {L : IntermediateField k κ}
    (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {D : Set κ}
    (hD : D.Finite) : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D) κ).IsRkFinite univ := by
  intro h
  apply hinf
  refine (Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hL).1 ?_
  have e := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.eRk_union_eq_add_eRk_closureField (κ₀ := L) D univ
  rw [union_univ] at e
  rw [← Matroid.eRk_lt_top_iff, e]
  exact WithTop.add_lt_top.2 ⟨Matroid.eRk_lt_top_iff.2 (Matroid.isRkFinite_of_finite _ hD),
    Matroid.eRk_lt_top_iff.2 h⟩

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh) {ι : Type}

namespace WordSetup

theorem classComposite_smul_of_toAut_eq_one (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hρ : S.res ρ = 1) :
    St.classComposite hc Λ x (ρ • y) = ρ • St.classComposite hc Λ x y := by
  have := St.classComposite_smul hc Λ x y hu ρ
  rw [hρ] at this
  exact this

theorem classComposite_eq_of_specialization [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) [Finite ι] (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (Λ₁ Λ₂ : List (Letter ι (M * N)))
    (x x' : ι → κ) (hsp : ∀ f : MvPolynomial ι (S.L (S.xi y)), aeval x f = 0 → aeval x' f = 0)
    (hu : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (hu' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (heq : St.classComposite hc Λ₁ x y = St.classComposite hc Λ₂ x y) :
    St.classComposite hc Λ₁ x' y = St.classComposite hc Λ₂ x' y := by
  classical
  set L := S.L (S.xi y)
  obtain ⟨ρ, P, hP, D, hρ, hD, hρy, hcoef⟩ := exists_grTrivialAut_smul_eq_coeff_mem_closureField hn y L
  have hρS : ρ ∈ S.Gp := (hc.2.2.1 ρ).2 hρ
  have hres1 : S.res ρ = 1 := S.Gp_res ρ hρS
  have hxi1 : S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP) = S.xi y := by
    rw [← hρy, S.xi_smul, S.Gp_xi ρ hρS]
  have hu1 : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver P hP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_of_index_eq hc hxi1]; exact hu l hl
  have hu1' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver P hP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_of_index_eq hc hxi1]; exact hu' l hl
  have sub₁ : ∀ l ∈ Λ₁, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_left _ hl
  have sub₂ : ∀ l ∈ Λ₂, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_right _ hl
  suffices H1 : St.classComposite hc Λ₁ x' (Desingularization.AbsorbingWords.mkPointClassOver P hP) = St.classComposite hc Λ₂ x' (Desingularization.AbsorbingWords.mkPointClassOver P hP) by
    rw [← hρy, St.classComposite_smul_of_toAut_eq_one hc Λ₁ x' y (fun l hl => hu' l (sub₁ l hl)) ρ hres1,
      St.classComposite_smul_of_toAut_eq_one hc Λ₂ x' y (fun l hl => hu' l (sub₂ l hl)) ρ hres1] at H1
    exact smul_left_cancel ρ H1
  have heq1 : St.classComposite hc Λ₁ x (Desingularization.AbsorbingWords.mkPointClassOver P hP) = St.classComposite hc Λ₂ x (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
    rw [← hρy, St.classComposite_smul_of_toAut_eq_one hc Λ₁ x y (fun l hl => hu l (sub₁ l hl)) ρ hres1,
      St.classComposite_smul_of_toAut_eq_one hc Λ₂ x y (fun l hl => hu l (sub₂ l hl)) ρ hres1, heq]
  set κ₀ := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D
  have hinf₀ : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).IsRkFinite univ := not_isRkFinite_closureField (S.L_fin _) hinf hD
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.exists_algEquiv_specializes_over_intermediateField κ₀ hinf₀ x x' hsp
  let τk : κ ≃ₐ[k] κ := τ.restrictScalars k
  have hfix : ∀ c ∈ S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP)), τk c = c := fun c hc' => by
    rw [hxi1] at hc'
    exact τ.commutes ⟨c, hc'⟩
  obtain ⟨g, hgy, hgres⟩ := S.lift (Desingularization.AbsorbingWords.mkPointClassOver P hP) τk hfix
  have hτx : ∀ Λ : List (Letter ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      St.classComposite hc Λ (fun i => τ (x i)) (Desingularization.AbsorbingWords.mkPointClassOver P hP) = g • St.classComposite hc Λ x (Desingularization.AbsorbingWords.mkPointClassOver P hP) := fun Λ hΛ => by
    have := St.classComposite_smul hc Λ x (Desingularization.AbsorbingWords.mkPointClassOver P hP) (fun l hl => hu1 l (hΛ l hl)) g
    rw [hgy, hgres] at this
    exact this
  have heqτ : St.classComposite hc Λ₁ (fun i => τ (x i)) (Desingularization.AbsorbingWords.mkPointClassOver P hP) =
      St.classComposite hc Λ₂ (fun i => τ (x i)) (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
    rw [hτx Λ₁ sub₁, hτx Λ₂ sub₂, heq1]
  let Gl : Letter ι (M * N) → MvPolynomial ι κ₀ := fun l =>
    rename l.1 (MvPolynomial.map (algebraMap L κ₀) (St.reducedDenominator hc y))
  have hGl : ∀ (z : ι → κ) (l : Letter ι (M * N)), aeval z (Gl l) = aeval (z ∘ l.1) (St.reducedDenominator hc y) :=
    fun z l => by
    simp only [Gl, aeval_rename, aeval_map_algebraMap]
  have hτa : ∀ l : Letter ι (M * N), aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc y) = τ (aeval (x ∘ l.1) (St.reducedDenominator hc y)) :=
    fun l => (MvPolynomial.comp_aeval_apply (f := x ∘ l.1) τ.toAlgHom (St.reducedDenominator hc y)).symm
  let G : Set (MvPolynomial ι κ₀) := {q | ∃ l ∈ Λ₁ ++ Λ₂, q = Gl l}
  have hG : ∀ q ∈ G, aeval (fun i => τ (x i)) q ≠ 0 ∧ aeval x' q ≠ 0 := by
    rintro _ ⟨l, hl, rfl⟩
    rw [hGl, hGl, hτa]
    exact ⟨(map_ne_zero _).2 (hu l hl), hu' l hl⟩
  obtain ⟨Rs, φ, hφc, hφz, hφG⟩ := exists_subring_ringHom_of_specialization (fun i => τ (x i)) x' hτ G hG
  have hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a := fun a => by
    obtain ⟨h1, h2⟩ := hφc (algebraMap L κ₀ (algebraMap k L a))
    have e : algebraMap κ₀ κ (algebraMap L κ₀ (algebraMap k L a)) = algebraMap k κ a := by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    refine ⟨e ▸ h1, ?_⟩
    have : (⟨algebraMap k κ a, e ▸ h1⟩ : Rs) = ⟨_, h1⟩ := Subtype.ext e.symm
    rw [this, h2, e]
  have hPR : ∀ f γ, (P f).coeff γ ∈ Rs := fun f γ => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    rw [← hc']; exact (hφc c).1
  have hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ := fun f γ h => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    obtain ⟨h', e⟩ := hφc c
    have : (⟨(P f).coeff γ, h⟩ : Rs) = ⟨algebraMap κ₀ κ c, h'⟩ := Subtype.ext hc'.symm
    rw [this, e, hc']
  have hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1 := fun f hf => by
    obtain ⟨c, hc'⟩ := hcoef f (P f).order
    have hP0 : P f ≠ 0 := by rw [← norm_ne_zero_iff, hP f]; simpa using hf
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc'; exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_order_ne_zero hP0 hc'.symm
    refine ⟨algebraMap κ₀ κ c⁻¹, (hφc c⁻¹).1, ?_⟩
    rw [← hc', ← map_mul, inv_mul_cancel₀ hc0, map_one]
  have hxR : ∀ i, τ (x i) ∈ Rs := fun i => (hφz i).1
  have hxφ : ∀ i, φ ⟨τ (x i), hxR i⟩ = x' i := fun i => (hφz i).2
  have hue : ∀ Λ : List (Letter ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      ∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver P hP)) = 1 :=
    fun Λ hΛ l hl => by
      obtain ⟨e, he, he1⟩ := hφG (Gl l) ⟨l, hΛ l hl, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [St.aeval_reducedDenominator_of_index_eq hc hxi1, ← hGl]; exact he1
  obtain ⟨hm₁, -, hφ₁⟩ := St.mapCoeffsComp_pointComposite hc Rs φ hφk hP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₁
    (hue Λ₁ sub₁) (fun l hl => hu1' l (sub₁ l hl))
  obtain ⟨hm₂, -, hφ₂⟩ := St.mapCoeffsComp_pointComposite hc Rs φ hφk hP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₂
    (hue Λ₂ sub₂) (fun l hl => hu1' l (sub₂ l hl))
  have huτ : ∀ l ∈ Λ₁ ++ Λ₂, aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver P hP)) ≠ 0 :=
    fun l hl => by
      rw [St.aeval_reducedDenominator_of_index_eq hc hxi1, hτa]; exact (map_ne_zero _).2 (hu l hl)
  rw [St.classComposite_eq_mkPointClassOver_pointComposite hc Λ₁ _ (fun l hl => huτ l (sub₁ l hl)) hP rfl,
    St.classComposite_eq_mkPointClassOver_pointComposite hc Λ₂ _ (fun l hl => huτ l (sub₂ l hl)) hP rfl] at heqτ
  rw [St.classComposite_eq_mkPointClassOver_pointComposite hc Λ₁ _ (fun l hl => hu1' l (sub₁ l hl)) hP rfl,
    St.classComposite_eq_mkPointClassOver_pointComposite hc Λ₂ _ (fun l hl => hu1' l (sub₂ l hl)) hP rfl]
  have hnear : Desingularization.AbsorbingWords.IsNear (St.pointComposite Λ₁ (fun i => τ (x i)) P) (St.pointComposite Λ₂ (fun i => τ (x i)) P) :=
    Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (congrArg Subtype.val heqτ)
  have hn' := isNear_mapCoeffsComp Rs φ hφk (St.pointComposite_mem_pointsOver Λ₁ _ hP) (St.pointComposite_mem_pointsOver Λ₂ _ hP) hm₁ hm₂ hnear
    (by rw [hφ₁]; exact St.pointComposite_mem_pointsOver Λ₁ x' hP)
  rw [hφ₁, hφ₂] at hn'
  exact Subtype.ext (Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 hn')

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end SpecializationOfClassComposite

section ClassMapAtBasePoint

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem smul_evalShape (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v), S.IsLegalShape R l α s y →
    g • S.evalShape R l α s y = S.evalShape R l (fun i j => S.res g (α i j)) (S.res g s) (g • y)
  | [], _, _, _, _ => rfl
  | x :: l, α, s, y, h => by
    rw [evalShape_cons, evalShape_cons, smul_evalShape g l α s _ (isLegalShape_of_isLegalShape_cons R h)]
    congr 1
    rcases x with ⟨l', j⟩ | b
    · rw [applyLetter_inl, applyLetter_inl]
      exact S.mv_smul g l' (α j) y (h [] l l' j rfl)
    · rw [applyLetter_inr, applyLetter_inr, R.rho_smul]
      cases b <;> simp [map_neg]

theorem eq_of_evalShape_eq : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (α : Fin M → Fin N → κ) (s : κ)
    (y y' : Desingularization.AbsorbingWords.PointClassOver k κ v), S.IsLegalShape R l α s y → S.IsLegalShape R l α s y' →
    S.evalShape R l α s y = S.evalShape R l α s y' → y = y'
  | [], _, _, _, _, _, _, e => e
  | x :: l, α, s, y, y', h, h', e => by
    rw [evalShape_cons, evalShape_cons] at e
    have e' := eq_of_evalShape_eq l α s _ _ (isLegalShape_of_isLegalShape_cons R h) (isLegalShape_of_isLegalShape_cons R h') e
    rcases x with ⟨l', j⟩ | b
    · rw [applyLetter_inl, applyLetter_inl] at e'
      exact S.move_injective l' (h [] l l' j rfl) (h' [] l l' j rfl) e'
    · rw [applyLetter_inr, applyLetter_inr] at e'
      have := congrArg (R.rho (-(if b then s else -s))) e'
      rwa [← R.rho_add, ← R.rho_add, neg_add_cancel, R.rho_zero, R.rho_zero] at this

end

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))

namespace WordSetup

theorem aeval_reducedDenominator_basePoint_ne_zero : aeval St.α₀ (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀)) ≠ 0 := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc _ St.hP₀ rfl St.α₀ St.t₀, ← St.hc₀]
  intro h0
  have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one (le_of_eq St.B.adm.norm_U)).1 h0
  rw [St.B.adm.norm_U] at this
  exact lt_irrefl _ this

theorem classMap_basePoint_eq_evalShape : St.classMap hc St.α₀ St.t₀ (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) =
    S.evalShape R sh (fun i j => St.α₀ (finProdFinEquiv (i, j))) St.t₀ (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) := by
  have ha : IsAdmissible v St.denominator St.B.P₀ (constParams St.α₀ St.t₀) := St.hc₀ ▸ St.B.adm
  rw [St.classMap_eq_of_norm_sub_lt hc (St.aeval_reducedDenominator_basePoint_ne_zero hc) St.hP₀ rfl ha le_rfl zero_lt_one (fun i => by simp), ← St.hev]
  refine mkPointClassOver_congr ?_ _ _
  rw [St.B.pointOf_congr rfl St.hc₀.symm ha St.B.adm, St.B.pointOf_isAdmissible_eq_endPoint]

include hsh in
theorem classMap_eq_evalShape_of_isGenericOver [IsAlgClosed κ] (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) (s : κ)
    (hg : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α s)) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  set y₀ := Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀
  have hL₀ : (S.L (S.xi y₀) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage St.B.P₀ := hc.2.1 _ _
  have hB₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (S.L (S.xi y₀)) := S.L_fin _
  have hBz : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (S.L (S.xi z)) := S.L_fin _
  obtain ⟨g₁, hg₁⟩ := S.trans y₀ z
  have h1 : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) fun j => S.res g₁ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) := by
    have := (hL₀ ▸ St.gen).image hB₀ (S.res g₁)
    rwa [← S.defField_index_smul, hg₁] at this
  obtain ⟨τ, hτfix, hτ⟩ := Desingularization.AbsorbingWords.IsGenericOver.exists_algEquiv_eq_on_closure_apply_eq hBz h1 hg
  obtain ⟨g₂, hg₂z, hg₂⟩ := S.lift z τ fun c hc' => hτfix c
    (Matroid.subset_closure (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) _ (by rw [Desingularization.AbsorbingWords.algebraicMatroid_ground_eq_univ]; exact subset_univ _) hc')
  set g := g₂ * g₁
  have hgz : g • y₀ = z := by rw [mul_smul, hg₁, hg₂z]
  have hgx : ∀ j, S.res g (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) =
      Fin.snoc (α := fun _ => κ) α s j := fun j => by
    rw [map_mul, AlgEquiv.mul_apply, hg₂, hτ j]
  have hα : (fun i => S.res g (St.α₀ i)) = α := funext fun i => by
    have := hgx (Fin.castSucc i); simpa using this
  have hs : S.res g St.t₀ = s := by
    have := hgx (Fin.last _); simpa using this
  have hgen0 : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y₀)) fun i j => St.α₀ (finProdFinEquiv (i, j)) := by
    have := (hL₀ ▸ St.gen).comp (fun x : Fin M × Fin N => Fin.castSucc (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ fun x : Fin M × Fin N =>
        Fin.castSucc (finProdFinEquiv (x.1, x.2))) = fun x => St.α₀ (finProdFinEquiv (x.1, x.2)) := by
      funext x; simp
    rw [e] at this
    exact this
  obtain ⟨hall, -⟩ := hsh y₀ _ hgen0
  rw [← hgz, ← hα, ← hs, St.classMap_smul hc g y₀ St.α₀ St.t₀ (St.aeval_reducedDenominator_basePoint_ne_zero hc), St.classMap_basePoint_eq_evalShape hc,
    smul_evalShape R g sh _ _ _ (hall St.t₀).1]

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end ClassMapAtBasePoint

section GenericClassMap

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem isGenericOver_aeval_subst {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {B : Set κ} {ι ι' : Type*}
    {x : ι → κ} (hx : Desingularization.AbsorbingWords.IsGenericOver k B x) (p : ι' → MvPolynomial ι (IntermediateField.adjoin k B))
    (r : ι → MvPolynomial ι' (IntermediateField.adjoin k B)) (hr : ∀ j, bind₁ r (p j) = X j) :
    Desingularization.AbsorbingWords.IsGenericOver k B fun j => aeval x (p j) := by
  unfold Desingularization.AbsorbingWords.IsGenericOver at hx ⊢
  rw [algebraicIndependent_iff] at hx ⊢
  intro f hf
  rw [← aeval_bind₁] at hf
  have h0 := hx _ hf
  have e : bind₁ r (bind₁ p f) = f := by
    rw [bind₁_bind₁, show (fun j => bind₁ r (p j)) = X from funext hr, bind₁_X_left,
      AlgHom.id_apply]
  rw [← e, h0, map_zero]

theorem aeval_ne_zero_of_isGenericOver {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {L : IntermediateField k κ}
    {n : ℕ} {α : Fin n → κ} (h : Desingularization.AbsorbingWords.IsGenericOver k (L : Set κ) α) {p : MvPolynomial (Fin n) L} (hp : p ≠ 0) :
    aeval α p ≠ 0 := fun e => hp (algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent L).1 h) p e)

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))

namespace WordSetup

theorem reducedDenominator_ne_zero (z : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.reducedDenominator hc z ≠ 0 := by
  obtain ⟨g, hg⟩ := S.trans (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) z
  intro h0
  have := St.aeval_reducedDenominator_smul hc g (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) St.α₀
  rw [hg, h0, map_zero] at this
  exact St.aeval_reducedDenominator_basePoint_ne_zero hc ((map_eq_zero_iff _ (S.res g).injective).1 this.symm)

include hsh in
theorem evalShape_zero_apply {z : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin M → Fin N → κ} (hα : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi z)) α) :
    S.evalShape R sh α 0 z = z := by
  obtain ⟨hall, hadd⟩ := hsh z α hα
  have hα' : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi (S.evalShape R sh α 0 z))) α := by rw [(hall 0).2]; exact hα
  refine eq_of_evalShape_eq R sh α 0 _ _ ((hsh _ α hα').1 0).1 (hall 0).1 ?_
  rw [← hadd, add_zero]

theorem isGenericFamilyOver_of_isGenericOver (z : Desingularization.AbsorbingWords.PointClassOver k κ v) {α : Fin (M * N) → κ} (h : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) α) :
    Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi z)) fun i j => α (finProdFinEquiv (i, j)) :=
  h.comp (fun x : Fin M × Fin N => finProdFinEquiv (x.1, x.2)) (fun a b e => by simpa using e)

theorem isGenericOver_snoc_aeval {z : Desingularization.AbsorbingWords.PointClassOver k κ v} {ι : Type} {x : ι → κ} (hx : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) x)
    (e : Fin (M * N) → ι) (q : MvPolynomial ι (IntermediateField.adjoin k (S.L (S.xi z) : Set κ)))
    (r : ι → MvPolynomial (Fin (M * N + 1)) (IntermediateField.adjoin k (S.L (S.xi z) : Set κ)))
    (hr1 : ∀ i, r (e i) = X (Fin.castSucc i)) (hr2 : bind₁ r q = X (Fin.last _)) :
    Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) (x ∘ e) (aeval x q)) := by
  have := isGenericOver_aeval_subst hx (fun j => Fin.lastCases q (fun i => X (e i)) j) r (fun j => by
    induction j using Fin.lastCases with
    | last => simpa using hr2
    | cast i => simp [bind₁_X_right, hr1])
  convert this using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

include hsh in
theorem classMap_add [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ)
    (hα : aeval α (St.reducedDenominator hc z) ≠ 0) (s t : κ) :
    St.classMap hc α (s + t) z = St.classMap hc α s (St.classMap hc α t z) := by
  classical
  let ι := Fin (M * N) ⊕ Fin 2
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin k (S.L (S.xi z) : Set κ)
  let l₁ : Letter ι (M * N) := (Sum.inl, X (Sum.inr 0) + X (Sum.inr 1))
  let l₂ : Letter ι (M * N) := (Sum.inl, X (Sum.inr 0))
  let l₃ : Letter ι (M * N) := (Sum.inl, X (Sum.inr 1))
  let x' : ι → κ := Sum.elim α ![s, t]
  have hgα : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rr : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _), 0]
  let rr' : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![0, X (Fin.last _)]
  have g1 := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 0) + X (Sum.inr 1)) rr (fun i => rfl) (by simp [bind₁_X_right, rr])
  have g3 := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 1)) rr' (fun i => rfl) (by simp [bind₁_X_right, rr'])
  have g2 := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 0)) rr (fun i => rfl) (by simp [bind₁_X_right, rr])
  simp only [map_add, aeval_X] at g1 g2 g3
  have hxi3 : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (x (Sum.inr 1)) z) =
      S.xi z := ((hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).1 _).2
  have heq : St.classComposite hc [l₁] x z = St.classComposite hc [l₂, l₃] x z := by
    simp only [classComposite_cons, classComposite_nil, l₁, l₂, l₃, map_add, aeval_X]
    rw [St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g1, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g3,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi3]; exact g2), (hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).2]
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have hu : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hux | exact absurd h id
  have hu' : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x' ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hα | exact absurd h id
  have := St.classComposite_eq_of_specialization hc hinf hn z [l₁] [l₂, l₃] x x' hsp hu hu' heq
  simp only [classComposite_cons, classComposite_nil, l₁, l₂, l₃, map_add, aeval_X, x', Sum.elim_inr] at this
  exact this

include hsh in
theorem classMap_zero_apply [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ)
    (hα : aeval α (St.reducedDenominator hc z) ≠ 0) : St.classMap hc α 0 z = z := by
  classical
  let ι := Fin (M * N) ⊕ Fin 1
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin k (S.L (S.xi z) : Set κ)
  have hgα : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rp : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _)]
  let rm : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![-X (Fin.last _)]
  have gp := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 0)) rp (fun i => rfl) (by simp [bind₁_X_right, rp])
  have gm := isGenericOver_snoc_aeval hx Sum.inl (-X (Sum.inr 0)) rm (fun i => rfl) (by simp [bind₁_X_right, rm])
  simp only [map_neg, aeval_X] at gp gm
  have hxi : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (-x (Sum.inr 0)) z) =
      S.xi z := ((hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).1 _).2
  have hgen : St.classMap hc (x ∘ Sum.inl) 0 z = z := by
    rw [← add_neg_cancel (x (Sum.inr 0)), St.classMap_add hc hsh hinf hn z _ hux, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ gm,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi]; exact gp), ← (hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).2, add_neg_cancel,
      evalShape_zero_apply hsh (isGenericFamilyOver_of_isGenericOver z hgα)]
  let l₀ : Letter ι (M * N) := (Sum.inl, 0)
  let x' : ι → κ := Sum.elim α fun _ => 0
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have := St.classComposite_eq_of_specialization hc hinf hn z [l₀] [] x x' hsp
    (by
      intro l hl
      simp only [List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      subst hl
      exact hux)
    (by
      intro l hl
      simp only [List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      subst hl
      exact hα)
    (by simp only [classComposite_cons, classComposite_nil, l₀, map_zero]; exact hgen)
  simp only [classComposite_cons, classComposite_nil, l₀, map_zero] at this
  exact this

include hsh in
theorem classMap_eq_evalShape_of_algebraicIndependent [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ)
    (hα : AlgebraicIndependent (S.L (S.xi z)) α) (s : κ) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  classical
  have hgα : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) α := (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα
  have hL := S.L_fin (S.xi z)
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    (hL.union (Desingularization.AbsorbingWords.isRkFinite_range _ α)).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB Unit
  set s₁ := w ()
  have hsm : s ∈ IntermediateField.adjoin k ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    IntermediateField.subset_adjoin k _ (Or.inr rfl)
  have hw2 := isGenericOver_aeval_subst hw (fun _ : Unit => C ⟨s, hsm⟩ - X ()) (fun _ : Unit => C ⟨s, hsm⟩ - X ())
    (fun _ => by simp [bind₁_X_right])
  simp only [map_sub, aeval_C, aeval_X] at hw2
  have hsub : (S.L (S.xi z) : Set κ) ∪ range α ⊆ (S.L (S.xi z) : Set κ) ∪ range α ∪ {s} :=
    subset_union_left
  have hg1 : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z) ∪ range α) fun _ : Unit => s₁ :=
    (show Desingularization.AbsorbingWords.IsGenericOver k _ w from hw).mono hB hsub
  have hg2 : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z) ∪ range α) fun _ : Unit => s - s₁ := hw2.mono hB hsub
  have snoc_of : ∀ c : κ, Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z) ∪ range α) (fun _ : Unit => c) →
      Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α c) := fun c hc' => by
    have h1 := (Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hL (a := α) (b := fun _ : Unit => c)).2 ⟨hgα, hc'⟩
    have h2 := h1.comp (fun j : Fin (M * N + 1) => Fin.lastCases (Sum.inr ()) Sum.inl j) (by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp_all)
    convert h2 using 1
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hu : aeval α (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  have hxi : S.xi (S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) (s - s₁) z) = S.xi z :=
    ((hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).1 _).2
  have e : s = s₁ + (s - s₁) := by ring
  rw [e, St.classMap_add hc hsh hinf hn z α hu, St.classMap_eq_evalShape_of_isGenericOver hc hsh z α _ (snoc_of _ hg2),
    St.classMap_eq_evalShape_of_isGenericOver hc hsh _ α _ (by rw [hxi]; exact snoc_of _ hg1), ← (hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).2]

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end GenericClassMap

section FiberPermutation

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordSetup

include hsh hinf hn in
theorem classMap_neg_classMap {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (hz : S.xi z = S.xi y₀) : St.classMap hc α (-s) (St.classMap hc α s z) = z := by
  have hα' : aeval α (St.reducedDenominator hc z) ≠ 0 := by rw [St.aeval_reducedDenominator_of_index_eq hc hz]; exact hα
  rw [← St.classMap_add hc hsh hinf hn z α hα', neg_add_cancel, St.classMap_zero_apply hc hsh hinf hn z α hα']

noncomputable def fiberPerm {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : Equiv.Perm (S.Fiber y₀) where
  toFun y := ⟨St.classMap hc α s y.1, (St.index_classMap hc α s y.1).trans y.2⟩
  invFun y := ⟨St.classMap hc α (-s) y.1, (St.index_classMap hc α (-s) y.1).trans y.2⟩
  left_inv y := Subtype.ext (St.classMap_neg_classMap hc hsh hinf hn hα s y.1 y.2)
  right_inv y := Subtype.ext (by
    have := St.classMap_neg_classMap hc hsh hinf hn hα (-s) y.1 y.2
    rwa [neg_neg] at this)

theorem fiberPerm_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (St.fiberPerm hc hsh hinf hn hα s y).1 = St.classMap hc α s y.1 := rfl

theorem fiberPerm_mem_finiteRankSupportSubgroup {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : St.fiberPerm hc hsh hinf hn hα s ∈ S.finiteRankSupportSubgroup y₀ := by
  refine ⟨fun g hg y y' e => ?_, range α ∪ {s}, ?_, fun g hg y => ?_⟩
  · have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_of_index_eq hc y.2]; exact hα
    have := St.classMap_smul hc g y.1 α s hu
    rw [S.Gp_res g hg] at this
    rw [fiberPerm_apply, fiberPerm_apply, e]
    exact this
  · exact (Desingularization.AbsorbingWords.isRkFinite_range _ α).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  · apply Subtype.ext
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_of_index_eq hc y.2]; exact hα
    have h1 : (fun i => S.res g.val (α i)) = α := funext fun i => hg _ (Or.inl ⟨i, rfl⟩)
    have h2 : S.res g.val s = s := hg _ (Or.inr rfl)
    have := St.classMap_smul hc g.val y.1 α s hu
    rw [h1, h2] at this
    rw [fiberPerm_apply, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, this, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, fiberPerm_apply]

open Classical in
noncomputable def fiberPermElem (y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) (s : κ) : S.finiteRankSupportSubgroup y₀ :=
  if hα : aeval α (St.reducedDenominator hc y₀) ≠ 0 then ⟨_, St.fiberPerm_mem_finiteRankSupportSubgroup hc hsh hinf hn hα s⟩ else 1

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end FiberPermutation

section WordLetters

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordSetup

variable {m : ℕ} (ε : Fin m → ℤ)

noncomputable def factorLetter (j : Fin m) : Letter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N) :=
  ((fun i => Sum.inl (j, i)), if ε j < 0 then -X (Sum.inr j) else X (Sum.inr j))

noncomputable def wordLetters (js : List (Fin m)) : List (Letter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)) :=
  js.flatMap fun j => List.replicate (ε j).natAbs (factorLetter ε j)

theorem exists_eq_factorLetter_of_mem_wordLetters {js : List (Fin m)} {l : Letter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)}
    (h : l ∈ wordLetters ε js) : ∃ j, l = factorLetter ε j := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
  exact ⟨j, List.eq_of_mem_replicate hj⟩

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end WordLetters
