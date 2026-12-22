module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.CompleteValuedFields.AmalgamationDefs

@[expose] public section

section MoveAlongIsometry

section LinearPartSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def linearPart (ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Matrix (Fin m) (Fin m) P :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (ρ a)

lemma coeff_single_monomialSubst_eq_zero {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (ρ a) = 0)
    (d : Fin m →₀ ℕ) (b : Fin m) (hd : ∀ a, d ≠ Finsupp.single a 1) :
    coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ d) = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_neg]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  · apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 d
    rw [Finsupp.degree_single]
    have h1 : d.degree ≠ 0 := fun h => hd0 ((Finsupp.degree_eq_zero_iff d).1 h)
    have h2 : d.degree ≠ 1 := fun h => by
      have : d ∈ {d : Fin m →₀ ℕ | d.degree = 1} := h
      rw [← Finsupp.range_single_one] at this
      obtain ⟨a, rfl⟩ := this
      exact hd a rfl
    omega

lemma coeff_single_subst {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (ρ a) = 0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (b : Fin m) :
    coeff (Finsupp.single b 1) (subst ρ f) =
      ∑ a, coeff (Finsupp.single a 1) f * coeff (Finsupp.single b 1) (ρ a) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun a : Fin m => Finsupp.single a 1)]
  · rw [Finset.sum_image (fun a _ a' _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    push Not at hne
    exact hd (by
      rw [show (d.prod fun s e => ρ s ^ e) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ d from rfl,
        coeff_single_monomialSubst_eq_zero h0 d b (fun a h => hne a h.symm), smul_zero])

lemma linearPart_subst {σ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (σ a) = 0) :
    linearPart (fun l => subst σ (τ l)) = linearPart τ * linearPart σ := by
  ext l b
  rw [Matrix.mul_apply]
  simp only [linearPart, Matrix.of_apply]
  exact coeff_single_subst h0 (τ l) b

lemma constantCoeff_formalPartialDeriv (b : Fin m) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma constantCoeff_jacobian (ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian ρ) = (linearPart ρ).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, linearPart, constantCoeff_formalPartialDeriv]

lemma norm_det_linearPart_le_one {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (ρ a)) : ‖(linearPart ρ).det‖ ≤ 1 := by
  rw [← constantCoeff_jacobian]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hi)

lemma hasIntegralCoeffs_subst {ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (ρ a)) (h0 : ∀ a, constantCoeff (ρ a) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst ρ f) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 ρ := fun a => ⟨hi a, by rw [h0, norm_zero]⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hA le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.1 hf))

lemma linearPart_eq_one_of_subst_eq {F ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ a, constantCoeff (ρ a) = 0)
    (hF : ∀ l, F l = subst ρ (F l)) (hdet : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) ≠ 0) : linearPart ρ = 1 := by
  have hA : linearPart F * 1 = linearPart F * linearPart ρ := by
    rw [mul_one]
    ext l b
    rw [Matrix.mul_apply]
    simp only [linearPart, Matrix.of_apply]
    conv_lhs => rw [hF l]
    exact coeff_single_subst h0 (F l) b
  rw [constantCoeff_jacobian] at hdet
  have hu : IsUnit (linearPart F) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  exact (hu.mul_left_cancel hA).symm

end

end Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry

end LinearPartSubstitution

section PolydiscAutomorphismMap

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isPolydiscAutomorphism_subst {c₁ σ τ F : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hc₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c₁) (hc0 : ∀ l, constantCoeff (c₁ l) = 0)
    (hσi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ a)) (hσ0 : ∀ a, constantCoeff (σ a) = 0)
    (hτi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ a)) (hτ0 : ∀ a, constantCoeff (τ a) = 0)
    (hF : ∀ l, F l = subst σ (subst τ (F l))) (hdet : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun l => subst σ (c₁ l)) ∧ ∀ l, constantCoeff (subst σ (c₁ l)) = 0 := by
  have hs0 : ∀ l, constantCoeff (subst σ (c₁ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hσ0) hσ0 (hc0 l)
  have hρ0 : ∀ l, constantCoeff (subst σ (τ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hσ0) hσ0 (hτ0 l)
  have hF' : ∀ l, F l = subst (fun l => subst σ (τ l)) (F l) := fun l => by
    conv_lhs => rw [hF l]
    exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ0)
      (hasSubst_of_constantCoeff_zero hσ0) (F l)
  have h1 := linearPart_eq_one_of_subst_eq hρ0 hF' hdet
  rw [linearPart_subst hσ0] at h1
  have hd : (linearPart τ).det * (linearPart σ).det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hn : ‖(linearPart τ).det‖ * ‖(linearPart σ).det‖ = 1 := by rw [← norm_mul, hd, norm_one]
  have ht := norm_det_linearPart_le_one hτi
  have hs := norm_det_linearPart_le_one hσi
  have hσn : ‖(linearPart σ).det‖ = 1 := by
    by_contra hne
    have hlt : ‖(linearPart σ).det‖ < 1 := lt_of_le_of_ne hs hne
    have : ‖(linearPart τ).det‖ * ‖(linearPart σ).det‖ < 1 := by
      calc _ ≤ 1 * ‖(linearPart σ).det‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hlt
    linarith
  refine ⟨⟨fun l => ⟨hasIntegralCoeffs_subst hσi hσ0 (hc₁.1 l).1, by rw [hs0, norm_zero]; exact one_pos⟩, ?_⟩, hs0⟩
  rw [constantCoeff_jacobian, linearPart_subst hσ0, Matrix.det_mul, norm_mul, hσn, mul_one, ← constantCoeff_jacobian]
  exact hc₁.2

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma linearPart_map (h : P →+* Q) (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    linearPart (fun l => map h (c l)) = h.mapMatrix (linearPart c) := by
  ext a b; simp [linearPart, coeff_map]

lemma isPolydiscAutomorphism_map (h : P →+* Q) (hh : ∀ x, ‖h x‖ = ‖x‖) {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun l => map h (c l)) := by
  refine ⟨fun l => ⟨fun I => by rw [coeff_map, hh]; exact (hc.1 l).1 I, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hh, coeff_zero_eq_constantCoeff_apply]
    exact (hc.1 l).2
  · rw [constantCoeff_jacobian, linearPart_map, ← RingHom.map_det, hh, ← constantCoeff_jacobian]
    exact hc.2

lemma constantCoeff_map_eq_zero (h : P →+* Q) {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, constantCoeff (c l) = 0) (l : Fin m) :
    constantCoeff (map h (c l)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc, map_zero]

end

section
variable {k : Type u} [Field k]

abbrev bigExtensionOfIsometry {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B]
    [Algebra k B] (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k B) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) : BigIsometricExtension k A :=
  ⟨B, hB, f, hf⟩

end

end Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry

end PolydiscAutomorphismMap

section MoveAlongIsometry

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B] [Algebra k B]

noncomputable def moveAlongIsometry {ι : K →ₐ[k] A} {M B₀ : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull ι M B₀ m) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) (η : K →ₐ[k] B)
    (hη : ∀ h, f (ι h) = η h) : PolydiscHull η M B₀ m where
  ex := (mapAlgHom (σ := Fin m) f).comp H.ex
  restr h ε hε := by
    simpa [Desingularization.NonarchimedeanAnalysis.IsRestricted, mapAlgHom_apply, coeff_map, hf] using H.restr h ε hε
  const h := by
    show constantCoeff (map (f : A →+* B) (H.ex h)) = η h
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, H.const]
    exact hη h
  cls h hne I hI := by
    show ‖coeff I (map (f : A →+* B) (H.ex h))‖ < ‖η h‖
    rw [coeff_map, ← hη, hf]
    simpa [hf] using H.cls h hne I hI
  base h hB := by
    show map (f : A →+* B) (H.ex h) = C (η h)
    rw [H.base h hB, map_C, ← hη]; rfl
  coord l := by
    have key : ∀ x ∈ Submodule.span A (Set.range H.ex),
        map (f : A →+* B) x ∈ Submodule.span B (Set.range ((mapAlgHom (σ := Fin m) f).comp H.ex)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        exact Submodule.subset_span ⟨h, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
      | smul a x _ ih =>
        rw [show map (f : A →+* B) (a • x) = f a • map (f : A →+* B) x by
          ext n; simp [coeff_map]]
        exact Submodule.smul_mem _ _ ih
    have := key _ (H.coord l)
    rwa [map_X] at this
  trans E' z hz := by
    obtain ⟨g, hG, h1, h2⟩ := H.trans (bigExtensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])) z hz
    have hmap : ∀ F : MvPowerSeries (Fin m) A, map ((bigExtensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])).i : A →+* E'.Q) F =
        map (E'.i : B →+* E'.Q) (map (f : A →+* B) F) := fun F => by
      ext n; simp only [coeff_map]; rfl
    refine ⟨g, hG, fun h => ?_, fun r c hs => ?_⟩
    · have := h1 h
      rw [hmap] at this
      rw [← hη]
      exact this
    · have := h2 r c hs
      simp only [hmap] at this
      exact this
  inv E' g hg r c hs := by
    have hmap : ∀ F : MvPowerSeries (Fin m) A, map ((bigExtensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])).i : A →+* E'.Q) F =
        map (E'.i : B →+* E'.Q) (map (f : A →+* B) F) := fun F => by
      ext n; simp only [coeff_map]; rfl
    have hg' : IsIsometryFixing (Set.range fun h : M =>
        (bigExtensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])).i (ι h)) g := by
      refine ⟨hg.1, fun x hx => hg.2 x ?_⟩
      obtain ⟨h, rfl⟩ := hx
      exact ⟨h, by show E'.i (η h) = E'.i (f (ι h)); rw [hη]⟩
    have := H.inv (bigExtensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])) g hg' r c hs
    simp only [hmap] at this
    exact this

end

end Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry

end MoveAlongIsometry

end MoveAlongIsometry

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

theorem isHullOver_moveAlongIsometry {ι : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} {E₁ E : BigIsometricExtension k P}
    (f : E₁.Q →ₐ[k] E.Q) (hf : ∀ x, ‖f x‖ = ‖x‖) (gi : P →ₐ[k] E.Q) (hgi : ∀ x, ‖gi x‖ = ‖x‖)
    (hfgi : ∀ c, f (E₁.i c) = gi c) (η : K →ₐ[k] E.Q) (hη : ∀ h, gi (ι h) = η h)
    {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {H : PolydiscHull (E₁.i.comp ι) M B₀ m} {Ψ₁ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E₁.Q}
    {Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q} (hΨ : IsUniversalPolydisc ι M B₀ Ψ) (hΨ₁ : ∀ h, Ψ₁ h = map (E₁.i : P →+* E₁.Q) (Ψ h))
    (hO : IsHullOver H Ψ₁) (hΨ' : IsUniversalPolydisc η M B₀ Ψ')
    (hη' : ∀ h, f ((E₁.i.comp ι) h) = η h) : IsHullOver (moveAlongIsometry H f hf η hη') Ψ' := by
  have hnorm : ∀ h : K, ‖η h‖ = ‖ι h‖ := fun h => by rw [← hη, hgi]
  obtain ⟨σ, hσ, hσeq⟩ := hΨ.max (bigExtensionOfIsometry E.big gi hgi) m Ψ'
    (fun h => by rw [hΨ'.const h]; exact (hη h).symm)
    (fun h I => (hΨ'.contr h I).trans (hnorm h).le)
    (fun h hB => by rw [hΨ'.base h hB]; exact congrArg C (hη h).symm)
  obtain ⟨τ, hτ, hτeq⟩ := hΨ'.max (bigExtensionOfIsometry E.big (AlgHom.id k E.Q) (fun _ => rfl)) m
    ((mapAlgHom (σ := Fin m) gi).comp Ψ)
    (fun h => by
      show constantCoeff (map (gi : P →+* E.Q) (Ψ h)) = η h
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hΨ.const]
      exact hη h)
    (fun h I => by
      show ‖coeff I (map (gi : P →+* E.Q) (Ψ h))‖ ≤ ‖η h‖
      rw [coeff_map]; exact ((hgi _).trans_le (hΨ.contr h I)).trans (hnorm h).ge)
    (fun h hB => by
      show map (gi : P →+* E.Q) (Ψ h) = C (η h)
      rw [hΨ.base h hB, map_C]; exact congrArg C (hη h))
  have hid : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q,
      map ((bigExtensionOfIsometry E.big (AlgHom.id k E.Q) (fun _ => rfl)).i : E.Q →+* E.Q) F = F := fun F => by
    ext n; simp only [coeff_map]; rfl
  obtain ⟨y, hy, -⟩ := hΨ'.et
  have hF : ∀ l, Ψ' (y l) = subst σ (subst τ (Ψ' (y l))) := fun l => by
    have h2 := hτeq (y l)
    rw [hid] at h2
    rw [← h2]
    exact hσeq (y l)
  obtain ⟨c₁, hc₁, hc₁0, hc₁eq⟩ := hO
  obtain ⟨hA, hA0⟩ := isPolydiscAutomorphism_subst (isPolydiscAutomorphism_map (f : E₁.Q →+* E.Q) hf hc₁) (constantCoeff_map_eq_zero _ hc₁0)
    (fun a => (hσ a).1) (fun a => (hσ a).2) (fun a => (hτ a).1) (fun a => (hτ a).2) hF hy.1
  refine ⟨_, hA, hA0, fun h => ?_⟩
  have hS0 := hasSubst_of_constantCoeff_zero hc₁0
  have hS1 := hasSubst_of_constantCoeff_zero (constantCoeff_map_eq_zero (f : E₁.Q →+* E.Q) hc₁0)
  have hS2 := hasSubst_of_constantCoeff_zero fun a => (hσ a).2
  calc subst (fun l => subst σ (map (f : E₁.Q →+* E.Q) (c₁ l))) ((moveAlongIsometry H f hf η hη').ex h)
      = subst σ (subst (fun l => map (f : E₁.Q →+* E.Q) (c₁ l))
          (map (f : E₁.Q →+* E.Q) (H.ex h))) := (subst_comp_subst_apply hS1 hS2 _).symm
    _ = subst σ (map (f : E₁.Q →+* E.Q) (subst c₁ (H.ex h))) := by rw [map_subst hS0]
    _ = subst σ (map (f : E₁.Q →+* E.Q) (map (E₁.i : P →+* E₁.Q) (Ψ h))) := by rw [hc₁eq, hΨ₁]
    _ = subst σ (map ((bigExtensionOfIsometry E.big gi hgi).i : P →+* E.Q) (Ψ h)) := by
      congr 1; ext n; simp only [coeff_map]; exact hfgi _
    _ = Ψ' h := (hσeq h).symm

theorem exists_isHullOver_of_isometry {ι : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} {E₁ E : BigIsometricExtension k P}
    (e : E₁.Q →ₐ[k] E.Q) (he : ∀ x, ‖e x‖ = ‖x‖) (hec : ∀ c, e (E₁.i c) = E.i c)
    (g : E.Q ≃ₐ[k] E.Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (η : K →ₐ[k] E.Q) (hgη : ∀ h, g (E.i (ι h)) = η h)
    {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {H : PolydiscHull (E₁.i.comp ι) M B₀ m} {Ψ₁ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E₁.Q}
    {Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q} (hΨ : IsUniversalPolydisc ι M B₀ Ψ) (hΨ₁ : ∀ h, Ψ₁ h = map (E₁.i : P →+* E₁.Q) (Ψ h))
    (hO : IsHullOver H Ψ₁) (hΨ' : IsUniversalPolydisc η M B₀ Ψ') : ∃ H' : PolydiscHull η M B₀ m, IsHullOver H' Ψ' := by
  have hf : ∀ x, ‖((g : E.Q →ₐ[k] E.Q).comp e) x‖ = ‖x‖ := fun x => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, he]
  have hgi : ∀ x, ‖((g : E.Q →ₐ[k] E.Q).comp E.i) x‖ = ‖x‖ := fun x => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, E.iso]
  have hfgi : ∀ c, ((g : E.Q →ₐ[k] E.Q).comp e) (E₁.i c) = ((g : E.Q →ₐ[k] E.Q).comp E.i) c :=
    fun c => by rw [AlgHom.comp_apply, AlgHom.comp_apply, hec]
  have hη : ∀ h, ((g : E.Q →ₐ[k] E.Q).comp E.i) (ι h) = η h := fun h => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hgη]
  have hη' : ∀ h, ((g : E.Q →ₐ[k] E.Q).comp e) ((E₁.i.comp ι) h) = η h := fun h => by
    rw [AlgHom.comp_apply E₁.i, hfgi, hη]
  exact ⟨_, isHullOver_moveAlongIsometry _ hf _ hgi hfgi η hη hΨ hΨ₁ hO hΨ' hη'⟩

theorem exists_common_isometric_extension (hA : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hB : FiberSystems.ExistsBigIsometricExtension k) (Ea Eb : BigIsometricExtension k P) :
    ∃ (E₁ : BigIsometricExtension k P) (fa : Ea.Q →ₐ[k] E₁.Q) (fb : Eb.Q →ₐ[k] E₁.Q), (∀ x, ‖fa x‖ = ‖x‖) ∧
      (∀ x, ‖fb x‖ = ‖x‖) ∧ (∀ c, fa (Ea.i c) = E₁.i c) ∧ (∀ c, fb (Eb.i c) = E₁.i c) := by
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomp⟩ :=
    hA P Ea.Q Eb.Q (Ea.i : P →+* Ea.Q) (Eb.i : P →+* Eb.Q) (fun x => ⟨Ea.iso x, Eb.iso x⟩)
  letI : Algebra k S := (f₁.comp (algebraMap k Ea.Q)).toAlgebra
  have hc : ∀ x, f₂ (Eb.i x) = f₁ (Ea.i x) := fun x =>
    (congrArg (fun F : P →+* S => F x) hcomp).symm
  let fa : Ea.Q →ₐ[k] S := { f₁ with commutes' := fun c => rfl }
  have hfb : ∀ c, f₂ (algebraMap k Eb.Q c) = algebraMap k S c := fun c => by
    show f₂ (algebraMap k Eb.Q c) = f₁ (algebraMap k Ea.Q c)
    rw [← Eb.i.commutes, ← Ea.i.commutes]; exact hc _
  let fb : Eb.Q →ₐ[k] S := { f₂ with commutes' := hfb }
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k S c‖ = 1 := fun c hc0 => by
    show ‖f₁ (algebraMap k Ea.Q c)‖ = 1
    rw [hf₁]; exact Ea.big.triv c hc0
  obtain ⟨Q, _, _, _, i, hQ, hi, -⟩ := hB S htriv 0
  refine ⟨bigExtensionOfIsometry hQ ((i.comp fa).comp Ea.i) (fun x => ?_), i.comp fa, i.comp fb, fun x => ?_,
    fun x => ?_, fun c => rfl, fun c => ?_⟩
  · show ‖i (f₁ (Ea.i x))‖ = ‖x‖
    rw [hi, hf₁, Ea.iso]
  · show ‖i (f₁ x)‖ = ‖x‖
    rw [hi, hf₁]
  · show ‖i (f₂ x)‖ = ‖x‖
    rw [hi, hf₂]
  · show i (f₂ (Eb.i c)) = i (f₁ (Ea.i c))
    rw [hc]

end

end Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry
