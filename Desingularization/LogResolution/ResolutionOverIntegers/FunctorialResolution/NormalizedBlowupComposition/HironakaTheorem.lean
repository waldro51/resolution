import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter

section ReducedBlowup

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

theorem ReducedSections.isReduced_sections_of_le {Z : Scheme.{u}} (W : Z.Opens) [IsReduced (W : Scheme.{u})]
    (B : Z.Opens) (hB : B ≤ W) : _root_.IsReduced Γ(Z, B) := by
  have e : W.ι ''ᵁ (W.ι ⁻¹ᵁ B) = B := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hB
  have : _root_.IsReduced Γ(Z, W.ι ''ᵁ (W.ι ⁻¹ᵁ B)) :=
    isReduced_of_injective (W.ι.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ B))).hom
      (asIso (W.ι.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ B)))).commRingCatIsoToRingEquiv.injective
  rw [e] at this
  exact this

theorem blowupReducedAndDense : BlowupReducedAndDense.{u} := by
  intro X Z π I hbl hX
  have hbl' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := hbl
  have hiso := Desingularization.Blowup.blowupIsIsoOffCenter X Z π I hbl'
  have hW : IsReduced ((π ⁻¹ᵁ I.support.compl : Z.Opens) : Scheme.{u}) :=
    isReduced_of_isOpenImmersion (π ∣_ I.support.compl)
  have hEC := hbl.1
  have hsub : ∀ (V : Z.affineOpens) (f : Γ(Z, V.1)),
      (I.comap π).ideal V = Ideal.span {f} → Z.basicOpen f ≤ π ⁻¹ᵁ I.support.compl := by
    intro V f hV y hy
    have hyV : y ∈ V.1 := Z.basicOpen_le f hy
    show π y ∉ I.support
    intro hmem
    have h1 : y ∈ (I.comap π).support := by
      rw [IdealSheafData.support_comap]; exact hmem
    rw [IdealSheafData.mem_support_iff_of_mem hyV, hV, Scheme.mem_zeroLocus_iff] at h1
    exact h1 f (Ideal.mem_span_singleton_self f) hy
  have hred : ∀ (V : Z.affineOpens) (f : Γ(Z, V.1)), f ∈ nonZeroDivisors Γ(Z, V.1) →
      (I.comap π).ideal V = Ideal.span {f} → _root_.IsReduced Γ(Z, V.1) := by
    intro V f hf hV
    have hB : _root_.IsReduced Γ(Z, Z.basicOpen f) :=
      ReducedSections.isReduced_sections_of_le _ _ (hsub V f hV)
    let := V.2.isLocalization_basicOpen f
    exact isReduced_of_injective (algebraMap Γ(Z, V.1) Γ(Z, Z.basicOpen f))
      (IsLocalization.injective _ (Submonoid.powers_le.mpr hf))
  have hZ : IsReduced Z := by
    have (x : Z) : _root_.IsReduced (Z.presheaf.stalk x) := by
      obtain ⟨V, f, hxV, hf, hV⟩ := hEC x
      have hR := hred V f hf hV
      let := Z.presheaf.algebra_section_stalk ⟨x, hxV⟩
      have := V.2.isLocalization_stalk ⟨x, hxV⟩
      exact isReduced_localizationPreserves (R := Γ(Z, V.1))
        (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (Z.presheaf.stalk x) hR
    exact isReduced_of_isReduced_stalk Z
  refine ⟨hZ, ?_⟩
  rw [dense_iff_inter_open]
  rintro O hO ⟨z, hz⟩
  obtain ⟨V, f, hzV, hf, hV⟩ := hEC z
  obtain ⟨g, hgO, hzg⟩ := V.2.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨z, hz⟩ hzV
  have hne : Z.basicOpen (g * f) ≠ ⊥ := by
    intro h
    rw [basicOpen_eq_bot_iff, mul_right_mem_nonZeroDivisors_eq_zero_iff hf] at h
    subst h
    simp at hzg
  obtain ⟨y, hy⟩ : (Z.basicOpen (g * f) : Set Z).Nonempty := by
    by_contra h'
    exact hne ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h')
  rw [Scheme.basicOpen_mul] at hy
  exact ⟨y, hgO hy.1, hsub V f hV hy.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

end ReducedBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

namespace HironakaTheorem

namespace DensePreimageBlowup

theorem dense_preimage_of_isBlowupAlongIdealSheaf {X Z : Scheme.{u}} (π : Z ⟶ X) (I : X.IdealSheafData)
    (hbl : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (hX : IsReduced X) (D : Set X) (hD : Dense D) : Dense (π.base ⁻¹' D) := by
  have hdense := (blowupReducedAndDense X Z π I hbl hX).2
  have hiso := Desingularization.Blowup.blowupIsIsoOffCenter X Z π I hbl
  have hg : IsOpenImmersion ((π ⁻¹ᵁ I.support.compl).ι ≫ π) := by
    rw [← morphismRestrict_ι]; infer_instance
  rw [dense_iff_inter_open] at hdense hD ⊢
  intro W hW hWne
  obtain ⟨w, hwW, hwO⟩ := hdense W hW hWne
  have hwO' : w ∈ (π ⁻¹ᵁ I.support.compl : Z.Opens) := hwO
  set O : Z.Opens := π ⁻¹ᵁ I.support.compl with hO
  obtain ⟨p, hp⟩ : ∃ p : O, O.ι.base p = w := ⟨⟨w, hwO'⟩, rfl⟩
  set W' : Set O := O.ι.base ⁻¹' W with hW'
  have hW'o : IsOpen W' := hW.preimage O.ι.base.hom.continuous
  have himo : IsOpen ((O.ι ≫ π).base '' W') := (O.ι ≫ π).isOpenEmbedding.isOpenMap _ hW'o
  have hpW : p ∈ W' := by
    show O.ι p ∈ W
    rw [hp]; exact hwW
  obtain ⟨x, ⟨q, hqW, rfl⟩, hxD⟩ := hD _ himo ⟨_, p, hpW, rfl⟩
  refine ⟨O.ι.base q, hqW, ?_⟩
  show π.base (O.ι.base q) ∈ D
  have : (O.ι ≫ π).base q = π.base (O.ι.base q) := rfl
  rw [← this]
  exact hxD

end DensePreimageBlowup

end HironakaTheorem

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
