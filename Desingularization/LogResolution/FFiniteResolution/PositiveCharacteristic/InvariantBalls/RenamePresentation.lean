module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ConstantCoeffSectionUniqueness
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section CoeffLinearExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ : σ => (1 : ℝ)) d = 1 := by simp [radiusPow]

theorem sum_mem_support_and_apply_sum_le (w : SeminormPoint k K) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seminormPoint_apply_zero, ht]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, le_trans (w.add _ h1.1 _ h2.1) (max_le h1.2 h2.2)⟩

theorem isInvariantUnderUnitPolydisc_constMove (w : SeminormPoint k K) : IsInvariantUnderUnitPolydisc w (constMove k σ : K → MvPowerSeries σ K) := by
  classical
  intro f hf
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [constant_apply_eq_C, coeff_C]
    split_ifs
    · exact hf
    · exact w.R.zero_mem
  · rw [constant_apply_eq_C, coeff_C, radiusPow_one, mul_one]
    split_ifs
    · exact le_rfl
    · rw [seminormPoint_apply_zero]
      exact w.nonneg f

theorem mem_bot_primeSubfield_iff {x : K} : x ∈ (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) ↔ ∃ c : Desingularization.LogResolution.primeSubfield k, algebraMap (Desingularization.LogResolution.primeSubfield k) K c = x := by
  rw [Algebra.mem_bot]
  rfl

theorem powerSeriesHom_eq_C_of_mem_bot (τ : PowerSeriesHom k K σ) {x : K} (hx : x ∈ (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K)) : τ x = C x := by
  obtain ⟨c, rfl⟩ := mem_bot_primeSubfield_iff.1 hx
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]

theorem coeff_coeffLinearExtension (τ : K → MvPowerSeries σ K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    ∃ s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)), (∀ e, e ∈ s ↔ e.1 + e.2 = d) ∧
      coeff d (coeffLinearExtension τ F) = ∑ e ∈ s, coeff e.1 (τ (coeff e.2 F)) := by
  classical
  exact ⟨Finset.HasAntidiagonal.antidiagonal d, fun e => Finset.HasAntidiagonal.mem_antidiagonal,
    by unfold coeffLinearExtension; rfl⟩

theorem coeffLinearExtension_eq_self_of_hasCoeffsIn_bot (τ : PowerSeriesHom k K σ) (u : MvPowerSeries σ K) (hu : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) u) :
    coeffLinearExtension τ u = u := by
  classical
  ext d
  obtain ⟨s, hs, he⟩ := coeff_coeffLinearExtension τ u d
  rw [he, Finset.sum_eq_single ((0 : σ →₀ ℕ), d)]
  · rw [powerSeriesHom_eq_C_of_mem_bot τ (hu _), coeff_zero_C]
  · intro e he1 hne
    have h1 : e.1 ≠ 0 := by
      intro h0
      apply hne
      have := (hs e).1 he1
      rw [h0, zero_add] at this
      exact Prod.ext h0 this
    rw [powerSeriesHom_eq_C_of_mem_bot τ (hu _), coeff_C, if_neg h1]
  · intro h
    exact absurd ((hs _).2 (zero_add d)) h

theorem isBoundedOnPolydisc_coeffLinearExtension (w : SeminormPoint k K) {τ : PowerSeriesHom k K σ} (hτ : IsInvariantUnderUnitPolydisc w τ) {F : MvPowerSeries σ K} {t : ℝ} (ht : 0 ≤ t)
    (hF : IsBoundedOnPolydisc w (fun _ => 1) F t) : IsBoundedOnPolydisc w (fun _ => 1) (coeffLinearExtension τ F) t := by
  have key : ∀ d, coeff d (coeffLinearExtension τ F) ∈ w.R ∧ w.v (coeff d (coeffLinearExtension τ F)) ≤ t := by
    intro d
    obtain ⟨s, -, he⟩ := coeff_coeffLinearExtension τ F d
    rw [he]
    refine sum_mem_support_and_apply_sum_le w s _ ht fun e _ => ?_
    have hg := hF.1 e.2
    have hgv : w.v (coeff e.2 F) ≤ t := by
      have := hF.2 e.2
      rwa [radiusPow_one, mul_one] at this
    have h2 := hτ (coeff e.2 F) hg
    have h3 := h2.2 e.1
    rw [radiusPow_one, mul_one] at h3
    exact ⟨h2.1 e.1, le_trans h3 hgv⟩
  exact ⟨fun d => (key d).1, fun d => by rw [radiusPow_one, mul_one]; exact (key d).2⟩

theorem hasCoeffsIn_bot_sub_one {u : MvPowerSeries σ K} (hu : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) u) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (u - 1) := by
  classical
  intro d
  rw [map_sub, coeff_one]
  refine Subalgebra.sub_mem _ (hu d) ?_
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end CoeffLinearExtension

section TorusFamilyInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isInvariantUnderUnitPolydisc_mul_of_isTorusFamily (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {i₀ : Fin j}
    {q : LocalPresentation k K} (hqfix : IsInvariantUnderUnitPolydisc η q.τ) (hq : IsTorusFamily K₀ χ i₀ q) (u₀ : MvPowerSeries Unit K)
    (hu : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) u₀) (hu1 : constantCoeff u₀ = 1) :
    ∃ α : PowerSeriesHom k K Unit, IsInvariantUnderUnitPolydisc η α ∧ (∀ f ∈ K₀, α f = C f) ∧ α (χ i₀) = C (χ i₀) * u₀ ∧
      ∀ i, i ≠ i₀ → α (χ i) = C (χ i) := by
  classical
  obtain ⟨l, hq0, hqχ⟩ := hq
  let c : Fin q.N → MvPowerSeries Unit K := fun l' => if l' = l then u₀ - 1 else 0
  have hc0 : ∀ l', constantCoeff (c l') = 0 := fun l' => by
    simp only [c]; split_ifs
    · rw [map_sub, hu1, map_one, sub_self]
    · exact map_zero _
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  let α : PowerSeriesHom k K Unit := ((substAlgHom hcs).restrictScalars (⊥ : Subfield k)).comp q.τ
  have hα : ∀ f, α f = subst c (q.τ f) := fun f => by
    simp only [α, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]
  have hsC : ∀ f : K, subst c (C f : MvPowerSeries (Fin q.N) K) = C f := fun f => subst_C f
  refine ⟨α, ?_, fun f hf => by rw [hα, hq0 f hf, hsC], ?_, fun i hi => by rw [hα, hqχ i, if_neg hi, hsC]⟩
  · intro f hf
    rw [hα]
    refine hGaussBoundRules.subst (fun _ => zero_le_one) (fun _ => zero_le_one) (hqfix f hf) (fun l' => ⟨hc0 l', ?_, ?_⟩)
    · intro d; simp only [c]; split_ifs
      · exact GlobalPresentations.mem_of_mem_primeSubfield_bot η.R (hasCoeffsIn_bot_sub_one hu d)
      · rw [map_zero]; exact η.R.zero_mem
    · intro d
      rw [radiusPow_one, mul_one]
      simp only [c]; split_ifs
      · obtain ⟨c', hc'⟩ := mem_bot_primeSubfield_iff.1 (hasCoeffsIn_bot_sub_one hu d)
        rw [← hc']; exact η.triv c'
      · rw [map_zero, seminormPoint_apply_zero]; exact zero_le_one
  · rw [hα, hqχ i₀, if_pos rfl, subst_mul hcs, hsC, subst_add hcs, subst_X hcs]
    have h1 : subst c (1 : MvPowerSeries (Fin q.N) K) = 1 := by
      rw [← map_one (C : K →+* MvPowerSeries (Fin q.N) K), hsC, map_one]
    rw [h1]; simp only [c, if_pos rfl]; ring

theorem isInvariantUnderUnitPolydisc_of_isTorusFamily (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hGaussBoundRules : GaussBoundRules k) {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
    (hV : IsPureTranscendentalBy K₀.val χ) (η : SeminormPoint k K) (hT : ∀ i, ∃ q : LocalPresentation k K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsTorusFamily K₀ χ i q)
    (β : PowerSeriesHom k K Unit) (h0 : ∀ f ∈ K₀, β f = C f) (hχ : ∀ i, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) β (χ i)) :
    IsInvariantUnderUnitPolydisc η β := by
  classical
  suffices H : ∀ S : Finset (Fin j), ∀ β : PowerSeriesHom k K Unit, (∀ f ∈ K₀, β f = C f) →
      (∀ i, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) β (χ i)) → (∀ i ∉ S, β (χ i) = C (χ i)) → IsInvariantUnderUnitPolydisc η β from
    H Finset.univ β h0 hχ (fun i hi => absurd (Finset.mem_univ i) hi)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro β h0 _ h1
    have e : β = constMove k Unit := PowerSeriesHomExtension.algHom_ext_of_range_algebraMap_subset _ β (constMove k Unit) hV.2 (by
      rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
      · rw [constant_apply_eq_C]; exact h0 _ f.2
      · rw [constant_apply_eq_C]; exact h1 i (Finset.notMem_empty i))
    rw [e]; exact isInvariantUnderUnitPolydisc_constMove η
  | @insert i₀ S hi₀ ih =>
    intro β h0 hχ h1
    obtain ⟨u₀, hu₀, hu₀c, hβ₀⟩ := hχ i₀
    have hβc : ∀ a, constantCoeff (β (χ a)) = χ a := fun a => by
      obtain ⟨u, -, hu1, hu⟩ := hχ a
      rw [hu, map_mul, constantCoeff_C, hu1, mul_one]
    let ψ : ↥K₀ →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit K := (constMove k Unit).comp (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom K₀.val.toRingHom)
    let w : Fin j → MvPowerSeries Unit K := fun a => if a = i₀ then C (χ a) else β (χ a)
    obtain ⟨β', hβ'mv, hβ'i, hβ'v⟩ := hPowerSeriesHomExtensionLaws.ext (K := ↥K₀) K₀.val χ ψ w hV.1 hV.2
      (fun f => by simp only [ψ, AlgHom.comp_apply, Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom_apply, constant_apply_eq_C, constantCoeff_C]; rfl)
      (fun a => by simp only [w]; split_ifs
                   · rw [constantCoeff_C]
                   · exact hβc a)
    have hβ'0 : ∀ f ∈ K₀, β' f = C f := fun f hf => by
      have := hβ'i ⟨f, hf⟩
      simp only [ψ, AlgHom.comp_apply, Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom_apply, constant_apply_eq_C] at this
      exact this
    have hfix' : IsInvariantUnderUnitPolydisc η β' := by
      refine ih β' hβ'0 (fun i => ?_) (fun i hi => ?_)
      · unfold IsUnitMultiple; rw [hβ'v]; simp only [w]; split_ifs
        · exact ⟨1, fun d => by
            rw [coeff_one]; split_ifs
            · exact Subalgebra.one_mem _
            · exact Subalgebra.zero_mem _, map_one _, (mul_one _).symm⟩
        · exact hχ i
      · rw [hβ'v]; simp only [w]; split_ifs with h
        · rfl
        · exact h1 i (by simp [h, hi])
    obtain ⟨q, hqfix, hq⟩ := hT i₀
    obtain ⟨α, hαfix, hα0, hαχ, hαχ'⟩ := exists_isInvariantUnderUnitPolydisc_mul_of_isTorusFamily hGaussBoundRules η hqfix hq u₀ hu₀ hu₀c
    obtain ⟨θ, hθ, -, hθC, -, -⟩ := hPowerSeriesHomExtensionLaws.til β' hβ'mv
    have key : β = θ.toAlgHom.comp α := by
      refine PowerSeriesHomExtension.algHom_ext_of_range_algebraMap_subset _ β _ hV.2 ?_
      rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
      · show β f = θ (α f)
        rw [h0 _ f.2, hα0 _ f.2, hθC, hβ'0 _ f.2]
      · show β (χ i) = θ (α (χ i))
        by_cases hi : i = i₀
        · subst hi
          rw [hαχ, map_mul, hθC, hβ₀, hθ, coeffLinearExtension_eq_self_of_hasCoeffsIn_bot β' u₀ hu₀, hβ'v]
          simp only [w, if_pos rfl]
        · rw [hαχ' i hi, hθC, hβ'v]; simp only [w, if_neg hi]
    intro f hf
    have e : β f = coeffLinearExtension β' (α f) := by rw [key, ← hθ]; rfl
    rw [e]
    exact isBoundedOnPolydisc_coeffLinearExtension η hfix' (η.nonneg f) (hαfix f hf)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end TorusFamilyInvariance

section RenamePresentation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def rename (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) : PowerSeriesHom k K σ' :=
  ((renameEquiv K e).toAlgHom.restrictScalars (⊥ : Subfield k)).comp τ

theorem renameEquiv_eq_rename (e : σ ≃ σ') (F : MvPowerSeries σ K) : renameEquiv K e F = MvPowerSeries.rename (⇑e) F := rfl

theorem rename_apply (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (f : K) : rename e τ f = renameEquiv K e (τ f) := rfl

theorem coeff_renameEquiv (e : σ ≃ σ') (F : MvPowerSeries σ K) (x : σ' →₀ ℕ) :
    coeff x (renameEquiv K e F) = coeff (Finsupp.equivMapDomain e.symm x) F := by
  have hx : x = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm x) := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    show x (e b) = (Finsupp.embDomain e.toEmbedding _) (e.toEmbedding b)
    rw [Finsupp.embDomain_apply]; simp
  rw [renameEquiv_eq_rename]; conv_lhs => rw [hx]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_renameEquiv_iff (e : σ ≃ σ') (F : MvPowerSeries σ K) (S : Set K) :
    HasCoeffsIn S (renameEquiv K e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    have hd : Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e d) = d := by ext a; simp
    rwa [coeff_renameEquiv, hd] at this
  · intro h d; rw [coeff_renameEquiv]; exact h _

theorem renameEquiv_C (e : σ ≃ σ') (a : K) : renameEquiv K e (C a : MvPowerSeries σ K) = C a := by
  rw [renameEquiv_eq_rename, rename_C]

theorem isConstantCoeffSection_rename (e : σ ≃ σ') {τ : PowerSeriesHom k K σ} (h : IsConstantCoeffSection τ) : IsConstantCoeffSection (rename e τ) := by
  intro f; rw [rename_apply, renameEquiv_eq_rename, constantCoeff_rename, h f]

theorem preserves_rename_iff (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (S : Set K) : Preserves (rename e τ) S ↔ Preserves τ S := by
  constructor
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).1 (h f hf)
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).2 (h f hf)

theorem isUnitMultiple_of_rename (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) {S : Set K} {m : K} (h : IsUnitMultiple S (rename e τ) m) :
    IsUnitMultiple S τ m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨(renameEquiv K e).symm u, ?_, ?_, ?_⟩
  · rw [renameEquiv_symm]; exact (hasCoeffsIn_renameEquiv_iff e.symm u S).2 hu
  · rw [renameEquiv_symm, renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · have : τ m = (renameEquiv K e).symm (rename e τ m) := by rw [rename_apply, AlgEquiv.symm_apply_apply]
    rw [this, hm, map_mul, ← renameEquiv_C e.symm m, ← renameEquiv_symm]

theorem preservesRingAndMonomials_of_rename {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (h : C₁.PreservesRingAndMonomials (rename e τ)) :
    C₁.PreservesRingAndMonomials τ :=
  ⟨(preserves_rename_iff e τ _).1 h.1, fun i => isUnitMultiple_of_rename e τ (h.2 i)⟩

noncomputable def presentationOfMove (τ : PowerSeriesHom k K Unit) (h : IsConstantCoeffSection τ) : LocalPresentation k K where
  N := 1
  τ := rename finOneEquiv.symm τ
  id0 := isConstantCoeffSection_rename _ h
  T := 0
  ε := fun _ => true
  apply_radius := by rw [map_zero, map_zero]

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

noncomputable def extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) (q : LocalPresentation k K) : LocalPresentation k K' where
  N := q.N
  τ := Classical.choose ((hG.extM hV).1 q.τ q.id0)
  id0 := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).1
  T := i q.T
  ε := q.ε
  apply_radius := by
    classical
    ext d
    rw [(Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2.1, q.apply_radius, coeff_C, coeff_C]
    split_ifs <;> simp

theorem isExtensionFixing_extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) (q : LocalPresentation k K) :
    IsExtensionFixing i v q.τ (extendPresentation hG hV q).τ := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2

theorem exists_isTorusOfVariable (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) (b : Fin s) :
    ∃ τ : PowerSeriesHom k K' Unit, IsTorusOfVariable i v b τ := by
  classical
  obtain ⟨τ, -, h1, h2⟩ := hPowerSeriesHomExtensionLaws.ext i v ((constMove k Unit).comp (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom i.toRingHom))
    (fun b' => if b' = b then C (v b') * (1 + X ()) else C (v b')) hV.1 hV.2
    (fun f => by simp only [AlgHom.comp_apply, Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom_apply, constant_apply_eq_C, constantCoeff_C]; rfl)
    (fun b' => by split_ifs <;> simp)
  exact ⟨τ, fun f => by rw [h1]; simp only [AlgHom.comp_apply, Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom_apply, constant_apply_eq_C]; rfl, h2⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end RenamePresentation
