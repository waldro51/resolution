module

public import Desingularization.LogResolution.IsometricExtensions.SubstitutionSystem
public import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry

@[expose] public section

section UniversalPolydiscSubstitution

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.LinearPartJacobian

section
variable {τ σ : Type} {R S : Type u} [CommRing R] [CommRing S]

lemma hasOrderAtLeast_one_map (j : R →+* S) {f : MvPowerSeries τ R} (hf : HasOrderAtLeast 1 f) : HasOrderAtLeast 1 (map j f) :=
  hasOrderAtLeast_one_iff.2 (by rw [constantCoeff_map, hasOrderAtLeast_one_iff.1 hf, map_zero])

lemma constantCoeff_subst_of_hasOrderAtLeast_one [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ i, HasOrderAtLeast 1 (a i)) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_hasOrderAtLeast_one ha
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hs (fun i => hasOrderAtLeast_one_iff.1 (ha i)) (by simp), add_zero]

lemma map_comp_apply {T : Type u} [CommRing T] (i : R →+* S) (j : S →+* T) (f : MvPowerSeries τ R) :
    map (j.comp i) f = map j (map i f) := by
  ext I; simp [coeff_map]

lemma subst_subst_map_eq_subst_map_subst [Finite σ] {τ' : Type} [Finite τ'] (j : R →+* S) (ae : τ' → MvPowerSeries τ S)
    (hae : ∀ s, HasOrderAtLeast 1 (ae s)) {ρ : σ → MvPowerSeries τ' R} (hρ : ∀ b, HasOrderAtLeast 1 (ρ b)) (f : MvPowerSeries σ R) :
    subst (fun b => subst ae (map j (ρ b))) (map j f) = subst ae (map j (subst ρ f)) := by
  have hρj : ∀ b, HasOrderAtLeast 1 (map j (ρ b)) := fun b => hasOrderAtLeast_one_map j (hρ b)
  rw [map_subst (hasSubst_of_hasOrderAtLeast_one hρ), subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one hρj) (hasSubst_of_hasOrderAtLeast_one hae)]

lemma det_linearPartMatrix_map {m : ℕ} {T : Type u} [Field T] {U : Type u} [Field U] (g : T →+* U)
    (f : Fin m → MvPowerSeries (Fin m) T) :
    (linearPartMatrix fun a => map g (f a)).det = g (linearPartMatrix f).det := by
  unfold linearPartMatrix
  rw [RingHom.map_det]
  congr 1
end

section
variable {σ' : Type} [Fintype σ'] {R : Type u} [CommRing R]

lemma hasOrderAtLeast_one_X_equiv (e : σ' ≃ Fin (Fintype.card σ')) :
    ∀ s, HasOrderAtLeast 1 ((fun s => (X (e s) : MvPowerSeries (Fin (Fintype.card σ')) R)) s) := fun s => hasOrderAtLeast_one_X _

lemma subst_X_symm_subst_X (e : σ' ≃ Fin (Fintype.card σ')) (f : MvPowerSeries σ' R) :
    subst (fun t => (X (e.symm t) : MvPowerSeries σ' R)) (subst (fun s => (X (e s) : MvPowerSeries _ R)) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one (hasOrderAtLeast_one_X_equiv e)) (hasSubst_of_hasOrderAtLeast_one fun t => hasOrderAtLeast_one_X _)]
  have : (fun s => subst (fun t => (X (e.symm t) : MvPowerSeries σ' R)) (X (e s) : MvPowerSeries _ R)) = X := by
    funext s
    rw [subst_X (hasSubst_of_hasOrderAtLeast_one fun t => hasOrderAtLeast_one_X _), Equiv.symm_apply_apply]
  rw [this, subst_self]; rfl
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem exists_subst_eq_of_isUniversalPolydisc (hBig : ExistsBigIsometricExtension.{u} k) (η : K →ₐ[k] P) (hPtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1)
    {M B₀ : IntermediateField k K} {m : ℕ} {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hP : DeckTransformations.IsUniversalPolydisc η M B₀ Ψ)
    (y : Fin m → M) (hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hi : IsIsometric i)
    (σ' : Type) [Fintype σ'] (Ψ₁ : M →ₐ[k] MvPowerSeries σ' Q)
    (h1 : ∀ h : M, constantCoeff (Ψ₁ h) = i (η h)) (h2 : ∀ (h : M) I, ‖coeff I (Ψ₁ h)‖ ≤ ‖i (η h)‖)
    (h3 : ∀ h : M, (h : K) ∈ B₀ → Ψ₁ h = C (i (η h))) :
    ∃ τ : Fin m → MvPowerSeries σ' Q, (∀ l, CoeffNormLeOne (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ₁ h = subst τ (map (i : P →+* Q) (Ψ h)) := by
  classical
  have hQtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Q c‖ = 1 := fun c hc => by
    rw [← i.commutes, hi]; exact hPtriv c hc
  obtain ⟨Q', _, _, _, j, hQ'big, hj, -⟩ := hBig Q hQtriv 0
  set e := Fintype.equivFin σ'
  set n' := Fintype.card σ'
  set ae : σ' → MvPowerSeries (Fin n') Q' := fun s => X (e s) with hae_def
  have hae : ∀ s, HasOrderAtLeast 1 (ae s) := hasOrderAtLeast_one_X_equiv e
  have haeI : ∀ s, CoeffNormLeOne (ae s) := fun s => coeffNormLeOne_X _
  set Ψ₃ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q' := substSystem (hasSubst_of_hasOrderAtLeast_one hae) (mapCoeffs j Ψ₁) with hΨ₃
  have hΨ₃a : ∀ h, Ψ₃ h = subst ae (map (j : Q →+* Q') (Ψ₁ h)) := fun h => by simp [hΨ₃]
  let E₂ : DeckTransformations.BigIsometricExtension k P := { Q := Q', big := hQ'big, i := j.comp i, iso := fun x => (hj (i x)).trans (hi x) }
  have hE₂ : ∀ x, E₂.i x = j (i x) := fun x => rfl
  obtain ⟨τ₃, hτ₃, hτ₃eq⟩ := hP.max E₂ n' Ψ₃
    (fun h => by rw [hΨ₃a, constantCoeff_subst_of_hasOrderAtLeast_one hae, constantCoeff_map, h1]; rfl)
    (fun h I => by
      rw [hΨ₃a]
      refine norm_coeff_subst_le hae haeI (norm_nonneg _) (fun J => ?_) I
      rw [coeff_map]; exact ((hj _).trans_le (h2 h J)).trans (hi _).le)
    (fun h hh => by rw [hΨ₃a, h3 h hh, map_C, subst_C]; rfl)
  set φ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun a => Ψ (y a) - C (η (y a)) with hφ
  have hφ0 : ∀ a, constantCoeff (φ a) = 0 := fun a => by simp [hφ, hP.const]
  have hlinφ : (linearPartMatrix φ).det = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) := by
    unfold linearPartMatrix Desingularization.LogResolution.FiberSystems.jacobianAtOrigin; congr 1; ext a b
    simp [hφ, coeff_C]
  set φQ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := fun a => map (i : P →+* Q) (φ a) with hφQ
  have hφQ0 : ∀ a, constantCoeff (φQ a) = 0 := fun a => by simp [hφQ, hφ0]
  have hdetQ : (linearPartMatrix φQ).det ≠ 0 := by
    rw [det_linearPartMatrix_map, hlinφ]; exact (map_ne_zero _).mpr hlin
  have hABQ : linearPartMatrix φQ * (linearPartMatrix φQ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ)
  set ψQ : Fin m → MvPowerSeries σ' Q := fun a => Ψ₁ (y a) - C (i (η (y a))) with hψQ
  have hψQ1 : ∀ a, HasOrderAtLeast 1 (ψQ a) := fun a => hasOrderAtLeast_one_iff.2 (by simp [hψQ, h1])
  obtain ⟨ρ, hρ1, hρ⟩ := exists_subst_eq (E := φQ) (A := linearPartMatrix φQ) (B := (linearPartMatrix φQ)⁻¹) hφQ0
    (fun _ _ => rfl) hABQ hψQ1
  set ρ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q' := fun b => subst ae (map (j : Q →+* Q') (ρ b)) with hρ'
  set φ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q' := fun a => map (j : Q →+* Q') (φQ a) with hφ'
  have hφ'0 : ∀ a, constantCoeff (φ' a) = 0 := fun a => by simp [hφ', hφQ0]
  have hdet' : (linearPartMatrix φ').det ≠ 0 := by
    rw [det_linearPartMatrix_map]; exact (map_ne_zero _).mpr hdetQ
  set ψ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q' := fun a => Ψ₃ (y a) - C (j (i (η (y a)))) with hψ'
  have hτ₃1 : ∀ b, HasOrderAtLeast 1 (τ₃ b) := fun b => hasOrderAtLeast_one_iff.2 (hτ₃ b).2
  have hρ'1 : ∀ b, HasOrderAtLeast 1 (ρ' b) := fun b =>
    hasOrderAtLeast_one_iff.2 (by rw [hρ', constantCoeff_subst_of_hasOrderAtLeast_one hae, constantCoeff_map, hasOrderAtLeast_one_iff.1 (hρ1 b), map_zero])
  have hA : ∀ a, subst τ₃ (φ' a) = ψ' a := fun a => by
    have e1 : φ' a = map (E₂.i : P →+* Q') (Ψ (y a)) - C (j (i (η (y a)))) := by
      simp only [hφ', hφQ, hφ, map_sub, map_C]; rw [← map_comp_apply]; rfl
    rw [e1, subst_sub (hasSubst_of_hasOrderAtLeast_one hτ₃1), subst_C, ← hτ₃eq]
  have hB : ∀ a, subst ρ' (φ' a) = ψ' a := fun a => by
    rw [hφ', subst_subst_map_eq_subst_map_subst (j : Q →+* Q') ae hae hρ1, hρ]
    show subst ae (map (j : Q →+* Q') (ψQ a)) = Ψ₃ (y a) - C (j (i (η (y a))))
    rw [hΨ₃a]
    simp only [hψQ, map_sub, map_C, subst_sub (hasSubst_of_hasOrderAtLeast_one hae), subst_C]
    rfl
  obtain ⟨G, hG1, -, hGX, -⟩ := exists_subst_inverse_of_det_ne_zero hφ'0 hdet'
  have uniq : ∀ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q', (∀ b, HasOrderAtLeast 1 (τ b)) → (∀ a, subst τ (φ' a) = ψ' a) →
      ∀ b, τ b = subst ψ' (G b) := by
    intro τ hτ hτa b
    have hφ'1 : ∀ a, HasOrderAtLeast 1 (φ' a) := fun a => hasOrderAtLeast_one_iff.2 (hφ'0 a)
    rw [← subst_X (R := Q') (hasSubst_of_hasOrderAtLeast_one hτ) b, ← hGX b,
      subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one hφ'1) (hasSubst_of_hasOrderAtLeast_one hτ), funext hτa]
  have hτρ : τ₃ = ρ' := funext fun b => (uniq τ₃ hτ₃1 hA b).trans (uniq ρ' hρ'1 hB b).symm
  refine ⟨ρ, fun l => ⟨?_, hasOrderAtLeast_one_iff.1 (hρ1 l)⟩, fun h => ?_⟩
  · have hr : map (j : Q →+* Q') (ρ l) = subst (fun t => (X (e.symm t) : MvPowerSeries σ' Q')) (ρ' l) := by
      rw [hρ', subst_X_symm_subst_X e]
    have hI : CoeffNormLeOne (map (j : Q →+* Q') (ρ l)) := by
      rw [hr]
      refine coeffNormLeOne_subst (fun t => hasOrderAtLeast_one_X _) (fun t => coeffNormLeOne_X _) ?_
      rw [← hτρ]; exact fun I => (hτ₃ l).1 I
    intro I
    have := hI I
    rwa [coeff_map, show ((j : Q →+* Q') (coeff I (ρ l))) = j (coeff I (ρ l)) from rfl, hj] at this
  · have key : subst ae (map (j : Q →+* Q') (Ψ₁ h)) =
        subst ae (map (j : Q →+* Q') (subst ρ (map (i : P →+* Q) (Ψ h)))) := by
      rw [← hΨ₃a, hτ₃eq, hτρ, ← subst_subst_map_eq_subst_map_subst (j : Q →+* Q') ae hae hρ1, ← map_comp_apply]; rfl
    have key2 := congrArg (subst (fun t => (X (e.symm t) : MvPowerSeries σ' Q'))) key
    rw [subst_X_symm_subst_X e, subst_X_symm_subst_X e] at key2
    ext I
    have := congrArg (coeff I) key2
    rw [coeff_map, coeff_map] at this
    exact j.injective this
end

end Desingularization.LogResolution.FiberSystems.LinearPartJacobian

end UniversalPolydiscSubstitution

section PolydiscAutomorphismCoordinates

open MvPowerSeries Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.LinearPartJacobian

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [Algebra k Q] {m : ℕ}

lemma det_linearPartMatrix_coords_ne_zero {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.LogResolution.FiberSystems.Hull η Ψ) :
    (linearPartMatrix H.hv).det ≠ 0 := by
  intro h0
  have := H.jac
  rw [show Desingularization.LogResolution.FiberSystems.jacobianAtOrigin H.hv = (linearPartMatrix H.hv).det from rfl, h0, norm_zero] at this
  exact zero_ne_one this

theorem X_mem_span_range_expansion {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.LogResolution.FiberSystems.Hull η Ψ)
    (l : Fin m) : (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Set.range H.ex) := by
  have hv1 : ∀ a, HasOrderAtLeast 1 (H.hv a) := fun a => hasOrderAtLeast_one_iff.2 (H.zero a)
  have hs := hasSubst_of_hasOrderAtLeast_one hv1
  obtain ⟨G, -, -, -, hGinv⟩ := exists_subst_inverse_of_det_ne_zero H.zero (det_linearPartMatrix_coords_ne_zero H)
  have hmem := H.mem l
  have hrange : Set.range Ψ = (substAlgHom (R := Q) hs).toLinearMap '' Set.range H.ex := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨H.ex h, ⟨h, rfl⟩, by simp [substAlgHom_apply, H.eq]⟩
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, by simp [substAlgHom_apply, H.eq]⟩
  rw [Desingularization.LogResolution.FiberSystems.spanRange, hrange, Submodule.span_image] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  have : w = X l := by
    have e1 : subst H.hv w = subst H.hv (X l : MvPowerSeries (Fin m) Q) := by
      rw [subst_X hs]; simpa [substAlgHom_apply] using hwv
    have := congrArg (subst G) e1
    rwa [hGinv, hGinv] at this
  exact this ▸ hw

theorem isPolydiscAutomorphism_coords {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.LogResolution.FiberSystems.Hull η Ψ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism H.hv := by
  refine ⟨fun a => ⟨fun I => H.le a I, by rw [H.zero a, norm_zero]; exact zero_lt_one⟩, ?_⟩
  rw [← jacobianAtOrigin_eq_constantCoeff_jacobian]; exact H.jac
end

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {m : ℕ}

lemma supNorm_map (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {σ : Type} (f : MvPowerSeries σ Q) :
    Desingularization.NonarchimedeanAnalysis.supNorm (map g f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  simp only [Desingularization.NonarchimedeanAnalysis.supNorm, coeff_map, hg]

lemma hasBoundedCoeffs_map (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {σ : Type} {f : MvPowerSeries σ Q}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map g f) := by
  obtain ⟨C', hC⟩ := hf; exact ⟨C', fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma hasBoundedCoeffs_sum_smul {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} {η : L →ₐ[k] Q}
    (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Ψ (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hc (h s)⟩

lemma subst_sum_smul {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ a, HasOrderAtLeast 1 (τ a)) {r : ℕ}
    (c : Fin r → Q) (F : Fin r → MvPowerSeries (Fin m) Q) :
    subst τ (∑ s, c s • F s) = ∑ s, c s • subst τ (F s) := by
  have hs := hasSubst_of_hasOrderAtLeast_one hτ
  rw [← substAlgHom_apply hs, map_sum]
  simp only [map_smul, substAlgHom_apply]

lemma map_sum_smul (g : Q →+* Q) {r : ℕ} (c : Fin r → Q) (F : Fin r → MvPowerSeries (Fin m) Q) :
    map g (∑ s, c s • F s) = ∑ s, g (c s) • map g (F s) := by
  rw [map_sum]; simp only [map_smul_eq]

theorem supNorm_sum_map_smul_eq_of_isFiberSystem (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] Q)
    (Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q) (hFib : Desingularization.LogResolution.FiberSystems.IsFiberSystem B y η Ψ₂)
    (hFV3 : ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, Desingularization.LogResolution.FiberSystems.IsContractingPolydisc B η Ψ' →
      ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ' (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₂ (y a)‖ ∧
      (‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₂ (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ' (y a)‖ → Desingularization.LogResolution.FiberSystems.IsFiberSystem B y η Ψ'))
    (g : Q ≃ₐ[k] Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (hfix : ∀ h, g (η h) = η h)
    (r : ℕ) (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Ψ₂ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₂ (h s)) := by
  set gR : Q →+* Q := (g : Q →+* Q)
  have hgR : ∀ x, ‖gR x‖ = ‖x‖ := hg
  set Ψg := mapCoeffs (g : Q →ₐ[k] Q) Ψ₂ with hΨg
  have hΨga : ∀ h, Ψg h = map gR (Ψ₂ h) := fun h => rfl
  have hctr : Desingularization.LogResolution.FiberSystems.IsContractingPolydisc B η Ψg :=
    { const := fun h => by rw [hΨga, constantCoeff_map, hFib.ctr.const]; exact hfix h
      contr := fun h I => by rw [hΨga, coeff_map, hgR]; exact hFib.ctr.contr h I
      cst := fun b hb => by rw [hΨga, hFib.ctr.cst b hb, map_C]; exact congrArg C (hfix b) }
  have hlin : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψg (y a)‖ = ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₂ (y a)‖ := by
    simp only [hΨga]; rw [jacobianAtOrigin_map, hgR]
  have hFibg : Desingularization.LogResolution.FiberSystems.IsFiberSystem B y η Ψg := ((hFV3 Ψg hctr).2 hlin.ge)
  have hid : ∀ f : MvPowerSeries (Fin m) Q, map ((AlgHom.id k Q : Q →ₐ[k] Q) : Q →+* Q) f = f := fun f => by
    ext I; simp [coeff_map]
  have hidc : (AlgHom.id k Q).comp η = η := AlgHom.id_comp η
  obtain ⟨τ, hτ, hτeq⟩ := hFib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Ψg (hidc ▸ hctr)
  obtain ⟨τ', hτ', hτ'eq⟩ := hFibg.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Ψ₂ (hidc ▸ hFib.ctr)
  have hτ1 : ∀ a, HasOrderAtLeast 1 (τ a) := fun a => hasOrderAtLeast_one_iff.2 (hτ a).2
  have hτ'1 : ∀ a, HasOrderAtLeast 1 (τ' a) := fun a => hasOrderAtLeast_one_iff.2 (hτ' a).2
  set x := ∑ s, c s • Ψ₂ (h s)
  set xg := ∑ s, g (c s) • Ψ₂ (h s)
  have hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := hasBoundedCoeffs_sum_smul hFib.ctr.contr c h
  have hxg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs xg := hasBoundedCoeffs_sum_smul hFib.ctr.contr _ h
  have e1 : map gR x = subst τ xg := by
    rw [map_sum_smul, subst_sum_smul hτ1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hΨga, hτeq, hid]; rfl
  have e2 : xg = subst τ' (map gR x) := by
    rw [map_sum_smul, subst_sum_smul hτ'1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hΨga, hτ'eq (h s), hid]; rfl
  apply le_antisymm
  · calc Desingularization.NonarchimedeanAnalysis.supNorm xg = Desingularization.NonarchimedeanAnalysis.supNorm (subst τ' (map gR x)) := by rw [← e2]
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (map gR x) := supNorm_subst_le hτ'1 (fun a => (hτ' a).1) (hasBoundedCoeffs_map gR hgR hx)
      _ = Desingularization.NonarchimedeanAnalysis.supNorm x := supNorm_map gR hgR x
  · calc Desingularization.NonarchimedeanAnalysis.supNorm x = Desingularization.NonarchimedeanAnalysis.supNorm (map gR x) := (supNorm_map gR hgR x).symm
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst τ xg) := by rw [e1]
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm xg := supNorm_subst_le hτ1 (fun a => (hτ a).1) hxg
end

end Desingularization.LogResolution.FiberSystems.LinearPartJacobian

end PolydiscAutomorphismCoordinates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.HullFromTriviallyValuedPBasis
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.LinearPartJacobian

theorem comap_eq_adjoin_and_isPBasis {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (M B₀ : IntermediateField k K) {m l : ℕ} (y : Fin m → M) (tb : Fin l → M)
    (hB : (B₀ : Set K) = (IntermediateField.adjoin k (Set.range fun i => (tb i : K)) : Set K))
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (Sum.elim tb y)) :
    IntermediateField.comap M.val B₀ = IntermediateField.adjoin k (Set.range tb) ∧
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hK : ringExpChar K = p := ringExpChar.eq K p
  refine ⟨?_, by rw [hK] at hpb; exact hpb⟩
  have hmap : (IntermediateField.adjoin k (Set.range tb)).map M.val =
      IntermediateField.adjoin k (Set.range fun i => (tb i : K)) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  ext x
  change (x : K) ∈ (B₀ : Set K) ↔ _
  rw [hB, SetLike.mem_coe, ← hmap, IntermediateField.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rwa [show z = x from Subtype.val_injective hzx] at hz
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isRelativePBasis_comap {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (M B₀ : IntermediateField k K) {m l : ℕ} (y : Fin m → M) (tb : Fin l → M)
    (hB : (B₀ : Set K) = (IntermediateField.adjoin k (Set.range fun i => (tb i : K)) : Set K))
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (Sum.elim tb y)) :
    Desingularization.LogResolution.FiberSystems.IsRelativePBasis (k := k) (IntermediateField.comap M.val B₀) y := by
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hM : ringExpChar M = p := ringExpChar.eq M p
  obtain ⟨h1, h2⟩ := comap_eq_adjoin_and_isPBasis p M B₀ y tb hB hpb
  refine ⟨l, tb, h1, ?_⟩
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
  rw [hM]
  exact h2

theorem existsHull_of_hullExistsOfTriviallyValuedPBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : HullExistsOfTriviallyValuedPBasis.{u} k p) (hPts : HullFiberProperties.{u} k) (hFV : FiberSystemBaseChangeAndVolume.{u} k p) (hBig : ExistsBigIsometricExtension.{u} k) :
    DeckTransformations.ExistsHull.{u} k p := by
  intro K P _ _ _ _ _ v G η hvff hThick hnorm hSm hPbig M B₀ a m Ψ hpow hPoly hJP hNormCoeffLt κM e0 e'' s0 ss ρ hρ hpb
    hs0 hEssκ hκ hH3
  obtain ⟨y, hyC, l, tb, hB₀, hpbM⟩ := hPoly.et
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  set η' : M →ₐ[k] P := η.comp M.val with hη'
  set B : IntermediateField k M := IntermediateField.comap M.val B₀ with hB
  have hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0 := by
    rw [jacobianAtOrigin_eq_constantCoeff_jacobian]; exact hyC.1
  have hPtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1 := hPbig.triv
  have hRel : IsRelativePBasis B y := isRelativePBasis_comap p M B₀ y tb hB₀ hpbM
  obtain ⟨hBeq, hPBL⟩ := comap_eq_adjoin_and_isPBasis p M B₀ y tb hB₀ hpbM
  have hFib : IsFiberSystem B y η' Ψ := by
    refine ⟨⟨hPoly.const, hPoly.contr, fun b hb => hPoly.base b hb⟩, hlin, ?_⟩
    intro Q _ _ _ i hi σ' _ Ψ₁ hctr
    exact exists_subst_eq_of_isUniversalPolydisc hBig η hPtriv hPoly y hlin Q i hi σ' Ψ₁ hctr.const hctr.contr
      (fun h hh => hctr.cst h hh)
  have hFibA : IsFiberSystem (IntermediateField.adjoin k (Set.range tb)) y η' Ψ := hBeq ▸ hFib
  have hsub : Set.range η' ⊆ Set.range η := by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩
  have hSmη' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η') :=
    ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt hSm.1, hSm.2⟩
  have hSmF : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.mk (Set.range η') < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    ⟨hSmη'.2, hSmη'.1⟩
  have hs0' : ∀ i, ((s0 i : M)) ∈ IntermediateField.adjoin k (Set.range tb) := by
    intro i; rw [← hBeq]; exact hs0 i
  have hκ' : ∀ c : κM, c ≠ 0 → ‖η' (c : M)‖ = 1 := fun c hc => hκ c hc
  have hJ : ExistsIndependentCoordsInSpan Ψ := by
    obtain ⟨x, hx, hind⟩ := hJP
    exact ⟨x, fun a => (hx a).1, fun a => (hx a).2, hind⟩
  have hCC : NormCoeffLt η' Ψ := hNormCoeffLt
  obtain ⟨Q, _, _, _, i, hQbig, hi, hcard⟩ := hBig P hPtriv (Cardinal.mk (MvPowerSeries (Fin m) P))
  set Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := mapCoeffs i Ψ with hΨ'
  have hSmQ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (i.comp η')) := Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η' i hi hSmη'
  obtain ⟨H⟩ := hH M P m l tb y η' Ψ hPbig hPBL hFibA hSmF κM e0 e'' s0 ss ρ hρ hpb hs0' hEssκ hκ' hH3
    hJ hCC Q i hQbig hi hcard Ψ' (fun h => rfl)
  obtain ⟨hFVbc, -, -, -⟩ := hFV M P m B y η' Ψ hPbig hRel hFib hSmη'
  obtain ⟨Ψ'', hΨ''eq, hFibQ''⟩ := hFVbc Q i hi
  have hΨ''Ψ' : Ψ'' = Ψ' := AlgHom.ext fun h => hΨ''eq h
  have hFibQ : IsFiberSystem B y (i.comp η') Ψ' := hΨ''Ψ' ▸ hFibQ''
  obtain ⟨hexFib, -, -, -, hbc⟩ := hPts M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ hSmQ H
  have hHullExists : ∀ (E' : DeckTransformations.BigIsometricExtension k Q), ∃ H' : Hull (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ'),
      (∀ h, H'.ex h = map (E'.i : Q →+* E'.Q) (H.ex h)) ∧
      IsFiberSystem B y (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ') ∧
      (∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → M),
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • mapCoeffs E'.i Ψ' (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H'.ex (h s))) ∧
      (∀ b : Fin m → E'.Q, (∀ l, ‖b l‖ ≤ 1) → ∃ g : E'.Q ≃ₐ[k] E'.Q,
        FixesAndPreservesSupNorm B (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ') g ∧
        ∀ h, g ((E'.i.comp (i.comp η')) h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H'.ex h)) ∧
      (∀ Ψ₃ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E'.Q, IsContractingPolydisc B (E'.i.comp (i.comp η')) Ψ₃ →
        ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₃ (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => mapCoeffs E'.i Ψ' (y a)‖ ∧
        (‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => mapCoeffs E'.i Ψ' (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₃ (y a)‖ →
          IsFiberSystem B y (E'.i.comp (i.comp η')) Ψ₃)) := by
    intro E'
    obtain ⟨H', -, hH'ex⟩ := hbc E'.Q E'.i E'.iso (mapCoeffs E'.i Ψ') (fun h => rfl)
    obtain ⟨hbc2, -, -, -⟩ := hFV M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ hSmQ
    obtain ⟨Ψ₂, hΨ₂eq, hFib2⟩ := hbc2 E'.Q E'.i E'.iso
    have hΨ₂ : Ψ₂ = mapCoeffs E'.i Ψ' := AlgHom.ext fun h => hΨ₂eq h
    rw [hΨ₂] at hFib2
    obtain ⟨-, hsupE, hptsE, -, -⟩ := hPts M E'.Q m B y _ _ E'.big hRel hFib2
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry (i.comp η') E'.i E'.iso hSmQ) H'
    obtain ⟨-, -, hfv3, -⟩ := hFV M E'.Q m B y _ _ E'.big hRel hFib2
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry (i.comp η') E'.i E'.iso hSmQ)
    refine ⟨H', hH'ex, hFib2, hsupE, fun b hb => ?_, hfv3⟩
    obtain ⟨g, -, hg, hgη, -, -⟩ := hptsE b hb
    exact ⟨g, hg, hgη⟩
  let E : DeckTransformations.BigIsometricExtension k P := { Q := Q, big := hQbig, i := i, iso := hi }
  let HD : DeckTransformations.PolydiscHull (E.i.comp η) M B₀ m :=
    { ex := H.ex
      restr := H.restr
      const := fun h => hexFib.ctr.const h
      cls := fun h hh I hI => H.cls h hh I hI
      base := fun h hh => hexFib.ctr.cst h hh
      coord := X_mem_span_range_expansion H
      trans := fun E' z hz => by
        obtain ⟨H', hH'ex, -, hsupE, hpts, -⟩ := hHullExists E'
        obtain ⟨g, hg, hgη⟩ := hpts z hz
        refine ⟨g, hg.1, fun h => by rw [← hH'ex]; exact hgη h, fun r c h => ?_⟩
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact hg.2.2 r c h
      inv := fun E' g hg r c h => by
        obtain ⟨H', hH'ex, hFib2, hsupE, -, hfv3⟩ := hHullExists E'
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact supNorm_sum_map_smul_eq_of_isFiberSystem B y _ _ hFib2 hfv3 g hg.1 (fun h => hg.2 _ ⟨h, rfl⟩) r c h }
  exact ⟨E, HD, Ψ', fun h => rfl, ⟨H.hv, isPolydiscAutomorphism_coords H, H.zero, fun h => H.eq h⟩⟩

end Desingularization.LogResolution.FiberSystems.HullFromTriviallyValuedPBasis
