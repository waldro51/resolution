module

public import Desingularization.LogResolution.IsometricExtensions.SeparableLinearDerivation
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section CoefficientMapSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [CommRing k] {P Q : Type u} [CommRing P] [CommRing Q] [Algebra k P]
  [Algebra k Q] {σ τ : Type}

noncomputable def mapAlgHom (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q :=
  AlgHom.mk (map (i : P →+* Q)) (fun c => by
    show map (i : P →+* Q) _ = _
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
    simp)

lemma mapAlgHom_apply (i : P →ₐ[k] Q) (f : MvPowerSeries σ P) : mapAlgHom i f = map (i : P →+* Q) f := rfl

noncomputable def mapSubstAlgHom (i : P →ₐ[k] Q) {ρ : σ → MvPowerSeries τ Q} (hρ : HasSubst ρ) :
    MvPowerSeries σ P →ₐ[k] MvPowerSeries τ Q :=
  ((substAlgHom hρ).restrictScalars k).comp (mapAlgHom i)

lemma mapSubstAlgHom_apply (i : P →ₐ[k] Q) {ρ : σ → MvPowerSeries τ Q} (hρ : HasSubst ρ)
    (f : MvPowerSeries σ P) : mapSubstAlgHom i hρ f = subst ρ (map (i : P →+* Q) f) := by
  simp [mapSubstAlgHom, mapAlgHom_apply]

end

section
variable {σ τ : Type} [Finite σ] {R : Type u} [CommRing R]

lemma constantCoeff_subst_of_hasOrderAtLeast_one {ρ : σ → MvPowerSeries τ R} (hρ : ∀ i, HasOrderAtLeast 1 (ρ i))
    (f : MvPowerSeries σ R) : constantCoeff (subst ρ f) = constantCoeff f := by
  have hs := hasSubst_of_hasOrderAtLeast_one hρ
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs
    (fun i => hasOrderAtLeast_one_iff.1 (hρ i)) (by simp), add_zero, constantCoeff_C]

end

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [Algebra k P]

variable [IsUltrametricDist P]

theorem coeffNormLeOne_of_contracting {σ σ' : Type} [Fintype σ] (Ψ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : Desingularization.LogResolution.FiberSystems.IsIsometric i) (ρ : σ → MvPowerSeries σ' Q) (hρ : ∀ m, HasOrderAtLeast 1 (ρ m))
    (Ψ' : L → MvPowerSeries σ' Q) (hΨ' : ∀ h, Ψ' h = subst ρ (map (i : P →+* Q) (Ψ h)))
    (hcontr : ∀ h I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) (m : σ)
    (hgen : ∀ (d : ℕ) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧ HasOrderAtLeast d (X m - ∑ s, a s • Ψ (h s))) :
    CoeffNormLeOne (ρ m) := by
  intro J
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, h, a, ha, hord⟩ := hgen (J.degree + 1) c hc
  have hs := hasSubst_of_hasOrderAtLeast_one hρ
  have hW : HasOrderAtLeast (J.degree + 1) (subst ρ (map (i : P →+* Q) (X m - ∑ s, a s • Ψ (h s)))) :=
    hasOrderAtLeast_subst hρ _ (fun I hI => by rw [coeff_map, hord I hI, map_zero])
  have e : subst ρ (map (i : P →+* Q) (X m - ∑ s, a s • Ψ (h s))) =
      ρ m - ∑ s, C (i (a s)) * Ψ' (h s) := by
    simp only [smul_eq_C_mul, map_sub, map_sum, map_mul, map_C, map_X, subst_sub hs,
      subst_X hs, hΨ']
    rw [← substAlgHom_apply hs, map_sum]
    simp only [map_mul, substAlgHom_apply, subst_C]
    rfl
  rw [e] at hW
  have hJ := hW J (by omega)
  rw [map_sub, sub_eq_zero, map_sum] at hJ
  rw [hJ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun s _ => ?_
  rw [coeff_C_mul, norm_mul, hi]
  exact (mul_le_mul_of_nonneg_left (hcontr _ _) (norm_nonneg _)).trans (ha s)

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

end CoefficientMapSubst

section VirtualCoordinatesJacobian

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma eq_on_adjoin_of_eq_on {R : Type*} [CommRing R] [Algebra k R] [Nontrivial R] (α β : L →ₐ[k] R)
    (S : Set L) (h : ∀ x ∈ S, α x = β x) : ∀ x ∈ IntermediateField.adjoin k S, α x = β x := by
  let E : L →ₗ[k] R := α.toLinearMap - β.toLinearMap
  have hEa : ∀ x, E x = α x - β x := fun x => rfl
  have hE : ∀ x y, E (x * y) = α x * E y + E x * β y := by
    intro x y
    rw [hEa, hEa, hEa, map_mul, map_mul]
    ring
  have h0 := Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap.twistedDerivation_eq_zero_on_adjoin α β E hE (Subtype.val : S → L)
    (fun i => by rw [hEa, h i.1 i.2, sub_self])
  rw [Subtype.range_coe] at h0
  intro x hx
  have hx0 := h0 x hx
  rwa [hEa, sub_eq_zero] at hx0

lemma eq_C_of_mem_bot {σ : Type} {P : Type u} [CommRing P] [Algebra k P]
    (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P) {b : L}
    (hb : b ∈ (⊥ : IntermediateField k L)) : Φ b = C (η b) := by
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
  rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

end

section
variable {σ τ : Type} {R : Type u} [CommRing R]

lemma degree_embDomain (e : σ ↪ τ) (I : σ →₀ ℕ) : (Finsupp.embDomain e I).degree = I.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => Finsupp.embDomain_apply_self e I a

lemma hasOrderAtLeast_killCompl (e : σ ↪ τ) {d : ℕ} {f : MvPowerSeries τ R} (hf : HasOrderAtLeast d f) :
    HasOrderAtLeast d (killCompl e f) := fun I hI => by
  rw [coeff_killCompl]
  exact hf _ (by rw [degree_embDomain]; exact hI)

end

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
  {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}

lemma exists_hasOrderAtLeast_X_sub_sum (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (m : Fin n) (d : ℕ) (c : ℝ) (hc : 1 < c) :
    ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧
      HasOrderAtLeast d (X m - ∑ s, a s • Φ (h s)) := by
  obtain ⟨r, h, a, ha, hI⟩ := hVC.gen d m c hc
  refine ⟨r, h, a, ha, fun I hI' => ?_⟩
  have hd : d < p ^ d := Nat.lt_pow_self hp.out.one_lt
  rw [map_sub, hI I (fun m' => lt_of_le_of_lt (Finsupp.le_degree m' I) (by omega)), sub_self]

lemma exists_sum_mul_coeff_single_eq_ite (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (m : Fin n) :
    ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ m', ∑ s, a s * coeff (Finsupp.single m' 1) (Φ (h s)) = if m' = m then 1 else 0 := by
  obtain ⟨r, h, a, -, hI⟩ := exists_hasOrderAtLeast_X_sub_sum hVC m 2 2 (by norm_num)
  refine ⟨r, h, a, fun m' => ?_⟩
  have key := hI (Finsupp.single m' 1) (by simp)
  rw [map_sub, sub_eq_zero, map_sum, coeff_X] at key
  simp only [coeff_smul, Finsupp.single_left_inj one_ne_zero] at key
  exact key.symm

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

end VirtualCoordinatesJacobian
