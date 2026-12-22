module

public import Desingularization.LogResolution.IsometricExtensions.SeparableLinearDerivation
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis

@[expose] public section

section VirtualCoordinatesJacobian

section CoefficientMapSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [CommRing k] {P Q : Type u} [CommRing P] [CommRing Q] [Algebra k P]
  [Algebra k Q] {σ τ : Type}

noncomputable def mapAlgHom (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q where
  toRingHom := map (i : P →+* Q)
  commutes' c := by
    show map (i : P →+* Q) _ = _
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
    simp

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

end VirtualCoordinatesJacobian

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem ringExpChar_eq_of_charP (K : Type u) [Field K] [CharP K p] : ringExpChar K = p := by
  have : ExpChar K p := ExpChar.prime hp.out
  exact ringExpChar.eq K p

theorem isPBasis_char_of_isPBasis {K : Type u} [Field K] [CharP K p] {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : ι → K} (h : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis τ) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ := by
  have e := ringExpChar_eq_of_charP p K
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis at h
  rw [e] at h
  exact h

theorem charP_of_algebra (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K] : CharP K p :=
  charP_of_injective_algebraMap (algebraMap k K).injective p

end

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem ringHom_eq_of_isPBasis {L R : Type u} [CommRing L] [CharP L p] [CommRing R] [CharP R p] {ι : Type}
    [Fintype ι] [DecidableEq ι] {τ : ι → L} (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ) {σ : Type}
    (φ ψ : L →+* MvPowerSeries σ R) (h0 : ∀ x, constantCoeff (φ x) = constantCoeff (ψ x))
    (h1 : ∀ i, φ (τ i) = ψ (τ i)) : φ = ψ := by
  haveI : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (R := R) (MvPowerSeries.C_injective (σ := σ) (R := R)) p
  let J : ℕ → Ideal (MvPowerSeries σ R) := fun k => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.orderGeIdeal σ R (p ^ k)
  have hmem : ∀ k f, f ∈ J k ↔ ((p ^ k : ℕ) : ℕ∞) ≤ f.order := fun _ _ => Iff.rfl
  have hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1) := by
    intro k x hx; rw [hmem] at hx ⊢
    refine le_trans ?_ (MvPowerSeries.le_order_pow p)
    calc ((p ^ (k+1) : ℕ) : ℕ∞) = p • ((p ^ k : ℕ) : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ p • x.order := nsmul_le_nsmul_right hx p
  have haus : ∀ x, (∀ k, x ∈ J k) → x = 0 := by
    intro x hx
    rw [← MvPowerSeries.order_eq_top_iff]
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := hx n; rw [hmem, ← hn] at h1
    have h2 : p ^ n ≤ n := by exact_mod_cast h1
    have h3 := Nat.lt_pow_self hp.out.one_lt (n := n)
    omega
  have hJ0 : ∀ f, f ∈ J 0 ↔ MvPowerSeries.constantCoeff f = 0 := by
    intro f; rw [hmem]; simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHom_eq_of_filtration hτ J hJp haus φ ψ h1
    (fun x => by rw [hJ0, map_sub, h0, sub_self])

theorem algHom_eq_of_eq_on_isPBasis {k L R : Type u} [CommRing k] [CommRing L] [Algebra k L] [CharP L p] [CommRing R]
    [Algebra k R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → L}
    (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ) {σ : Type} (α β : L →ₐ[k] MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (α x) = constantCoeff (β x)) (h1 : ∀ i, α (τ i) = β (τ i)) : α = β :=
  AlgHom.coe_ringHom_injective (ringHom_eq_of_isPBasis p hτ (α : L →+* MvPowerSeries σ R) β h0 h1)

end

section
variable (p : ℕ) [hp : Fact p.Prime]
variable {k L P : Type u} [Field k] [CommRing L] [Algebra k L] [CommRing P] [Algebra k P]

theorem twistedDerivation_one (η : L →ₐ[k] P) (E : L →ₗ[k] P) (hE : ∀ x y, E (x * y) = η x * E y + E x * η y) :
    E 1 = 0 := by
  have h := hE 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

theorem twistedDerivation_pow_succ (η : L →ₐ[k] P) (E : L →ₗ[k] P) (hE : ∀ x y, E (x * y) = η x * E y + E x * η y)
    (a : L) (n : ℕ) : E (a ^ (n + 1)) = ((n + 1 : ℕ) : P) * η a ^ n * E a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hE, ih, map_pow]
    push_cast; ring

theorem twistedDerivation_pow_char [CharP P p] (η : L →ₐ[k] P) (E : L →ₗ[k] P)
    (hE : ∀ x y, E (x * y) = η x * E y + E x * η y) (a : L) : E (a ^ p) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have := twistedDerivation_pow_succ η E hE a m
  rw [← hm, CharP.cast_eq_zero, zero_mul, zero_mul] at this
  exact this

theorem twistedDerivation_pow_eq_zero_of_eq_zero (η : L →ₐ[k] P) (E : L →ₗ[k] P) (hE : ∀ x y, E (x * y) = η x * E y + E x * η y)
    {a : L} (ha : E a = 0) (n : ℕ) : E (a ^ n) = 0 := by
  cases n with
  | zero => simpa using twistedDerivation_one η E hE
  | succ n => rw [twistedDerivation_pow_succ η E hE, ha, mul_zero]

theorem twistedDerivation_prod_eq_zero (η : L →ₐ[k] P) (E : L →ₗ[k] P) (hE : ∀ x y, E (x * y) = η x * E y + E x * η y)
    {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i, E (f i) = 0) : E (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twistedDerivation_one η E hE
  | insert a s ha ih => rw [Finset.prod_insert ha, hE, ih, hf, mul_zero, zero_mul, add_zero]

theorem twistedDerivation_eq_zero_of_isPBasis [CharP L p] [CharP P p] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → L}
    (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ) (η : L →ₐ[k] P) (E : L →ₗ[k] P)
    (hE : ∀ x y, E (x * y) = η x * E y + E x * η y) (hT : ∀ i, E (τ i) = 0) (x : L) : E x = 0 := by
  rw [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.eq_sum_pMonomial_mul_components_pow hτ x, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [hE, twistedDerivation_pow_char p η E hE, mul_zero, zero_add]
  have : E (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I) = 0 :=
    twistedDerivation_prod_eq_zero η E hE Finset.univ _ fun i => twistedDerivation_pow_eq_zero_of_eq_zero η E hE (hT i) _
  rw [this, zero_mul]

end

section
variable (p : ℕ) [hp : Fact p.Prime]
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {P : Type u} [NormedField P]
  [Algebra k P] {σ : Type} [Fintype σ]

theorem eq_zero_of_linearDerivation_isPBasis_eq_zero [CharP L p] [CharP P p] (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (hc : ∀ h, constantCoeff (Φ h) = η h) {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → L}
    (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ) [DecidableEq σ]
    (hgen : ∀ m, ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ m', ∑ s, a s * coeff (Finsupp.single m' 1) (Φ (h s)) = if m' = m then 1 else 0)
    (c : σ → P) (hT : ∀ i, Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.linearDerivation Φ c (τ i) = 0) : c = 0 := by
  funext m
  obtain ⟨r, h, a, hh⟩ := hgen m
  have hz : ∀ x, Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.linearDerivation Φ c x = 0 :=
    twistedDerivation_eq_zero_of_isPBasis p hτ η (Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.linearDerivation Φ c) (Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.linearDerivation_mul Φ η hc c) hT
  have e : ∑ s, a s * Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.linearDerivation Φ c (h s) = c m := by
    simp only [Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.linearDerivation_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m', ∑ s, a s * (c m' * coeff (Finsupp.single m' 1) (Φ (h s))) =
        c m' * (if m' = m then 1 else 0) := fun m' => by
      rw [← hh m', Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← e]; simp [hz]

end

end Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis

namespace Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable (p : ℕ) [hp : Fact p.Prime]
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P] [Algebra k P]

theorem exists_subst_eq_of_isPBasis [CharP L p] {σ : Type} [Fintype σ] [DecidableEq σ] (Ψ : L →ₐ[k] MvPowerSeries σ P)
    (η : L →ₐ[k] P) (hΨc : ∀ h, constantCoeff (Ψ h) = η h) (y : σ → L)
    (hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0) {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → L)
    (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ)
    (Q : Type u) [Field Q] [Algebra k Q] [CharP Q p] (i : P →ₐ[k] Q) {σ' : Type}
    (Ψ' : L →ₐ[k] MvPowerSeries σ' Q) (hΨ'c : ∀ h, constantCoeff (Ψ' h) = i (η h))
    (hT : ∀ j, τ j ∈ Set.range y ∨ (Ψ (τ j) = C (η (τ j)) ∧ Ψ' (τ j) = C (i (η (τ j))))) :
    ∃ ρ : σ → MvPowerSeries σ' Q, (∀ m, HasOrderAtLeast 1 (ρ m)) ∧
      ∀ h, Ψ' h = subst ρ (map (i : P →+* Q) (Ψ h)) := by
  classical
  set E : σ → MvPowerSeries σ Q := fun m => map (i : P →+* Q) (Ψ (y m)) - C (i (η (y m)))
    with hEdef
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => by
    simp [hEdef, constantCoeff_map, hΨc]
  set A : Matrix σ σ Q := Matrix.of fun m l => coeff (Finsupp.single l 1) (E m) with hAdef
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l := fun _ _ => rfl
  have hA : A = (i : P →+* Q).mapMatrix
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))) := by
    ext m l
    simp [hAdef, hEdef, coeff_map, coeff_C]
  have hdet : A.det ≠ 0 := by
    rw [hA, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (i : P →+* Q).injective).2 hlin
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  set Y : σ → MvPowerSeries σ' Q := fun m => Ψ' (y m) - C (i (η (y m))) with hYdef
  have hY : ∀ m, HasOrderAtLeast 1 (Y m) := fun m => hasOrderAtLeast_one_iff.2 (by simp [hYdef, hΨ'c])
  obtain ⟨ρ, hρ1, hρ⟩ := exists_subst_eq hE0 hE1 hAB hY
  have hs := hasSubst_of_hasOrderAtLeast_one hρ1
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have key : Ψ' = (mapSubstAlgHom i hs).comp Ψ := by
    refine algHom_eq_of_eq_on_isPBasis p hτ _ _ (fun x => ?_) (fun j => ?_)
    · rw [AlgHom.comp_apply, mapSubstAlgHom_apply, constantCoeff_subst_of_hasOrderAtLeast_one hρ1, constantCoeff_map,
        hΨc, hΨ'c]; rfl
    · rw [AlgHom.comp_apply, mapSubstAlgHom_apply]
      rcases hT j with ⟨m, hm⟩ | ⟨h1, h2⟩
      · rw [← hm]
        have e := hρ m
        simp only [hEdef, hYdef] at e
        rw [subst_sub hs, subst_C] at e
        exact (sub_left_inj.1 e).symm
      · rw [h2, h1, map_C, subst_C]; rfl
  rw [key, AlgHom.comp_apply, mapSubstAlgHom_apply]

end

end Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis

namespace Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable (p : ℕ) [hp : Fact p.Prime]
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {n : ℕ} {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}

theorem jacobianAtOrigin_ne_zero_of_isVirtualCoordinates_of_isPBasis [CharP k p] (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (t : Fin n → L) {ι : Type} [Fintype ι]
    [DecidableEq ι] (τ : ι → L) (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ)
    (hT : ∀ j, τ j ∈ (⊥ : IntermediateField k L) ∨ τ j ∈ Set.range t) :
    Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Φ (t a)) ≠ 0 := by
  classical
  haveI : CharP L p := charP_of_algebra p k L
  haveI : CharP P p := charP_of_algebra p k P
  intro h0
  unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin at h0
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc0
  refine eq_zero_of_linearDerivation_isPBasis_eq_zero p Φ η hVC.const hτ (exists_sum_mul_coeff_single_eq_ite hVC) c fun j => ?_
  rcases hT j with hb | ⟨a, ha⟩
  · exact linearDerivation_eq_zero_of_eq_C Φ c (eq_C_of_mem_bot Φ η hb)
  · rw [← ha]
    have := congrFun hMc a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [linearDerivation_apply, ← this]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem isFiberSystem_of_isVirtualCoordinates_of_isPBasis [CharP k p] (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (t : Fin n → L) {ι : Type} [Fintype ι]
    [DecidableEq ι] (τ : ι → L) (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ)
    (hT : ∀ j, τ j ∈ (⊥ : IntermediateField k L) ∨ τ j ∈ Set.range t) : IsFiberSystem ⊥ t η Φ where
  ctr := ⟨hVC.const, hVC.contr, fun b hb => eq_C_of_mem_bot Φ η hb⟩
  et := jacobianAtOrigin_ne_zero_of_isVirtualCoordinates_of_isPBasis p hVC t τ hτ hT
  univ := by
    intro Q _ _ _ i hi σ' _ Ψ' hctr
    haveI : CharP L p := charP_of_algebra p k L
    haveI : CharP Q p := charP_of_algebra p k Q
    obtain ⟨ρ, hρ1, hρ⟩ := exists_subst_eq_of_isPBasis p Φ η hVC.const t (jacobianAtOrigin_ne_zero_of_isVirtualCoordinates_of_isPBasis p hVC t τ hτ hT) τ hτ Q
      i Ψ' (fun h => hctr.const h) (fun j => by
        rcases hT j with hb | hr
        · exact Or.inr ⟨eq_C_of_mem_bot Φ η hb, hctr.cst _ hb⟩
        · exact Or.inl hr)
    refine ⟨ρ, fun m => ⟨coeffNormLeOne_of_contracting Φ η Q i hi ρ hρ1 Ψ' hρ
      (fun h I => (hctr.contr h I).trans (le_of_eq (hi _))) m
      (fun d c hc => exists_hasOrderAtLeast_X_sub_sum hVC m d c hc), hasOrderAtLeast_one_iff.1 (hρ1 m)⟩, hρ⟩

theorem exists_isPBasis_of_isRelativePBasis_bot [CharP k p] {σ : Type} [Fintype σ] [DecidableEq σ] {y : σ → L}
    (hrel : Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k L) y) :
    ∃ (l : ℕ) (τ : Fin l ⊕ σ → L), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ ∧
      ∀ j, τ j ∈ (⊥ : IntermediateField k L) ∨ τ j ∈ Set.range y := by
  haveI : CharP L p := charP_of_algebra p k L
  obtain ⟨l, tb, htb, hpb⟩ := hrel
  refine ⟨l, Sum.elim tb y, isPBasis_char_of_isPBasis p hpb, fun j => ?_⟩
  rcases j with i | a
  · left
    have : tb i ∈ IntermediateField.adjoin k (Set.range tb) := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
    rwa [← htb] at this
  · exact Or.inr ⟨a, rfl⟩

end

end Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis
