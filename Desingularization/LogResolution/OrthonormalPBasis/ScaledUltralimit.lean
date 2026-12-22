module

public import Desingularization.LogResolution.UniformizationStates.TriangularFrames
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section NormValuationSubring

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev normValuationSubring (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_normValuationSubring_iff {x : E} : x ∈ normValuationSubring E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma subtype_normValuationSubring_apply (a : normValuationSubring E) : (normValuationSubring E).subtype a = (a : E) := rfl

lemma isUnit_normValuationSubring_iff (a : normValuationSubring E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 (w : normValuationSubring E).2
    have h2 : ‖(((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 ((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E).2
    have h3 : ((w : normValuationSubring E) : E) * (((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E) = 1 := by
      calc _ = (((w : normValuationSubring E) * ((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : normValuationSubring E) : E) := rfl
        _ = ((1 : normValuationSubring E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : normValuationSubring E) : E), norm_nonneg (((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ normValuationSubring E := mem_normValuationSubring_iff.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma residue_eq_zero_iff_norm_lt_one (a : normValuationSubring E) : IsLocalRing.residue (normValuationSubring E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_normValuationSubring_iff]
  have := mem_normValuationSubring_iff.1 a.2
  exact ⟨fun h => lt_of_le_of_ne this h, fun h => ne_of_lt h⟩

lemma residue_ne_zero_iff_norm_eq_one (a : normValuationSubring E) : IsLocalRing.residue (normValuationSubring E) a ≠ 0 ↔ ‖(a : E)‖ = 1 := by
  rw [Ne, residue_eq_zero_iff_norm_lt_one]
  have := mem_normValuationSubring_iff.1 a.2
  constructor
  · intro h
    exact le_antisymm this (not_lt.1 h)
  · intro h
    rw [h]
    exact lt_irrefl 1

lemma charP_normResidueField (p : ℕ) [hp : Fact p.Prime] [CharP E p] : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField E) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : normValuationSubring E)) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue (normValuationSubring E)), this, map_zero]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] (p : ℕ) [hp : Fact p.Prime]

lemma norm_le_one_of_isOrthonormalPBasis {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (s : σ) :
    ‖u s‖ ≤ 1 :=
  (h.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 s

def pBasisInValuationSubring {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : σ → normValuationSubring E :=
  fun s => ⟨u s, mem_normValuationSubring_iff.2 (norm_le_one_of_isOrthonormalPBasis p h s)⟩

lemma norm_le_one_of_norm_pow_le_one {x : E} (h : ‖x‖ ^ p ≤ 1) : ‖x‖ ≤ 1 :=
  (pow_le_one_iff_of_nonneg (norm_nonneg x) hp.out.ne_zero).1 h

lemma coe_sum_prod_pow_mul_pow {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → normValuationSubring E) (a : (σ → Fin p) → normValuationSubring E) :
    (((∑ I, (∏ s, w s ^ (I s : ℕ)) * a I ^ p : normValuationSubring E)) : E) =
      ∑ I, (∏ s, (w s : E) ^ (I s : ℕ)) * (a I : E) ^ p := by
  rw [← subtype_normValuationSubring_apply, map_sum]
  simp only [map_mul, map_prod, map_pow, subtype_normValuationSubring_apply]

theorem isPBasis_residue_pBasisInValuationSubring [CharP E p] {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E}
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (fun s => IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p h s)) := by
  have := charP_normResidueField (E := E) p
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨a, ha⟩ := h.1 (x : E)
  have hx1 : ‖(x : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 x.2
  have haI : ∀ I, ‖a I‖ ≤ 1 := fun I =>
    norm_le_one_of_norm_pow_le_one p (le_trans (h.2 a I).1 (ha ▸ hx1))
  let aR : (σ → Fin p) → normValuationSubring E := fun I => ⟨a I, mem_normValuationSubring_iff.2 (haI I)⟩
  have hxR : x = ∑ I, (∏ s, pBasisInValuationSubring p h s ^ (I s : ℕ)) * aR I ^ p := by
    apply Subtype.ext
    rw [coe_sum_prod_pow_mul_pow]
    exact ha
  refine ⟨fun I => IsLocalRing.residue (normValuationSubring E) (aR I), ?_, ?_⟩
  · simp only
    rw [hxR, map_sum]
    simp only [map_mul, map_prod, map_pow]
  · intro b hb
    funext J
    let B : (σ → Fin p) → normValuationSubring E := fun I => Function.surjInv IsLocalRing.residue_surjective (b I)
    have hB : ∀ I, IsLocalRing.residue (normValuationSubring E) (B I) = b I := fun I =>
      Function.surjInv_eq IsLocalRing.residue_surjective (b I)
    let c : (σ → Fin p) → normValuationSubring E := fun I => B I - aR I
    have hc0 : IsLocalRing.residue (normValuationSubring E) (∑ I, (∏ s, pBasisInValuationSubring p h s ^ (I s : ℕ)) * c I ^ p) = 0 := by
      have e1 : IsLocalRing.residue (normValuationSubring E) x = ∑ I, (∏ s, IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p h s) ^
          (I s : ℕ)) * IsLocalRing.residue (normValuationSubring E) (aR I) ^ p := by
        rw [hxR, map_sum]
        simp only [map_mul, map_prod, map_pow]
      simp only at hb
      simp only [c, map_sum, map_mul, map_prod, map_pow, map_sub, hB, sub_pow_char, mul_sub,
        Finset.sum_sub_distrib]
      rw [← hb, e1, sub_self]
    rw [residue_eq_zero_iff_norm_lt_one, coe_sum_prod_pow_mul_pow] at hc0
    have hcJ : ‖(c J : E)‖ < 1 := by
      have h1 := (h.2 (fun I => (c I : E)) J).1
      have h2 : ‖(c J : E)‖ ^ p < 1 := lt_of_le_of_lt h1 hc0
      by_contra hn
      have hn' : 1 ≤ ‖(c J : E)‖ := not_lt.1 hn
      exact absurd h2 (not_lt.2 (one_le_pow₀ hn'))
    have := (residue_eq_zero_iff_norm_lt_one (c J)).2 hcJ
    simp only [c, map_sub, hB, sub_eq_zero] at this
    exact this
end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis

end NormValuationSubring

section PivotBasis

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def HasPivotBasis {σ : Type*} (V : Submodule E (MvPolynomial σ E)) : Prop :=
  ∃ (d : ℕ) (G : Fin d → MvPolynomial σ E) (β : Fin d → σ →₀ ℕ),
    (∀ s, G s ∈ V) ∧ (∀ s α, ‖AddMonoidAlgebra.coeff (G s) α‖ ≤ 1) ∧
    (∀ s s', AddMonoidAlgebra.coeff (G s) (β s') = if s = s' then 1 else 0) ∧
    ∀ Q ∈ V, Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s

lemma hasPivotBasis_bot {σ : Type*} : HasPivotBasis (⊥ : Submodule E (MvPolynomial σ E)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
    fun Q hQ => by rw [Submodule.mem_bot] at hQ; simp [hQ]⟩

theorem hasPivotBasis_of_finrank_le {σ : Type*} : ∀ (n : ℕ) (V : Submodule E (MvPolynomial σ E)),
    FiniteDimensional E V → Module.finrank E V ≤ n → HasPivotBasis V := by
  intro n
  induction n with
  | zero =>
    intro V _ h
    have : V = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)
    subst this; exact hasPivotBasis_bot
  | succ n ih =>
    intro V hV hn
    by_cases hb : V = ⊥
    · subst hb; exact hasPivotBasis_bot
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hsupp : v.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
    obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image v.support (fun α => ‖AddMonoidAlgebra.coeff v α‖) hsupp
    have hc0 : AddMonoidAlgebra.coeff v β ≠ 0 := (MvPolynomial.mem_support_iff).1 hβ
    set c := AddMonoidAlgebra.coeff v β with hc
    let v₀ := c⁻¹ • v
    have hv₀V : v₀ ∈ V := V.smul_mem _ hvV
    have hv₀β : AddMonoidAlgebra.coeff v₀ β = 1 := by simp [v₀, MvPolynomial.coeff_smul, ← hc, inv_mul_cancel₀ hc0]
    have hv₀le : ∀ α, ‖AddMonoidAlgebra.coeff v₀ α‖ ≤ 1 := by
      intro α
      simp only [v₀, MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv]
      by_cases hα : α ∈ v.support
      · have := hmax α hα
        have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
        rw [inv_mul_le_iff₀ hpos, mul_one]; exact this
      · rw [MvPolynomial.notMem_support_iff.1 hα]; simp
    let V' : Submodule E (MvPolynomial σ E) := V ⊓ LinearMap.ker (MvPolynomial.lcoeff E β)
    have hlt : V' < V := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have : v₀ ∈ V' := h ▸ hv₀V
      have := (Submodule.mem_inf.1 this).2
      rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, hv₀β] at this
      exact one_ne_zero this
    have hV' : FiniteDimensional E V' := Submodule.finiteDimensional_of_le inf_le_left
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨d, G, β', hGV, hGle, hGp, hGsp⟩ := ih V' hV' (by omega)
    have hGβ : ∀ s, AddMonoidAlgebra.coeff (G s) β = 0 := fun s => by
      have := (Submodule.mem_inf.1 (hGV s)).2
      rwa [LinearMap.mem_ker, MvPolynomial.lcoeff_apply] at this
    let v₁ := v₀ - ∑ s, AddMonoidAlgebra.coeff v₀ (β' s) • G s
    have hv₁V : v₁ ∈ V := V.sub_mem hv₀V (V.sum_mem fun s _ =>
      V.smul_mem _ (Submodule.mem_inf.1 (hGV s)).1)
    have hcoef : ∀ α, AddMonoidAlgebra.coeff v₁ α = AddMonoidAlgebra.coeff v₀ α - ∑ s, AddMonoidAlgebra.coeff v₀ (β' s) * AddMonoidAlgebra.coeff (G s) α := by
      intro α; simp [v₁, coeff_sum, MvPolynomial.coeff_smul]
    have hv₁β : AddMonoidAlgebra.coeff v₁ β = 1 := by rw [hcoef]; simp [hGβ, hv₀β]
    have hv₁β' : ∀ t, AddMonoidAlgebra.coeff v₁ (β' t) = 0 := by
      intro t; rw [hcoef]; simp [hGp]
    have hv₁le : ∀ α, ‖AddMonoidAlgebra.coeff v₁ α‖ ≤ 1 := by
      intro α; rw [hcoef]
      rw [sub_eq_add_neg]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hv₀le α) ?_)
      rw [norm_neg]
      refine norm_sum_le_one _ _ fun s _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (hv₀le _) (norm_nonneg _) (hGle s α)
    refine ⟨d + 1, Fin.cons v₁ G, Fin.cons β β', ?_, ?_, ?_, ?_⟩
    · intro s; refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hv₁V
      · simpa using (Submodule.mem_inf.1 (hGV s)).1
    · intro s α; refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hv₁le α
      · simpa using hGle s α
    · intro s s'
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun s' => ?_) s'
      · simp [hv₁β]
      · simp [hv₁β', (Fin.succ_ne_zero s').symm]
      · simp [hGβ, Fin.succ_ne_zero s]
      · simp [hGp, Fin.succ_inj]
    · intro Q hQ
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      set q := AddMonoidAlgebra.coeff Q β
      have hQ' : Q - q • v₁ ∈ V' := by
        refine Submodule.mem_inf.2 ⟨V.sub_mem hQ (V.smul_mem _ hv₁V), ?_⟩
        rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, hv₁β]
        simp [q]
      have := hGsp _ hQ'
      have e2 : ∀ s, AddMonoidAlgebra.coeff (Q - q • v₁) (β' s) = AddMonoidAlgebra.coeff Q (β' s) := fun s => by
        simp [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, hv₁β']
      simp only [e2] at this
      rw [← this]; abel
end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis

end PivotBasis

section LowerTriangularSubstitution

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}

lemma linearSubst_X (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    linearSubst g (X a) = ∑ l, C (g a l) * X l := by
  simp [linearSubst]

lemma linearSubst_C (g : Matrix (Fin m) (Fin m) R) (r : R) : linearSubst g (C r) = C r := by
  simp [linearSubst]

lemma linearSubst_linearSubst (g g' : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin m) R) :
    linearSubst g (linearSubst g' P) = linearSubst (g' * g) P := by
  have : (linearSubst g).comp (linearSubst g') = linearSubst (g' * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, linearSubst_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [← this]
  rfl

lemma linearSubst_one (P : MvPolynomial (Fin m) R) : linearSubst (1 : Matrix (Fin m) (Fin m) R) P = P := by
  have : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [linearSubst_X]
    simp [Matrix.one_apply, apply_ite C]
  rw [this]
  rfl

lemma map_linearSubst (f : R →+* S) (g : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin m) R) :
    map f (linearSubst g P) = linearSubst (g.map f) (map f P) := by
  have : (map f).comp (linearSubst g).toRingHom = (linearSubst (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro a
      simp [linearSubst_X, map_sum, Matrix.map_apply]
  exact RingHom.congr_fun this P

end

section
variable {F : Type*} [Field F] {m : ℕ}

def IsLowerTriangular (M : Matrix (Fin m) (Fin m) F) : Prop := ∀ a l, a < l → M a l = 0

lemma matrix_isLowerTriangular_of_isLowerTriangular {M : Matrix (Fin m) (Fin m) F} (h : IsLowerTriangular M) : M.IsLowerTriangular :=
  fun i j hij => h i j (by simpa using hij)

lemma det_ne_zero_of_isLowerTriangular {M : Matrix (Fin m) (Fin m) F} (h : IsLowerTriangular M) (hd : ∀ a, M a a ≠ 0) :
    M.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular M (matrix_isLowerTriangular_of_isLowerTriangular h)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => hd a

lemma isLowerTriangular_inv {M : Matrix (Fin m) (Fin m) F} (h : IsLowerTriangular M) (hd : ∀ a, M a a ≠ 0) : IsLowerTriangular M⁻¹ := by
  let _ := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular h hd))
  have := Matrix.blockTriangular_inv_of_blockTriangular (matrix_isLowerTriangular_of_isLowerTriangular h)
  intro a l hal
  exact this (by simpa using hal)

lemma isLowerTriangular_mul {A B : Matrix (Fin m) (Fin m) F} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) : IsLowerTriangular (A * B) := by
  intro a l hal
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge a k with h | h
  · rw [hA a k h, zero_mul]
  · rw [hB k l (lt_of_le_of_lt h hal), mul_zero]

lemma mul_apply_diag_of_isLowerTriangular {A B : Matrix (Fin m) (Fin m) F} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) (a : Fin m) :
    (A * B) a a = A a a * B a a := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hB k a h, mul_zero]
  · rw [hA a k h, zero_mul]

lemma isLowerUnitriangular_mul_inv_of_diag_eq {M₁ M₂ : Matrix (Fin m) (Fin m) F} (h1 : IsLowerTriangular M₁) (h2 : IsLowerTriangular M₂)
    (hd : ∀ a, M₁ a a = M₂ a a) (hd2 : ∀ a, M₂ a a ≠ 0) : IsLowerUnitriangular (M₁ * M₂⁻¹) := by
  have hi := isLowerTriangular_inv h2 hd2
  have hu : IsUnit M₂.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular h2 hd2)
  refine ⟨fun a => ?_, isLowerTriangular_mul h1 hi⟩
  rw [mul_apply_diag_of_isLowerTriangular h1 hi, hd]
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M₂ hu) a) a
  rwa [mul_apply_diag_of_isLowerTriangular h2 hi, Matrix.one_apply_eq] at this

end

section
variable {E H : Type u} [Field E] [Field H] {m : ℕ}

lemma map_smul_eq_smul_map (T : E →+* H) (c : E) (P : MvPolynomial (Fin m) E) :
    map T (c • P) = T c • map T P := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

lemma map_mem_span_image (T : E →+* H) {S : Set (MvPolynomial (Fin m) E)} {P : MvPolynomial (Fin m) E}
    (h : P ∈ Submodule.span E S) : map T P ∈ Submodule.span H (map T '' S) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul_eq_smul_map]
    exact Submodule.smul_mem _ _ hx

lemma eq_sum_coeff_smul_of_mem_span {d : ℕ} (F : Fin d → MvPolynomial (Fin m) H) (β : Fin d → Fin m →₀ ℕ)
    (hp : ∀ s s', AddMonoidAlgebra.coeff (F s) (β s') = if s = s' then 1 else 0) (Q : MvPolynomial (Fin m) H)
    (hQ : Q ∈ Submodule.span H (Set.range F)) : Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • F s := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun H).1 hQ
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp [coeff_sum, MvPolynomial.coeff_smul, hp]

lemma map_mul_map_inv_eq_one (T : E →+* H) (M : Matrix (Fin m) (Fin m) E) (huM : IsUnit M.det) :
    M.map T * M⁻¹.map T = 1 := by
  have := congrArg T.mapMatrix (Matrix.mul_nonsing_inv _ huM)
  rwa [map_mul, map_one] at this

lemma linearSubst_inv_map_mem_span (T : E →+* H) (I : Set (MvPolynomial (Fin m) E)) (M : Matrix (Fin m) (Fin m) E)
    (huM : IsUnit M.det) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E) (β : Fin d → Fin m →₀ ℕ)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s)
    (w : MvPolynomial (Fin m) H) (hw : w ∈ Submodule.span H (map T '' I)) :
    linearSubst (M⁻¹.map T) w ∈ Submodule.span H (Set.range fun s' => map T (G s')) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    rw [← map_linearSubst]
    have hv : linearSubst M (linearSubst M⁻¹ P) ∈ Submodule.span E I := by
      rw [linearSubst_linearSubst, Matrix.nonsing_inv_mul _ huM, linearSubst_one]
      exact Submodule.subset_span hP
    rw [hGsp _ hv, map_sum]
    refine Submodule.sum_mem _ fun s' _ => ?_
    rw [map_smul_eq_smul_map]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem linearSubst_map_mul_inv_eq_sum_coeff_smul (T₁ T₂ : E →+* H) (I : Set (MvPolynomial (Fin m) E))
    (hI : ∀ P ∈ I, ∀ α, T₁ (P.coeff α) = T₂ (P.coeff α)) (M : Matrix (Fin m) (Fin m) E)
    (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0) {d : ℕ}
    (G : Fin d → MvPolynomial (Fin m) E) (β : Fin d → Fin m →₀ ℕ)
    (hGV : ∀ s, linearSubst M (G s) ∈ Submodule.span E I)
    (hGp : ∀ s s', AddMonoidAlgebra.coeff (G s) (β s') = if s = s' then 1 else 0)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s) (s : Fin d) :
    linearSubst (M.map T₁ * (M.map T₂)⁻¹) (map T₁ (G s)) =
      ∑ s', AddMonoidAlgebra.coeff (linearSubst (M.map T₁ * (M.map T₂)⁻¹) (map T₁ (G s))) (β s') • map T₂ (G s') := by
  have hM2 : IsLowerTriangular (M.map T₂) := fun a l h => by simp [Matrix.map_apply, hM a l h]
  have hM2d : ∀ a, (M.map T₂) a a ≠ 0 := fun a => by
    simp only [Matrix.map_apply]
    exact (map_ne_zero T₂).2 (hMd a)
  have hu₂ : IsUnit (M.map T₂).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM2 hM2d)
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM hMd)
  have hN := map_mul_map_inv_eq_one T₂ M huM
  set Q := linearSubst (M.map T₁ * (M.map T₂)⁻¹) (map T₁ (G s)) with hQdef
  have e1 : linearSubst (M.map T₂) Q = map T₁ (linearSubst M (G s)) := by
    rw [hQdef, linearSubst_linearSubst, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one, map_linearSubst]
  have e2 : Q = linearSubst (M⁻¹.map T₂) (linearSubst (M.map T₂) Q) := by
    rw [linearSubst_linearSubst, hN, linearSubst_one]
  have himg : map T₁ '' I = map T₂ '' I := by
    refine Set.image_congr fun P hP => ?_
    ext α
    simp [coeff_map, hI P hP α]
  have hspan : linearSubst (M.map T₂) Q ∈ Submodule.span H (map T₂ '' I) := by
    rw [e1, ← himg]
    exact map_mem_span_image T₁ (hGV s)
  have hQs : Q ∈ Submodule.span H (Set.range fun s' => map T₂ (G s')) := by
    rw [e2]
    exact linearSubst_inv_map_mem_span T₂ I M huM G β hGsp _ hspan
  refine eq_sum_coeff_smul_of_mem_span (fun s' => map T₂ (G s')) β (fun s₁ s₂ => ?_) Q hQs
  simp only [coeff_map, hGp]
  split_ifs <;> simp
end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis

end LowerTriangularSubstitution

open scoped NNReal Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

lemma le_of_pow_le_of_one_le {a B : ℝ} (hB : 1 ≤ B) {k : ℕ} (hk : k ≠ 0) (h : a ^ k ≤ B) :
    a ≤ B := by
  rcases le_or_gt a 1 with h1 | h1
  · exact h1.trans hB
  · exact (le_self_pow₀ h1.le hk).trans h

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

def evalRingHom (Rg : Subring (∀ n, H n)) (n : ℕ) : Rg →+* H n := (Pi.evalRingHom H n).comp Rg.subtype

lemma evalRingHom_apply (n : ℕ) (x : Rg) : evalRingHom Rg n x = (x : ∀ n, H n) n := rfl

lemma ext_evalRingHom {x y : Rg} (h : ∀ n, evalRingHom Rg n x = evalRingHom Rg n y) : x = y :=
  Subtype.ext (funext h)

lemma norm_apply_eq_of_eventually_rpow_eq (hlim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U
      (𝓝 ‖π x‖)) (x : Rg) (c : ℝ) (h : ∀ᶠ n in U, ‖(x : ∀ n, H n) n‖ ^ (1 / t n) = c) :
    ‖π x‖ = c :=
  tendsto_nhds_unique (hlim x) (tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm))

lemma norm_apply_le_of_rpow_le (hlim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U
      (𝓝 ‖π x‖)) (x : Rg) (c : ℝ) (h : ∀ n, ‖(x : ∀ n, H n) n‖ ^ (1 / t n) ≤ c) :
    ‖π x‖ ≤ c :=
  le_of_tendsto (hlim x) (Eventually.of_forall h)

lemma tendsto_one_div_atTop (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0)) :
    Tendsto (fun n => 1 / t n) U atTop := by
  have : Tendsto t U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun n => htpos n⟩
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp this

lemma apply_eq_zero_of_norm_le_lt_one (hlim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U
      (𝓝 ‖π x‖)) (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0)) (x : Rg) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (h : ∀ n, ‖(x : ∀ n, H n) n‖ ≤ c) : π x = 0 := by
  have hc : Tendsto (fun n => c ^ (1 / t n)) U (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one c (by linarith) hc1).comp (tendsto_one_div_atTop htpos ht0)
  have hsq : Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun n => Real.rpow_nonneg (norm_nonneg _) _)
      (fun n => Real.rpow_le_rpow (norm_nonneg _) (h n) (by have := htpos n; positivity))
  have := tendsto_nhds_unique (hlim x) hsq
  exact norm_eq_zero.1 this

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

structure ScaledUltralimitData (H : ℕ → Type u) [∀ n, NormedField (H n)] (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (K : Type u) [NormedField K] (Rg : Subring (∀ n, H n)) (π : Rg →+* K) : Prop where
  mem : ∀ x : ∀ n, H n, x ∈ Rg ↔ ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)
  lim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 ‖π x‖)
  tpos : ∀ n, 0 < t n
  t0 : Tendsto t U (𝓝 0)
  surj : Function.Surjective π

def ofBound (hc : ScaledUltralimitData H t U K Rg π) (f : ∀ n, H n) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ Real.exp (C * t n)) :
    Rg := ⟨f, (hc.mem f).2 ⟨C, h⟩⟩

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def valuationSubringHom (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖) :
    normValuationSubring E →+* Rg :=
  (RingHom.pi fun n => (T n).comp (normValuationSubring E).subtype).codRestrict Rg fun a =>
    (hc.mem _).2 ⟨0, fun n => by
      show ‖T n (a : E)‖ ≤ _
      rw [hT, zero_mul, Real.exp_zero]; exact mem_normValuationSubring_iff.1 a.2⟩

lemma evalRingHom_valuationSubringHom (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (n : ℕ) (a : normValuationSubring E) : evalRingHom Rg n (valuationSubringHom hc T hT a) = T n a := rfl

lemma comp_valuationSubringHom_eq_zero_of_norm_lt_one (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (a : normValuationSubring E) (ha : ‖(a : E)‖ < 1) : π (valuationSubringHom hc T hT a) = 0 :=
  apply_eq_zero_of_norm_le_lt_one hc.lim hc.tpos hc.t0 _ ‖(a : E)‖ (norm_nonneg _) ha fun n => by
    rw [← evalRingHom_apply, evalRingHom_valuationSubringHom, hT]

lemma norm_comp_valuationSubringHom_of_norm_eq_one (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (a : normValuationSubring E) (ha : ‖(a : E)‖ = 1) : ‖π (valuationSubringHom hc T hT a)‖ = 1 :=
  norm_apply_eq_of_eventually_rpow_eq hc.lim _ 1 (Eventually.of_forall fun n => by
    rw [← evalRingHom_apply, evalRingHom_valuationSubringHom, hT, ha, Real.one_rpow])

lemma isLocalHom_comp_valuationSubringHom (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) : IsLocalHom (π.comp (valuationSubringHom hc T hT)) := by
  refine ⟨fun a ha => (isUnit_normValuationSubring_iff a).2 ?_⟩
  by_contra hne
  have hlt : ‖(a : E)‖ < 1 := lt_of_le_of_ne (mem_normValuationSubring_iff.1 a.2) hne
  rw [RingHom.comp_apply, comp_valuationSubringHom_eq_zero_of_norm_lt_one hc T hT a hlt] at ha
  exact not_isUnit_zero ha

noncomputable def residueFieldHom (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* K :=
  @IsLocalRing.ResidueField.lift _ _ _ _ _ (π.comp (valuationSubringHom hc T hT)) (isLocalHom_comp_valuationSubringHom hc T hT)

lemma residueFieldHom_residue (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (a : normValuationSubring E) : residueFieldHom hc T hT (IsLocalRing.residue (normValuationSubring E) a) = π (valuationSubringHom hc T hT a) := rfl

lemma residueFieldHom_comp_residue (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖) :
    (residueFieldHom hc T hT).comp (IsLocalRing.residue (normValuationSubring E)) = π.comp (valuationSubringHom hc T hT) := rfl

lemma norm_residueFieldHom_of_ne_zero (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (x : Desingularization.NonarchimedeanAnalysis.NormResidueField E) (hx : x ≠ 0) : ‖residueFieldHom hc T hT x‖ = 1 := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [residueFieldHom_residue]
  exact norm_comp_valuationSubringHom_of_norm_eq_one hc T hT a ((residue_ne_zero_iff_norm_eq_one a).1 hx)

end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis
