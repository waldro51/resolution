module

public import Desingularization.LogResolution.OrthonormalPBasis.FrameReductionLift
public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.LogResolution.OrthonormalPBasis.FrameReductionDegreeBound
public import Desingularization.LogResolution.OrthonormalPBasis.RescaledUltralimitExistence

@[expose] public section

section AnisotropicPrincipalPart

section UnitriangularMatrices

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma norm_le_one_of_norm_sub_le_one {a c : M} (ha : ‖a‖ ≤ 1) (h : ‖a - c‖ ≤ 1) : ‖c‖ ≤ 1 := by
  have hc : c = a + -(a - c) := by ring
  rw [hc]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ?_)
  rw [norm_neg]
  exact h

lemma exists_mem_residue_eq (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    ∃ a : normValuationSubring M, (a : M) ∈ K1 ∧ IsLocalRing.residue (normValuationSubring M) a = k := by
  obtain ⟨a0, rfl⟩ := IsLocalRing.residue_surjective k
  by_cases h : ‖(a0 : M)‖ < 1
  · refine ⟨0, K1.zero_mem, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff_norm_lt_one]
    exact h
  · have h1 : ‖(a0 : M)‖ = 1 := le_antisymm (mem_normValuationSubring_iff.1 a0.2) (not_lt.1 h)
    have hne : (a0 : M) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    obtain ⟨c, hc, hlt⟩ := himm _ hne
    rw [h1] at hlt
    have hc1 : ‖c‖ ≤ 1 := norm_le_one_of_norm_sub_le_one h1.le hlt.le
    refine ⟨⟨c, mem_normValuationSubring_iff.2 hc1⟩, hc, ?_⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
    show ‖c - (a0 : M)‖ < 1
    rw [norm_sub_rev]
    exact hlt

noncomputable def residueLift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) : normValuationSubring M :=
  (exists_mem_residue_eq K1 himm k).choose

lemma residueLift_mem (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    ((residueLift K1 himm k : normValuationSubring M) : M) ∈ K1 := (exists_mem_residue_eq K1 himm k).choose_spec.1

lemma residue_residueLift (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    IsLocalRing.residue (normValuationSubring M) (residueLift K1 himm k) = k := (exists_mem_residue_eq K1 himm k).choose_spec.2

lemma norm_residueLift_le_one (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    ‖((residueLift K1 himm k : normValuationSubring M) : M)‖ ≤ 1 := mem_normValuationSubring_iff.1 (residueLift K1 himm k).2

end

section
variable {M : Type u} [NormedField M]

lemma bddBelow_range_norm_sub (a : M) (E : Subfield M) : BddBelow (Set.range fun c : E => ‖a - c‖) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩

lemma distToSubfield_le_of_mem {a c : M} {E : Subfield M} (hc : c ∈ E) {r : ℝ} (h : ‖a - c‖ ≤ r) :
    distToSubfield a E ≤ r :=
  (ciInf_le (bddBelow_range_norm_sub a E) (⟨c, hc⟩ : E)).trans h

lemma exists_mem_norm_sub_lt_of_distToSubfield_lt {a : M} {E : Subfield M} {r : ℝ} (h : distToSubfield a E < r) :
    ∃ c ∈ E, ‖a - c‖ < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

lemma distToSubfield_le_of_forall_lt {a : M} {E : Subfield M} {r : ℝ}
    (h : ∀ r', r < r' → ∃ c ∈ E, ‖a - c‖ ≤ r') : distToSubfield a E ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hle⟩ := h ((r + distToSubfield a E) / 2) (by linarith)
  have := distToSubfield_le_of_mem hc hle
  linarith

end

section
variable {F : Type u} [Field F] {m : ℕ}

lemma isLowerUnitriangular_mul {A B : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) : IsLowerUnitriangular (A * B) :=
  ⟨fun a => by rw [mul_apply_diag_of_isLowerTriangular hA.2 hB.2, hA.1, hB.1, one_mul], isLowerTriangular_mul hA.2 hB.2⟩

lemma det_eq_one_of_isLowerUnitriangular {A : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) : A.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular A (matrix_isLowerTriangular_of_isLowerTriangular hA.2)]
  simp [hA.1]

lemma isLowerUnitriangular_inv {A : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) : IsLowerUnitriangular A⁻¹ := by
  have hi : IsLowerTriangular A⁻¹ := isLowerTriangular_inv hA.2 (fun a => by simp [hA.1])
  refine ⟨fun a => ?_, hi⟩
  have hu : IsUnit A.det := by rw [det_eq_one_of_isLowerUnitriangular hA]; exact isUnit_one
  have := congrFun (congrFun (Matrix.mul_nonsing_inv A hu) a) a
  rwa [mul_apply_diag_of_isLowerTriangular hA.2 hi, Matrix.one_apply_eq, hA.1, one_mul] at this

lemma inv_eq_adjugate_of_isLowerUnitriangular {A : Matrix (Fin m) (Fin m) F} (hA : IsLowerUnitriangular A) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, det_eq_one_of_isLowerUnitriangular hA]; simp

lemma isLowerUnitriangular_one : IsLowerUnitriangular (1 : Matrix (Fin m) (Fin m) F) :=
  ⟨fun a => by simp, fun a l h => by simp [Matrix.one_apply_ne h.ne]⟩

def EntriesMemSubring (S : Subring F) (A : Matrix (Fin m) (Fin m) F) : Prop := ∀ a l, A a l ∈ S

lemma entriesMemSubring_mul {S : Subring F} {A B : Matrix (Fin m) (Fin m) F} (hA : EntriesMemSubring S A) (hB : EntriesMemSubring S B) :
    EntriesMemSubring S (A * B) := fun a l => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => S.mul_mem (hA a k) (hB k l)

lemma entriesMemSubring_one (S : Subring F) : EntriesMemSubring S (1 : Matrix (Fin m) (Fin m) F) := fun a l => by
  by_cases h : a = l
  · subst h; simp [S.one_mem]
  · simp [Matrix.one_apply_ne h, S.zero_mem]

lemma entriesMemSubring_adjugate {S : Subring F} {A : Matrix (Fin m) (Fin m) F} (hA : EntriesMemSubring S A) :
    EntriesMemSubring S A.adjugate := by
  let subfieldMatrix : Matrix (Fin m) (Fin m) S := fun a l => ⟨A a l, hA a l⟩
  have hA0 : A = S.subtype.mapMatrix subfieldMatrix := by ext a l; rfl
  intro a l
  rw [hA0, ← RingHom.map_adjugate]
  exact (subfieldMatrix.adjugate a l).2

lemma entriesMemSubring_inv {S : Subring F} {A : Matrix (Fin m) (Fin m) F} (hu : IsLowerUnitriangular A) (hA : EntriesMemSubring S A) :
    EntriesMemSubring S A⁻¹ := by
  rw [inv_eq_adjugate_of_isLowerUnitriangular hu]
  exact entriesMemSubring_adjugate hA

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {m : ℕ}

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → M) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_mul_apply_le_mul {A B : Matrix (Fin m) (Fin m) M} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ a l, ‖A a l‖ ≤ x) (hB : ∀ a l, ‖B a l‖ ≤ y) (a l : Fin m) : ‖(A * B) a l‖ ≤ x * y := by
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg hx hy) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA a k) (hB k l) (norm_nonneg _) hx

lemma norm_det_le_one {A : Matrix (Fin m) (Fin m) M} (hA : ∀ a l, ‖A a l‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using hp
  · rw [Units.neg_smul, one_smul, norm_neg]
    exact hp

lemma norm_adjugate_apply_le_one {A : Matrix (Fin m) (Fin m) M} (hA : ∀ a l, ‖A a l‖ ≤ 1) (a l : Fin m) :
    ‖A.adjugate a l‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one fun i j => ?_
  by_cases h : i = l
  · subst h
    rw [Matrix.updateRow_self]
    by_cases h' : j = a
    · subst h'; simp
    · simp [h']
  · rw [Matrix.updateRow_ne h]
    exact hA i j

lemma norm_inv_apply_le_one {A : Matrix (Fin m) (Fin m) M} (hu : IsLowerUnitriangular A) (hA : ∀ a l, ‖A a l‖ ≤ 1)
    (a l : Fin m) : ‖A⁻¹ a l‖ ≤ 1 := by
  rw [inv_eq_adjugate_of_isLowerUnitriangular hu]
  exact norm_adjugate_apply_le_one hA a l

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end UnitriangularMatrices

section AnisotropicPrincipalPart

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

theorem norm_pow_le_norm_sum_of_isAnisotropicPrincipalPart (p : ℕ) [hp : Fact p.Prime] {M : Type u} [NormedField M] [IsUltrametricDist M]
    (P : Subfield M) (perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ) {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hA : IsAnisotropicPrincipalPart p d α) (αt : Fin r → normValuationSubring M)
    (hαt : ∀ l, IsLocalRing.residue (normValuationSubring M) (αt l) = α l (d l))
    (x : Fin r → M) (l₀ : Fin r) :
    ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, (αt l : M) * x l ^ p ^ d l‖ := by
  obtain ⟨l₁, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun l => ‖x l‖ ^ p ^ d l)
    ⟨l₀, Finset.mem_univ _⟩
  set lam := ‖x l₁‖ ^ p ^ d l₁ with hlam
  have h0 : ‖x l₀‖ ^ p ^ d l₀ ≤ lam := hmax l₀ (Finset.mem_univ _)
  rcases (pow_nonneg (norm_nonneg (x l₁)) (p ^ d l₁)).eq_or_lt with hz | hpos
  · have hl0 : lam = 0 := by rw [hlam]; exact hz.symm
    rw [hl0] at h0; exact h0.trans (norm_nonneg _)
  obtain ⟨π, hπP, hπ⟩ := onto lam hpos.le
  have hπ0 : π ≠ 0 := by intro h; rw [h, norm_zero] at hπ; linarith
  choose ρ hρP hρ using fun l => exists_pow_pow_eq_of_perfect p P perf (d l) π hπP
  have hρ0 : ∀ l, ρ l ≠ 0 := fun l h => hπ0 (by rw [← hρ l, h, zero_pow (pow_ne_zero _ hp.out.ne_zero)])
  have hρn : ∀ l, ‖ρ l‖ ^ p ^ d l = lam := fun l => by rw [← norm_pow, hρ l, hπ]
  set y : Fin r → M := fun l => x l / ρ l with hy
  have hyn : ∀ l, ‖y l‖ ^ p ^ d l = ‖x l‖ ^ p ^ d l / lam := fun l => by
    rw [hy]; simp only; rw [norm_div, div_pow, hρn]
  have hy1 : ∀ l, ‖y l‖ ≤ 1 := fun l => by
    have : ‖y l‖ ^ p ^ d l ≤ 1 := by
      rw [hyn, div_le_one hpos]; exact hmax l (Finset.mem_univ _)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 this
  have hy1' : ‖y l₁‖ = 1 := by
    have : ‖y l₁‖ ^ p ^ d l₁ = 1 := by rw [hyn, div_self hpos.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 this
  let yO : Fin r → normValuationSubring M := fun l => ⟨y l, mem_normValuationSubring_iff.2 (hy1 l)⟩
  let w : normValuationSubring M := ∑ l, αt l * yO l ^ p ^ d l
  have hw : (normValuationSubring M).subtype w = ∑ l, (αt l : M) * y l ^ p ^ d l := by
    simp only [w, map_sum, map_mul, map_pow]; rfl
  have hsum : ∑ l, (αt l : M) * x l ^ p ^ d l = π * (normValuationSubring M).subtype w := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : x l = ρ l * y l := by rw [hy]; simp only; field_simp [hρ0 l]
    rw [this, mul_pow, hρ l]; ring
  have hres : IsLocalRing.residue (normValuationSubring M) w ≠ 0 := by
    intro h
    have h2 : ∑ l, α l (d l) * (IsLocalRing.residue (normValuationSubring M) (yO l)) ^ p ^ d l = 0 := by
      rw [← h]; simp only [w, map_sum, map_mul, map_pow, hαt]
    have := congrFun (hA _ h2) l₁
    rw [Pi.zero_apply, residue_eq_zero_iff_norm_lt_one] at this
    have h3 : ‖((yO l₁ : normValuationSubring M) : M)‖ = 1 := hy1'
    linarith
  have hw1 : ‖((w : normValuationSubring M) : M)‖ = 1 := (residue_ne_zero_iff_norm_eq_one w).1 hres
  rw [hsum, norm_mul, hπ, subtype_normValuationSubring_apply, hw1, mul_one]
  exact h0

end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end AnisotropicPrincipalPart

end AnisotropicPrincipalPart

section LimitFieldHomRatio

section LimitFieldHom

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

lemma matrix_ext_of_map_evalRingHom {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)] {Rg : Subring (∀ n, H n)} {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) Rg} (h : ∀ n, A.map (evalRingHom Rg n) = B.map (evalRingHom Rg n)) : A = B := by
  funext a l
  exact ext_evalRingHom fun n => congrFun (congrFun (h n) a) l

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {H' : ℕ → Type u} [∀ n, NormedField (H' n)] [∀ n, IsUltrametricDist (H' n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (∀ n, H n)} {π : Rg →+* K}
  {K' : Type u} [NormedField K'] [IsUltrametricDist K'] {Rg' : Subring (∀ n, H' n)}
  {π' : Rg' →+* K'}

def componentwiseSeqHom (hc : ScaledUltralimitData H t U K Rg π) (hc' : ScaledUltralimitData H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) : Rg →+* Rg' :=
  (RingHom.pi fun n => (ι n).comp (evalRingHom Rg n)).codRestrict Rg' fun x => by
    obtain ⟨C, hC⟩ := (hc.mem (x : ∀ n, H n)).1 x.2
    exact (hc'.mem _).2 ⟨C, fun n => by
      show ‖ι n (evalRingHom Rg n x)‖ ≤ _
      rw [hι]; exact hC n⟩

lemma evalRingHom_componentwiseSeqHom (hc : ScaledUltralimitData H t U K Rg π) (hc' : ScaledUltralimitData H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) (n : ℕ) :
    evalRingHom Rg' n (componentwiseSeqHom hc hc' ι hι x) = ι n (evalRingHom Rg n x) := rfl

lemma norm_proj_componentwiseSeqHom (hc : ScaledUltralimitData H t U K Rg π) (hc' : ScaledUltralimitData H' t U K' Rg' π') (ι : ∀ n, H n →+* H' n)
    (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) : ‖π' (componentwiseSeqHom hc hc' ι hι x)‖ = ‖π x‖ := by
  refine tendsto_nhds_unique (hc'.lim (componentwiseSeqHom hc hc' ι hι x)) ?_
  have := hc.lim x
  refine this.congr fun n => ?_
  show ‖(x : ∀ n, H n) n‖ ^ (1 / t n) = ‖ι n (evalRingHom Rg n x)‖ ^ (1 / t n)
  rw [hι]; rfl

noncomputable def limitFieldHom (hc : ScaledUltralimitData H t U K Rg π) (hc' : ScaledUltralimitData H' t U K' Rg' π')
    (ι : ∀ n, H n →+* H' n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) : K →+* K' :=
  (π.liftOfSurjective hc.surj) ⟨π'.comp (componentwiseSeqHom hc hc' ι hι), fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [RingHom.comp_apply, ← norm_eq_zero, norm_proj_componentwiseSeqHom, hx, norm_zero]⟩

lemma limitFieldHom_apply_proj (hc : ScaledUltralimitData H t U K Rg π) (hc' : ScaledUltralimitData H' t U K' Rg' π')
    (ι : ∀ n, H n →+* H' n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (x : Rg) :
    limitFieldHom hc hc' ι hι (π x) = π' (componentwiseSeqHom hc hc' ι hι x) :=
  RingHom.liftOfSurjective_comp_apply _ hc.surj _ x

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma residueFieldHom_eq_of_eqOn_subfield (hc : ScaledUltralimitData H t U K Rg π) (K1 : Subfield E)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, T₁ n x = T₂ n x) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField E) :
    residueFieldHom hc T₁ hT₁ k = residueFieldHom hc T₂ hT₂ k := by
  rw [← residue_residueLift K1 himm k, residueFieldHom_residue, residueFieldHom_residue]
  congr 1
  exact ext_evalRingHom fun n => hag n _ (residueLift_mem K1 himm k)

lemma residueFieldHom_eq_proj_residueLift (hc : ScaledUltralimitData H t U K Rg π) (K1 : Subfield E)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField E) :
    residueFieldHom hc T hT k = π (valuationSubringHom hc T hT (residueLift K1 himm k)) := by
  conv_lhs => rw [← residue_residueLift K1 himm k]
  rfl

end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (ℕ → M)} {π : Rg →+* K}

def seqSubringOfSubfield (Rg : Subring (ℕ → M)) : Subring Rg where
  carrier := {x | ∀ n, (x : ℕ → M) n ∈ K1}
  mul_mem' hx hy n := K1.mul_mem (hx n) (hy n)
  one_mem' n := K1.one_mem
  add_mem' hx hy n := K1.add_mem (hx n) (hy n)
  zero_mem' n := K1.zero_mem
  neg_mem' hx n := K1.neg_mem (hx n)

def limitSubringOfSubfield (Rg : Subring (ℕ → M)) (π : Rg →+* K) : Subring K := (seqSubringOfSubfield K1 Rg).map π

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {K' : Type u} [NormedField K'] [IsUltrametricDist K'] {Rg' : Subring (∀ n, H n)}
  {π' : Rg' →+* K'}

lemma limitFieldHom_eq_of_eqOn_subfield (hc : ScaledUltralimitData (fun _ => M) t U K Rg π) (hc' : ScaledUltralimitData H t U K' Rg' π')
    (ι₁ ι₂ : ∀ n, M →+* H n) (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) {y : K} (hy : y ∈ limitSubringOfSubfield K1 Rg π) :
    limitFieldHom hc hc' ι₁ hι₁ y = limitFieldHom hc hc' ι₂ hι₂ y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [limitFieldHom_apply_proj, limitFieldHom_apply_proj]
  congr 1
  exact ext_evalRingHom fun n => hag n _ (hx n)

lemma residueFieldHom_id_mem_limitSubringOfSubfield (hc : ScaledUltralimitData (fun _ => M) t U K Rg π)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    residueFieldHom hc (fun _ => RingHom.id M) (fun _ _ => rfl) k ∈ limitSubringOfSubfield K1 Rg π := by
  rw [residueFieldHom_eq_proj_residueLift hc K1 himm]
  exact ⟨_, fun n => residueLift_mem K1 himm k, rfl⟩

end

section
variable {σ : Type*}
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)

noncomputable def evalLiftedCoeffs {Ω : Type u} [Field Ω] (ι : M →+* Ω) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M))
    (y : σ → Ω) : Ω :=
  ∑ d ∈ f.support, ι (residueLift K1 himm (f.coeff d)) * ∏ i ∈ d.support, y i ^ d i

lemma norm_evalLiftedCoeffs_le_one {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Ω) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖evalLiftedCoeffs K1 himm ι f y‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, hι, norm_prod]
  refine mul_le_one₀ (norm_residueLift_le_one K1 himm _) (Finset.prod_nonneg fun i _ => norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy i)

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {K : Type u} [NormedField K] [IsUltrametricDist K] {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

noncomputable def evalLiftedCoeffsSeq (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Rg) : Rg :=
  ∑ d ∈ f.support, valuationSubringHom hc T hT (residueLift K1 himm (f.coeff d)) * ∏ i ∈ d.support, y i ^ d i

lemma evalRingHom_evalLiftedCoeffsSeq (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Rg) (n : ℕ) :
    evalRingHom Rg n (evalLiftedCoeffsSeq K1 himm hc T hT f y) = evalLiftedCoeffs K1 himm (T n) f (fun i => evalRingHom Rg n (y i)) := by
  simp only [evalLiftedCoeffsSeq, evalLiftedCoeffs, map_sum, map_mul, map_prod, map_pow]
  rfl

lemma eval₂_residueFieldHom_eq_evalLiftedCoeffsSeq (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, M →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (f : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (y : σ → Rg) :
    eval₂ (residueFieldHom hc T hT) (fun i => π (y i)) f = π (evalLiftedCoeffsSeq K1 himm hc T hT f y) := by
  rw [MvPolynomial.eval₂_eq, evalLiftedCoeffsSeq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, residueFieldHom_eq_proj_residueLift hc K1 himm]
  simp only [map_pow]

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end LimitFieldHom

section AdditivePolynomialPoints

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {κ : Type u} [Field κ] {m n : ℕ}

lemma algHom_aeval {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') {σ : Type*} (x : σ → R) (f : MvPolynomial σ κ) :
    j (aeval x f) = aeval (fun i => j (x i)) f := by
  rw [← comp_aeval]
  rfl

lemma mul_mem_points (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) : g * g' ∈ T.points R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, -⟩ := T.mul R x x'
  exact ⟨x'', h.symm⟩

lemma exists_mul_eq_one_of_mem_points (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) : ∃ g' ∈ T.points R, g * g' = 1 := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', h, -⟩ := T.inv R x
  exact ⟨_, ⟨x', rfl⟩, h⟩

lemma map_mem_points (T : UnipotentCoordinateTower κ m n) {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R]
    [Algebra κ R'] (j : R →ₐ[κ] R') {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    g.map j ∈ T.points R' := by
  obtain ⟨x, rfl⟩ := hg
  refine ⟨fun i => j (x i), ?_⟩
  ext a l
  simp only [Matrix.map_apply]
  rw [algHom_aeval]

lemma aeval_entries_map {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (f : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (g.map j)) f = j (aeval (entries g) f) := by
  rw [algHom_aeval]
  rfl

lemma evalAdditivePolynomial_add (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Algebra κ R] [CharP R p]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    evalAdditivePolynomial p d α (y + y') = evalAdditivePolynomial p d α y + evalAdditivePolynomial p d α y' := by
  simp only [evalAdditivePolynomial, ← Finset.sum_add_distrib, Pi.add_apply, add_pow_char_pow, mul_add]

lemma map_evalAdditivePolynomial (p : ℕ) {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y : Fin r → R) :
    j (evalAdditivePolynomial p d α y) = evalAdditivePolynomial p d α fun l => j (y l) := by
  simp only [evalAdditivePolynomial, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem evalAdditivePolynomial_character_eq_of_ratio_mem_stabilizer (p : ℕ) [Fact p.Prime] (T : UnipotentCoordinateTower κ m n)
    (J : Set (MvPolynomial (Fin m) κ)) (c : MvPolynomial (Fin m × Fin m) κ) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) κ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (hchar : ∀ l, T.IsCharacter (χ l))
    {KM KP : Type u} [Field KM] [Field KP] [Algebra κ KM] [Algebra κ KP] [CharP KP p]
    (hstab : ∀ g ∈ T.points KP, MemUnitriangularStabilizer (algebraMap κ KP) J g → aeval (entries g) c = 0)
    (hsplit : ∀ g ∈ T.points KP, aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l))
    (j₁ j₂ : KM →ₐ[κ] KP) (a' : Matrix (Fin m) (Fin m) KM) (ha' : a' ∈ T.points KM)
    (τ : Matrix (Fin m) (Fin m) KP) (hτ : a'.map j₁ = τ * a'.map j₂)
    (hτS : MemUnitriangularStabilizer (algebraMap κ KP) J τ) :
    (∀ l, j₁ (aeval (entries a') (χ l)) = aeval (entries τ) (χ l) + j₂ (aeval (entries a') (χ l))) ∧
    j₁ (evalAdditivePolynomial p d α fun l => aeval (entries a') (χ l)) =
      j₂ (evalAdditivePolynomial p d α fun l => aeval (entries a') (χ l)) := by
  have h1 := map_mem_points T j₁ ha'
  have h2 := map_mem_points T j₂ ha'
  obtain ⟨g', hg', hgg'⟩ := exists_mul_eq_one_of_mem_points T h2
  have hτT : τ ∈ T.points KP := by
    have e : τ = a'.map j₁ * g' := by rw [hτ, Matrix.mul_assoc, hgg', Matrix.mul_one]
    rw [e]
    exact mul_mem_points T h1 hg'
  have hE1 : ∀ l, j₁ (aeval (entries a') (χ l)) = aeval (entries τ) (χ l) + j₂ (aeval (entries a') (χ l)) :=
    fun l => by
      rw [← aeval_entries_map, ← aeval_entries_map, hτ]
      exact hchar l KP τ hτT _ h2
  refine ⟨hE1, ?_⟩
  have h0 : (evalAdditivePolynomial p d α fun l => aeval (entries τ) (χ l)) = 0 := by
    rw [← hsplit τ hτT]
    exact hstab τ hτT hτS
  rw [map_evalAdditivePolynomial, map_evalAdditivePolynomial]
  have e : (fun l => j₁ (aeval (entries a') (χ l))) =
      (fun l => aeval (entries τ) (χ l)) + fun l => j₂ (aeval (entries a') (χ l)) := funext hE1
  rw [e, evalAdditivePolynomial_add, h0, zero_add]

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end AdditivePolynomialPoints

section LimitFieldHomRatio

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
  {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {KP : Type u} [NormedField KP] [IsUltrametricDist KP] {RP : Subring (∀ n, H n)}
  {πP : RP →+* KP} {m : ℕ}

lemma limitFieldHom_residueFieldHom_id (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) (hcP : ScaledUltralimitData H t U KP RP πP)
    (ι : ∀ n, M →+* H n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    limitFieldHom hcM hcP ι hι (residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k) = residueFieldHom hcP ι hι k := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective k
  rw [residueFieldHom_residue, residueFieldHom_residue, limitFieldHom_apply_proj]
  rfl

lemma map_inv_eq_inv_map {E F : Type u} [Field E] [Field F] (f : E →+* F) (X : Matrix (Fin m) (Fin m) E)
    (hX : X.det ≠ 0) : X⁻¹.map f = (X.map f)⁻¹ :=
  (Matrix.inv_eq_right_inv (map_mul_map_inv_eq_one f X (isUnit_iff_ne_zero.2 hX))).symm

theorem memUnitriangularStabilizer_frameReduction_ratio (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (hcP : ScaledUltralimitData H t U KP RP πP) (ι₁ ι₂ : ∀ n, M →+* H n)
    (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx)
    (hMd : ∀ a, Mx a a ≠ 0) (hMK : ∀ a, Mx a a ∈ K1) (I : Set (MvPolynomial (Fin m) M))
    (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I) (τs : Matrix (Fin m) (Fin m) RP)
    (hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹) :
    MemUnitriangularStabilizer (residueFieldHom hcP ι₁ hι₁) (frameReduction Mx I) (τs.map πP) := by
  have hfd := finiteDimensional_comap_linearSubst_span Mx hMt hMd I hIb
  obtain ⟨d, G, β, hGV, hGc, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ hfd le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGc s)
  have hGV' : ∀ s, linearSubst Mx (G s) ∈ Submodule.span M I := fun s => hGV s
  have hGsp' : ∀ Q, linearSubst Mx Q ∈ Submodule.span M I → Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s :=
    fun Q hQ => hGsp Q hQ
  have hI : ∀ n, ∀ P ∈ I, ∀ α, ι₁ n (P.coeff α) = ι₂ n (P.coeff α) := fun n P hP α =>
    hag n _ (hIK P hP α)
  have hφ : residueFieldHom hcP ι₂ hι₂ = residueFieldHom hcP ι₁ hι₁ :=
    RingHom.ext fun k => (residueFieldHom_eq_of_eqOn_subfield hcP K1 himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  have hext := spanMap_frameReduction_eq_span (residueFieldHom hcP ι₁ hι₁) Mx I G Gt β hGt hGV' hGsp'
  have htr := fun s => linearSubst_map_residueFieldHom_mem_span hcP ι₁ ι₂ hι₁ hι₂ I hI Mx hMt hMd G Gt β hGt hGV' hGp hGsp' τs hτ s
  rw [hφ] at htr
  have hdiag : ∀ n a, ι₁ n (Mx a a) = ι₂ n (Mx a a) := fun n a => hag n _ (hMK a)
  have hm := fun n => isLowerUnitriangular_mul_inv_and_mul_eq_one hMt hMd (ι₁ n) (ι₂ n) (hdiag n)
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, ?_⟩
  · have : τs a a = 1 := ext_evalRingHom fun n => by
      have := congrFun (congrFun (hτ n) a) a
      rw [Matrix.map_apply] at this
      rw [this, (hm n).1.1 a, map_one]
    simp [Matrix.map_apply, this]
  · have : τs a l = 0 := ext_evalRingHom fun n => by
      have := congrFun (congrFun (hτ n) a) l
      rw [Matrix.map_apply] at this
      rw [this, (hm n).1.2 a l hal, map_zero]
    simp [Matrix.map_apply, this]
  · intro Q hQ
    rw [hext] at hQ ⊢
    have hle : Submodule.span KP (Set.range fun s =>
          map (residueFieldHom hcP ι₁ hι₁) (map (IsLocalRing.residue (normValuationSubring M)) (Gt s))) ≤
        (Submodule.span KP (Set.range fun s =>
          map (residueFieldHom hcP ι₁ hι₁) (map (IsLocalRing.residue (normValuationSubring M)) (Gt s)))).comap
          (linearSubst (τs.map πP)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      exact htr s
    exact hle hQ

theorem map_limitFieldHom_eq_ratio_mul (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) (hcP : ScaledUltralimitData H t U KP RP πP)
    (ι₁ ι₂ : ∀ n, M →+* H n)
    (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx)
    (hMd : ∀ a, Mx a a ≠ 0) (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    (τs : Matrix (Fin m) (Fin m) RP)
    (hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹) :
    (A.map πM).map (limitFieldHom hcM hcP ι₁ hι₁) =
      τs.map πP * (A.map πM).map (limitFieldHom hcM hcP ι₂ hι₂) := by
  have hJ : ∀ (ι : ∀ n, M →+* H n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖),
      (A.map πM).map (limitFieldHom hcM hcP ι hι) = (A.map (componentwiseSeqHom hcM hcP ι hι)).map πP := by
    intro ι hι; ext a l; simp [Matrix.map_apply, limitFieldHom_apply_proj]
  have hR : A.map (componentwiseSeqHom hcM hcP ι₁ hι₁) = τs * A.map (componentwiseSeqHom hcM hcP ι₂ hι₂) := by
    refine matrix_ext_of_map_evalRingHom fun n => ?_
    have hc : ∀ (ι : ∀ n, M →+* H n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖),
        (A.map (componentwiseSeqHom hcM hcP ι hι)).map (evalRingHom RP n) = (Mx * (Ms n)⁻¹).map (ι n) := by
      intro ι hι; rw [← hA n]; ext a l; rfl
    have hdM : Mx.det ≠ 0 := det_ne_zero_of_isLowerTriangular hMt hMd
    have hd2 : (Mx.map (ι₂ n)).det ≠ 0 := by
      have : (Mx.map (ι₂ n)).det = ι₂ n Mx.det := (RingHom.map_det _ _).symm
      rw [this]; exact (map_ne_zero _).2 hdM
    have hMs : (Ms n).map (ι₁ n) = (Ms n).map (ι₂ n) := by
      ext a l; exact hag n _ (hMsK n a l)
    have hinv : (Ms n)⁻¹.map (ι₁ n) = (Ms n)⁻¹.map (ι₂ n) := by
      rw [map_inv_eq_inv_map _ _ (hMsd n), map_inv_eq_inv_map _ _ (hMsd n), hMs]
    rw [Matrix.map_mul, hc, hτ, hc, Matrix.map_mul, Matrix.map_mul, hinv, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Mx.map (ι₁ n)), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd2),
      Matrix.mul_one]
  rw [hJ, hJ, hR, Matrix.map_mul]

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end LimitFieldHomRatio

end LimitFieldHomRatio

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

structure IsometricEmbeddingPair (M : Type u) [NormedField M] (K1 : Subfield M) : Type (u + 1) where
  Ω : Type u
  [instNormedField : NormedField Ω]
  [um : IsUltrametricDist Ω]
  ι₁ : M →+* Ω
  ι₂ : M →+* Ω
  iso₁ : ∀ x, ‖ι₁ x‖ = ‖x‖
  iso₂ : ∀ x, ‖ι₂ x‖ = ‖x‖
  ag : ∀ x ∈ K1, ι₁ x = ι₂ x

attribute [instance] IsometricEmbeddingPair.instNormedField IsometricEmbeddingPair.um

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

def IsometricEmbeddingPair.id : IsometricEmbeddingPair M K1 where
  Ω := M
  ι₁ := RingHom.id M
  ι₂ := RingHom.id M
  iso₁ _ := rfl
  iso₂ _ := rfl
  ag _ _ := rfl

noncomputable def embeddingRatioMatrix (Mx : Matrix (Fin m) (Fin m) M) (Q : IsometricEmbeddingPair M K1) :
    Matrix (Fin m) (Fin m) Q.Ω :=
  Mx.map Q.ι₁ * (Mx.map Q.ι₂)⁻¹

lemma norm_map_apply {Ω : Type u} [NormedField Ω] (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (X : Matrix (Fin m) (Fin m) M) (a l : Fin m) : ‖(X.map ι) a l‖ = ‖X a l‖ := hι _

lemma le_one_of_forall_one_lt_le_mul_self {x : ℝ} (h : ∀ ρ : ℝ, 1 < ρ → x ≤ ρ * ρ) : x ≤ 1 := by
  by_contra hx
  rw [not_le] at hx
  have h1 : 1 < (1 + x) / 2 := by linarith
  have h2 := h (Real.sqrt ((1 + x) / 2)) (by
    have := Real.sqrt_lt_sqrt zero_le_one h1
    rwa [Real.sqrt_one] at this)
  rw [Real.mul_self_sqrt (by linarith)] at h2
  linarith

theorem norm_embeddingRatioMatrix_apply_le_one (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Q : IsometricEmbeddingPair M K1) (a l : Fin m) : ‖embeddingRatioMatrix K1 Mx Q a l‖ ≤ 1 := by
  refine le_one_of_forall_one_lt_le_mul_self fun ρ hρ => ?_
  obtain ⟨M', hK, hd', hW⟩ := happ ρ hρ
  have hdM : Mx.det ≠ 0 := det_ne_zero_of_isLowerTriangular hMt hMd
  have hM' : M'.map Q.ι₁ = M'.map Q.ι₂ := by ext a l; exact Q.ag _ (hK a l)
  have hd2 : (M'.map Q.ι₂).det ≠ 0 := by
    have : (M'.map Q.ι₂).det = Q.ι₂ M'.det := (RingHom.map_det _ _).symm
    rw [this]; exact (map_ne_zero _).2 hd'
  have heq : embeddingRatioMatrix K1 Mx Q = (Mx * M'⁻¹).map Q.ι₁ * (M' * Mx⁻¹).map Q.ι₂ := by
    rw [embeddingRatioMatrix, Matrix.map_mul, Matrix.map_mul, map_inv_eq_inv_map _ _ hd', map_inv_eq_inv_map _ _ hdM, hM',
      Matrix.mul_assoc, ← Matrix.mul_assoc (M'.map Q.ι₂)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd2), Matrix.one_mul]
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  rw [heq]
  exact norm_mul_apply_le_mul hρ0 hρ0 (fun a l => by rw [norm_map_apply _ Q.iso₁]; exact (hW a l).2)
    (fun a l => by rw [norm_map_apply _ Q.iso₂]; exact (hW a l).1) a l

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
