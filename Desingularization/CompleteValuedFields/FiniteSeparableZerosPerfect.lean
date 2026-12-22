module

public import Desingularization.CompleteValuedFields.NormIntegralElements
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Desingularization.CompleteValuedFields.PolynomialApprox

@[expose] public section

section OrthoPBasisSeparableAdjoin

section AlgEquivRestrictExtend

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

variable {E P : Type*} [Field E] [Field P] [IsAlgClosed P] [Algebra E P]

theorem exists_algEquiv_restrict_algebraicClosure_eq (τ : algebraicClosure E P ≃ₐ[E] algebraicClosure E P) :
    ∃ g : P ≃ₐ[E] P, ∀ a : algebraicClosure E P, g a = τ a := by
  let A := algebraicClosure E P
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A P
  let R := Algebra.adjoin A (Set.range ((↑) : s → P))
  haveI : IsAlgClosure R P := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e : R ≃+* R := hs.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s τ.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  let g0 : P ≃+* P := IsAlgClosure.equivOfEquiv P P e
  have hg0 : ∀ a : A, g0 a = τ a := by
    intro a
    have h1 : ∀ b : A, (b : P) = algebraMap R P (hs.1.aevalEquiv (MvPolynomial.C b)) := by
      intro b
      rw [AlgebraicIndependent.algebraMap_aevalEquiv, MvPolynomial.aeval_C]; rfl
    rw [h1 a, IsAlgClosure.equivOfEquiv_algebraMap, h1 (τ a)]
    have he : e (hs.1.aevalEquiv (MvPolynomial.C a)) =
        hs.1.aevalEquiv (MvPolynomial.C (τ a)) := by
      show hs.1.aevalEquiv (MvPolynomial.mapEquiv s τ.toRingEquiv
        (hs.1.aevalEquiv.symm (hs.1.aevalEquiv (MvPolynomial.C a)))) = _
      rw [AlgEquiv.symm_apply_apply]
      simp [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [he]
  refine ⟨AlgEquiv.ofCommutes g0 ?_, hg0⟩
  intro c
  have h := hg0 (algebraMap E A c)
  rw [τ.commutes] at h
  exact h

theorem exists_algEquiv_restrict_eq (H : IntermediateField E P) [Algebra.IsAlgebraic E H] (σ : H →ₐ[E] P) :
    ∃ g : P ≃ₐ[E] P, ∀ x : H, g x = σ x := by
  let A := algebraicClosure E P
  have hHA : H ≤ A := fun x hx =>
    mem_algebraicClosure_iff.2
      ((Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : H)).algHom (IsScalarTower.toAlgHom E H P))
  let f : IntermediateField.restrict hHA →ₐ[E] P :=
    σ.comp (IntermediateField.restrictAlgEquiv hHA).symm.toAlgHom
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (K := P)
    (L := IntermediateField.restrict hHA)
    (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩) f
  let φ' : A →ₐ[E] A := φ.codRestrict A.toSubalgebra
    (fun a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom φ))
  let τ := AlgEquiv.ofBijective φ' (Algebra.IsAlgebraic.algHom_bijective φ')
  obtain ⟨g, hg⟩ := exists_algEquiv_restrict_algebraicClosure_eq τ
  refine ⟨g, fun x => ?_⟩
  have hx : (x : P) = ((⟨x, hHA x.2⟩ : A) : P) := rfl
  rw [hx, hg]
  show φ ⟨x, hHA x.2⟩ = σ x
  have hm : (⟨x, hHA x.2⟩ : A) ∈ IntermediateField.restrict hHA :=
    (IntermediateField.mem_restrict hHA _).2 x.2
  have h2 := congrArg (fun F => F ⟨⟨x, hHA x.2⟩, hm⟩) hφ
  simp only [AlgHom.comp_apply] at h2
  rw [show (⟨x, hHA x.2⟩ : A) = (IntermediateField.restrict hHA).val ⟨⟨x, hHA x.2⟩, hm⟩ from rfl,
    h2]
  simp only [f, AlgHom.comp_apply]
  congr 1
  apply (IntermediateField.restrictAlgEquiv hHA).injective
  simp
  apply Subtype.ext; apply Subtype.ext; rfl

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end AlgEquivRestrictExtend

section NormDetMinor

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem det_mul_eq_sum_prod_mul_det {T α : Type*} [Fintype T] [DecidableEq T] [Fintype α] [DecidableEq α]
    (A : Matrix T α P) (B : Matrix α T P) :
    (A * B).det = ∑ r : T → α, (∏ τ, B (r τ) τ) * (Matrix.of fun σ τ => A σ (r τ)).det := by
  rw [← Matrix.det_transpose]
  have h1 : (A * B).transpose = Matrix.of (fun τ => ∑ a, B a τ • fun σ => A σ a) := by
    ext τ σ; simp [Matrix.mul_apply, mul_comm, Finset.sum_apply]
  rw [h1]
  have hm := (Matrix.detRowAlternating (n := T) (R := P)).toMultilinearMap.map_sum
    (fun τ a => B a τ • fun σ => A σ a)
  change Matrix.detRowAlternating _ = _
  simp only [AlternatingMap.coe_multilinearMap] at hm
  refine Eq.trans hm ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := T) (R := P)).toMultilinearMap.map_smul_univ
    (fun τ => B (r τ) τ) (fun τ σ => A σ (r τ))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  rw [h2, smul_eq_mul, ← Matrix.det_transpose (Matrix.of fun σ τ => A σ (r τ))]
  rfl

theorem exists_one_le_norm_det_minor_of_mul_eq_one {T α : Type*} [Fintype T] [DecidableEq T] [Fintype α] [DecidableEq α]
    (A : Matrix T α P) (B : Matrix α T P) (hB : ∀ a τ, ‖B a τ‖ ≤ 1) (hAB : A * B = 1) :
    ∃ r : T → α, 1 ≤ ‖(Matrix.of fun σ τ => A σ (r τ)).det‖ := by
  by_contra h
  simp only [not_exists, not_le] at h
  have := det_mul_eq_sum_prod_mul_det A B
  rw [hAB, Matrix.det_one] at this
  have hlt : ‖∑ r : T → α, (∏ τ, B (r τ) τ) * (Matrix.of fun σ τ => A σ (r τ)).det‖ < 1 := by
    apply norm_sum_lt_one
    intro r _
    rw [norm_mul]
    calc ‖∏ τ, B (r τ) τ‖ * ‖(Matrix.of fun σ τ => A σ (r τ)).det‖
        ≤ 1 * ‖(Matrix.of fun σ τ => A σ (r τ)).det‖ :=
          mul_le_mul_of_nonneg_right (norm_prod_le_one _ _ fun τ _ => hB _ _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h r
  rw [← this, norm_one] at hlt
  exact lt_irrefl _ hlt

end

section
variable {E P : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField P]
  [IsUltrametricDist P] [NormedAlgebra E P] {H : IntermediateField E P} [Algebra.IsIntegral E H]

theorem norm_coeff_le_norm_sum_of_one_le_norm_det {T : Type*} [Fintype T] [DecidableEq T] (e : T → (H →ₐ[E] P)) (w : T → H)
    (hw : ∀ τ, ‖(w τ : P)‖ ≤ 1) (hdet : 1 ≤ ‖(Matrix.of fun σ τ => e σ (w τ)).det‖)
    (c : T → E) (τ : T) : ‖c τ‖ ≤ ‖((∑ τ', c τ' • w τ' : H) : P)‖ := by
  set M : Matrix T T P := Matrix.of fun σ τ => e σ (w τ) with hMdef
  set x : H := ∑ τ', c τ' • w τ' with hx
  have hM : ∀ σ τ, ‖M σ τ‖ ≤ 1 := by
    intro σ τ
    simp only [M, Matrix.of_apply]
    rw [norm_algHom_apply_of_isIntegral _ _ (Algebra.IsIntegral.isIntegral _)]; exact hw τ
  have hdet1 : ‖M.det‖ = 1 := le_antisymm (norm_det_le_one M hM) hdet
  let c' : T → P := fun τ => algebraMap E P (c τ)
  have hy : ∀ σ, e σ x = (M.mulVec c') σ := by
    intro σ
    simp only [x, map_sum, map_smul, Matrix.mulVec, dotProduct, M, Matrix.of_apply, c',
      Algebra.smul_def, mul_comm, AlgHom.commutes]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgHom.commutes]; exact mul_comm _ _
  have hadj : M.adjugate.mulVec (M.mulVec c') = M.det • c' := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : M.det * c' τ = ∑ σ, M.adjugate τ σ * e σ x := by
    have := congrFun hadj τ
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hy σ]; rfl
  have hc : ‖c τ‖ = ‖M.det * c' τ‖ := by
    rw [norm_mul, hdet1, one_mul]; simp only [c', norm_algebraMap']
  rw [hc, key]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro σ _
  rw [norm_mul, norm_algHom_apply_of_isIntegral _ _ (Algebra.IsIntegral.isIntegral _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_adjugate_apply_le_one M hM τ σ)

theorem linearIndependent_of_one_le_norm_det {T : Type*} [Fintype T] [DecidableEq T] (e : T → (H →ₐ[E] P)) (w : T → H)
    (hw : ∀ τ, ‖(w τ : P)‖ ≤ 1) (hdet : 1 ≤ ‖(Matrix.of fun σ τ => e σ (w τ)).det‖) :
    LinearIndependent E w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc τ
  have := norm_coeff_le_norm_sum_of_one_le_norm_det e w hw hdet c τ
  rw [hc] at this
  simpa using this

theorem det_entrywise_pow_char {T : Type*} [Fintype T] [DecidableEq T] (p : ℕ) [Fact p.Prime] [CharP P p]
    (M : Matrix T T P) : (Matrix.of fun σ τ => M σ τ ^ p).det = M.det ^ p := by
  have := RingHom.map_det (frobenius P p) M
  rw [frobenius_def] at this
  rw [this]; rfl

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end NormDetMinor

section DetMonomialSeparated

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

variable (P) in
def closedUnitBallSubring : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem exists_one_le_norm_det_monomial_of_separated {T : Type*} [Fintype T] [DecidableEq T] {N : ℕ} (y : T → Fin N → P)
    (hy : ∀ σ i, ‖y σ i‖ ≤ 1) (hsep : ∀ σ τ, σ ≠ τ → ∃ m, 1 ≤ ‖y σ m - y τ m‖) :
    ∃ r : T → (Fin N →₀ ℕ), 1 ≤ ‖(Matrix.of fun σ τ => ∏ i, y σ i ^ (r τ) i).det‖ := by
  classical
  choose m hm using hsep
  let O := closedUnitBallSubring P
  have hinv : ∀ σ τ (h : σ ≠ τ), ‖(y τ (m σ τ h) - y σ (m σ τ h))⁻¹‖ ≤ 1 := by
    intro σ τ h
    rw [norm_inv, norm_sub_rev]
    exact inv_le_one_of_one_le₀ (hm σ τ h)
  let fac : T → T → MvPolynomial (Fin N) O := fun σ τ =>
    if h : σ = τ then 1 else
      (MvPolynomial.X (m σ τ h) - MvPolynomial.C (⟨y σ (m σ τ h), hy _ _⟩ : O)) *
        MvPolynomial.C (⟨(y τ (m σ τ h) - y σ (m σ τ h))⁻¹, hinv σ τ h⟩ : O)
  let Q : T → MvPolynomial (Fin N) O := fun τ => ∏ σ, fac σ τ
  have hQ : ∀ σ τ, MvPolynomial.eval₂ O.subtype (y σ) (Q τ) = if σ = τ then 1 else 0 := by
    intro σ τ
    simp only [Q, MvPolynomial.eval₂_prod]
    have hfac : ∀ σ', MvPolynomial.eval₂ O.subtype (y σ) (fac σ' τ) =
        if h : σ' = τ then 1 else
          (y σ (m σ' τ h) - y σ' (m σ' τ h)) * (y τ (m σ' τ h) - y σ' (m σ' τ h))⁻¹ := by
      intro σ'
      simp only [fac]
      split_ifs with h
      · simp
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_C]
    simp only [hfac]
    split_ifs with hst
    · subst hst
      apply Finset.prod_eq_one
      intro σ' _
      split_ifs with h
      · rfl
      · apply mul_inv_cancel₀
        intro h0
        have := hm σ' σ h
        rw [norm_sub_rev, h0, norm_zero] at this
        linarith
    · apply Finset.prod_eq_zero (Finset.mem_univ σ)
      rw [dif_neg hst, sub_self, zero_mul]
  let s : Finset (Fin N →₀ ℕ) := Finset.univ.biUnion fun τ => (Q τ).support
  let A : Matrix T s P := fun σ a => ∏ i, y σ i ^ (a : Fin N →₀ ℕ) i
  let B : Matrix s T P := fun a τ => ((AddMonoidAlgebra.coeff (Q τ) (a : Fin N →₀ ℕ) : O) : P)
  have hB : ∀ a τ, ‖B a τ‖ ≤ 1 := fun a τ => (AddMonoidAlgebra.coeff (Q τ) (a : Fin N →₀ ℕ)).2
  have hAB : A * B = 1 := by
    ext σ τ
    rw [Matrix.mul_apply, Matrix.one_apply, ← hQ σ τ, MvPolynomial.eval₂_eq']
    change ∑ a : s, (fun a : Fin N →₀ ℕ =>
      (∏ i, y σ i ^ a i) * ((AddMonoidAlgebra.coeff (Q τ) a : O) : P)) a = _
    rw [Finset.sum_coe_sort s (fun a : Fin N →₀ ℕ =>
      (∏ i, y σ i ^ a i) * ((AddMonoidAlgebra.coeff (Q τ) a : O) : P))]
    have hsub : (Q τ).support ⊆ s := fun a ha =>
      Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, ha⟩
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro a _ ha
      rw [MvPolynomial.notMem_support_iff] at ha
      simp [ha]
  obtain ⟨r, hr⟩ := exists_one_le_norm_det_minor_of_mul_eq_one A B hB hAB
  exact ⟨fun τ => (r τ : Fin N →₀ ℕ), hr⟩

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end DetMonomialSeparated

section OrthoPBasisSeparableAdjoin

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

theorem sum_algebraMap_mul_sum_smul_pow (p : ℕ) [Fact p.Prime] {E H : Type*} [Field E] [Field H] [CharP H p]
    [Algebra E H] {T ι : Type*} [Fintype T] [Fintype ι] (mon : ι → E) (b : T → ι → E)
    (w : T → H) :
    ∑ I, algebraMap E H (mon I) * (∑ τ, b τ I • w τ) ^ p =
      ∑ τ, (∑ I, mon I * b τ I ^ p) • w τ ^ p := by
  simp_rw [sum_pow_char (p := p), smul_pow, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun I _ => ?_
  simp only [Algebra.smul_def, map_mul, map_pow]
  ring

theorem isOrthonormalPBasis_algebraMap_of_basis_pow (p : ℕ) [Fact p.Prime] {E P : Type*} [NormedField E] [NormedField P]
    [IsUltrametricDist P] [NormedAlgebra E P] {H : IntermediateField E P} [CharP H p]
    {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] (w wp : T → H)
    (bw : Module.Basis T E H) (hbw : ⇑bw = w) (bp : Module.Basis T E H) (hbp : ⇑bp = wp)
    (hwp : ∀ τ, wp τ = w τ ^ p) (hw : ∀ τ, ‖(w τ : P)‖ ≤ 1)
    (hlow : ∀ c : T → E, ∀ τ, ‖c τ‖ ≤ ‖((∑ τ', c τ' • wp τ' : H) : P)‖)
    {j : ℕ} (u : Fin j → E) (hu : IsOrthonormalPBasis p u) : IsOrthonormalPBasis p (fun m => algebraMap E H (u m)) := by
  have hwp' : wp = fun τ => w τ ^ p := funext hwp
  subst hwp'
  obtain ⟨hu1, hu2⟩ := hu
  have e1 : ∀ I : Fin j → Fin p, ∏ m, (algebraMap E H (u m)) ^ (I m : ℕ) =
      algebraMap E H (∏ m, u m ^ (I m : ℕ)) := by
    intro I; simp [map_prod, map_pow]
  refine ⟨?_, ?_⟩
  · intro x
    have hx := bp.sum_repr x
    choose b hb using fun τ => hu1 (bp.repr x τ)
    refine ⟨fun I => ∑ τ, b τ I • w τ, ?_⟩
    have hid := sum_algebraMap_mul_sum_smul_pow p (fun I => ∏ m, u m ^ (I m : ℕ)) b w
    simp_rw [e1]
    rw [hid]
    conv_lhs => rw [← hx]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← hb τ, hbp]
  · intro a J
    refine ⟨?_, fun m => ?_⟩
    · obtain ⟨b, ha⟩ : ∃ b : T → (Fin j → Fin p) → E, ∀ I, a I = ∑ τ, b τ I • w τ := by
        refine ⟨fun τ I => bw.repr (a I) τ, fun I => ?_⟩
        have := bw.sum_repr (a I)
        rw [hbw] at this
        exact this.symm
      obtain ⟨C, hCd⟩ : ∃ C : T → E, ∀ τ, C τ = ∑ I, (∏ m, u m ^ (I m : ℕ)) * b τ I ^ p :=
        ⟨_, fun _ => rfl⟩
      have hS : ∑ I, (∏ m, (algebraMap E H (u m)) ^ (I m : ℕ)) * a I ^ p =
          ∑ τ, C τ • w τ ^ p := by
        have hid := sum_algebraMap_mul_sum_smul_pow p (fun I => ∏ m, u m ^ (I m : ℕ)) b w
        simp_rw [e1, ha, hCd]
        exact hid
      rw [hS]
      have hC : ∀ τ, ‖b τ J‖ ^ p ≤ ‖((∑ τ', C τ' • w τ' ^ p : H) : P)‖ := fun τ =>
        ((hu2 (b τ) J).1).trans ((hCd τ) ▸ hlow C τ)
      obtain ⟨τ0, -, hτ0⟩ :=
        Finset.exists_max_image Finset.univ (fun τ => ‖b τ J‖) Finset.univ_nonempty
      have haJ : ‖((a J : H) : P)‖ ≤ ‖b τ0 J‖ := by
        rw [ha J, IntermediateField.coe_sum]
        apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        intro τ _
        rw [IntermediateField.coe_smul, norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw τ)).trans
          (hτ0 τ (Finset.mem_univ _))
      exact (pow_le_pow_left₀ (norm_nonneg _) haJ p).trans (hC τ0)
    · show ‖((algebraMap E H (u m) : H) : P)‖ ≤ 1
      have : ((algebraMap E H (u m) : H) : P) = algebraMap E P (u m) := rfl
      rw [this, norm_algebraMap']
      exact (hu2 (fun _ => 0) J).2 m

theorem orthoPBasisPreservedBySeparableAdjoin (p : ℕ) [hp : Fact p.Prime] : OrthoPBasisPreservedBySeparableAdjoin p := by
  intro E P _ _ _ _ _ _ _ _ j N u z hu hz hfix
  classical
  set H := IntermediateField.adjoin E (Set.range z) with hHdef
  have hzint : ∀ m, IsIntegral E (z m) := fun m => (hz m).1.isIntegral
  haveI : FiniteDimensional E H :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨m, rfl⟩; exact hzint m)
  haveI : Algebra.IsSeparable E H :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable E P).2 (by
      rintro _ ⟨m, rfl⟩; exact (hz m).1)
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap E P).injective p
  haveI : CharP H p := charP_of_injective_algebraMap (algebraMap E H).injective p
  let T := H →ₐ[E] P
  have hcard : Fintype.card T = Module.finrank E H :=
    AlgHom.card_of_splits E H P (fun x => IsAlgClosed.splits _)
  let zH : Fin N → H := fun m => ⟨z m, IntermediateField.subset_adjoin E _ ⟨m, rfl⟩⟩
  have hint : ∀ x : H, IsIntegral E x := fun x => Algebra.IsIntegral.isIntegral x
  let y : T → Fin N → P := fun σ i => σ (zH i)
  have hy : ∀ σ i, ‖y σ i‖ ≤ 1 := by
    intro σ i; simp only [y]; rw [norm_algHom_apply_of_isIntegral _ _ (hint _)]; exact (hz i).2
  have hsep : ∀ σ τ : T, σ ≠ τ → ∃ m, 1 ≤ ‖y σ m - y τ m‖ := by
    intro σ τ hst
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    obtain ⟨gσ, hgσ⟩ := exists_algEquiv_restrict_eq H σ
    obtain ⟨gτ, hgτ⟩ := exists_algEquiv_restrict_eq H τ
    let g : P ≃ₐ[E] P := gτ.trans gσ.symm
    have hg : ∀ m, ‖g (z m) - z m‖ < 1 := by
      intro m
      have h1 : g (z m) - z m = gσ.symm (τ (zH m) - σ (zH m)) := by
        rw [map_sub]
        have e1 : g (z m) = gσ.symm (τ (zH m)) := by
          simp only [g, AlgEquiv.trans_apply]; rw [← hgτ (zH m)]
        have e2 : gσ.symm (σ (zH m)) = z m := by
          rw [← hgσ (zH m)]; simp [zH]
        rw [e1, e2]
      rw [h1, norm_algEquiv_apply_of_isIntegral]
      · rw [norm_sub_rev]; exact hcon m
      · exact ((hint _).map τ).sub ((hint _).map σ)
    have hfx := hfix g hg
    apply hst
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨m, rfl⟩
    have h2 := hfx m
    simp only [g, AlgEquiv.trans_apply] at h2
    have h3 : gτ (z m) = gσ (z m) := by
      have := congrArg gσ h2; simpa using this
    have h4 := hgτ (zH m)
    have h5 := hgσ (zH m)
    simp only [zH] at h4 h5
    rw [← h4, ← h5, h3]
  obtain ⟨r, hr⟩ := exists_one_le_norm_det_monomial_of_separated y hy hsep
  let w : T → H := fun τ => ∏ i, zH i ^ (r τ) i
  have hσw : ∀ σ τ, σ (w τ) = ∏ i, y σ i ^ (r τ) i := by
    intro σ τ; simp [w, y, map_prod, map_pow]
  have hw : ∀ τ, ‖(w τ : P)‖ ≤ 1 := by
    intro τ
    simp only [w, IntermediateField.coe_prod, IntermediateField.coe_pow]
    exact norm_prod_le_one _ _ fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i).2
  have hdet : 1 ≤ ‖(Matrix.of fun σ τ => (σ : T) (w τ)).det‖ := by
    simp only [hσw]; exact hr
  let wp : T → H := fun τ => w τ ^ p
  have hwp : ∀ τ, ‖(wp τ : P)‖ ≤ 1 := by
    intro τ; simp only [wp, IntermediateField.coe_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hw τ)
  have hdetp : 1 ≤ ‖(Matrix.of fun σ τ => (σ : T) (wp τ)).det‖ := by
    have : (Matrix.of fun σ τ => (σ : T) (wp τ)) =
        Matrix.of fun σ τ => (Matrix.of fun σ τ => (σ : T) (w τ)) σ τ ^ p := by
      ext σ τ; simp [wp]
    rw [this, det_entrywise_pow_char, norm_pow]
    exact one_le_pow₀ hdet
  have hli : LinearIndependent E w := linearIndependent_of_one_le_norm_det (fun σ => σ) w hw hdet
  have hlip : LinearIndependent E wp := linearIndependent_of_one_le_norm_det (fun σ => σ) wp hwp hdetp
  haveI : Nonempty T := ⟨H.val⟩
  let bw := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let bp := basisOfLinearIndependentOfCardEqFinrank hlip hcard
  exact isOrthonormalPBasis_algebraMap_of_basis_pow p w wp bw (by simp [bw]) bp (by simp [bp]) (fun τ => rfl) hw
    (fun c τ => norm_coeff_le_norm_sum_of_one_le_norm_det (fun σ => σ) wp hwp hdetp c τ) u hu

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end OrthoPBasisSeparableAdjoin

end OrthoPBasisSeparableAdjoin

section FiniteSeparableCommonZeros

section CoeffBoundFiniteDimensional

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

theorem exists_one_le_coeff_bound {E : Type*} [NormedField E] {j : ℕ} (f : Fin j → MvPowerSeries (Fin j) E)
    (hf : ∀ i, IsRestricted (f i)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i I, ‖coeff I (f i)‖ ≤ M := by
  classical
  let S : Fin j → Finset (Fin j →₀ ℕ) := fun i => (hf i 1 one_pos).toFinset
  have hnn : 0 ≤ ∑ i, ∑ I ∈ S i, ‖coeff I (f i)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ i, ∑ I ∈ S i, ‖coeff I (f i)‖, ?_, fun i I => ?_⟩
  · linarith
  · by_cases h : I ∈ S i
    · have h1 : ‖coeff I (f i)‖ ≤ ∑ I ∈ S i, ‖coeff I (f i)‖ :=
        Finset.single_le_sum (f := fun I => ‖coeff I (f i)‖) (fun _ _ => norm_nonneg _) h
      have h2 : ∑ I ∈ S i, ‖coeff I (f i)‖ ≤ ∑ i, ∑ I ∈ S i, ‖coeff I (f i)‖ :=
        Finset.single_le_sum (f := fun i => ∑ I ∈ S i, ‖coeff I (f i)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    · have : ‖coeff I (f i)‖ < 1 := by
        by_contra hh
        exact h ((Set.Finite.mem_toFinset _).2 (not_lt.1 hh))
      linarith

theorem formalPartialDeriv_sub {R : Type*} [CommRing R] {j : ℕ} (m : Fin j) (F G : MvPowerSeries (Fin j) R) :
    formalPartialDeriv m (F - G) = formalPartialDeriv m F - formalPartialDeriv m G := by
  ext I; simp only [coeff_formalPartialDeriv, map_sub, mul_sub]

theorem isClosed_of_finiteDimensional {E P : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P] (K : IntermediateField E P)
    [FiniteDimensional E K] : IsClosed (K : Set P) := by
  by_cases hE : ∀ e : E, e ≠ 0 → ‖e‖ = 1
  · apply isClosed_of_closure_subset
    intro y hy
    have hK1 : ∀ x ∈ K, x ≠ 0 → ‖x‖ = 1 := fun x hx h0 =>
      norm_eq_one_of_isIntegral_of_forall_norm_eq_one hE ((Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : K)).map K.val) h0
    obtain ⟨x1, hx1, hd1⟩ := Metric.mem_closure_iff.1 hy 1 one_pos
    by_contra hyK
    have hpos : 0 < dist y x1 := dist_pos.2 fun h => hyK (h ▸ hx1)
    obtain ⟨x2, hx2, hd2⟩ := Metric.mem_closure_iff.1 hy _ hpos
    have h12 : ‖x1 - x2‖ < 1 := by
      have e : x1 - x2 = (x1 - y) + (y - x2) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [← dist_eq_norm, dist_comm]; exact hd1
      · rw [← dist_eq_norm]; exact hd2.trans hd1
    have heq : x1 = x2 := by
      by_contra hne
      have := hK1 _ (K.sub_mem hx1 hx2) (sub_ne_zero.2 hne)
      linarith
    rw [← heq] at hd2
    exact lt_irrefl _ hd2
  · push_neg at hE
    obtain ⟨e, he0, he1⟩ := hE
    letI : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne ⟨e, he0, he1⟩
    haveI : FiniteDimensional E K.toSubalgebra.toSubmodule := by
      change FiniteDimensional E K; infer_instance
    exact Submodule.isClosed_of_finiteDimensional K.toSubalgebra.toSubmodule

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end CoeffBoundFiniteDimensional

section FiniteSeparableCommonZeros

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

universe u

theorem finiteSeparableCommonZeros : FiniteSeparableCommonZeros.{u} := by
  intro E P _ _ _ _ _ _ _ j f c hc hf hJ
  classical
  set fP : Fin j → MvPowerSeries (Fin j) P := fun i => MvPowerSeries.map (algebraMap E P) (f i)
    with hfP
  obtain ⟨M, hM1, hMb⟩ := exists_one_le_coeff_bound f hf
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hNf : NewtonHypotheses fP M c :=
    { restr := fun i => isRestricted_map (hf i)
      M1 := hM1
      bd := fun i I => by simp only [fP]; rw [norm_coeff_map_algebraMap]; exact hMb i I
      c0 := hc
      jac := fun a ha => by
        have := hJ a ha
        convert this using 3
        ext i m
        simp only [jacobianMatrixAt, fP, Matrix.of_apply, formalPartialDeriv_map] }
  have hcM : c ≤ M ^ j := by
    have h0 : ∀ m : Fin j, ‖(0 : Fin j → P) m‖ ≤ 1 := fun m => by simp
    have := norm_det_le_pow (jacobianMatrixAt fP 0) hM1 (hNf.norm_jacobianMatrixAt_le 0 h0)
    rw [Fintype.card_fin] at this
    exact (hNf.jac 0 h0).trans this
  set L := M ^ j / c with hL
  set ε := c ^ 2 / (4 * M ^ (2 * j + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hMj : 0 < M ^ j := pow_pos hM0 j
  have hLε : L * ε = c / (4 * M ^ (j + 1)) := by
    rw [hL, hεdef]; field_simp; ring
  have hq : M * L ^ 2 * ε = 1 / 4 := by
    rw [hL, hεdef]; field_simp; ring
  have hLε1 : L * ε ≤ 1 := by
    rw [hLε, div_le_one (by positivity)]
    have : M ^ j ≤ M ^ (j + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ j)
    nlinarith
  have hεM : ε * M ^ j < c := by
    have e : ε * M ^ j = c * (c / M ^ j) / (4 * M) := by
      rw [hεdef]; field_simp; ring
    rw [e, div_lt_iff₀ (by positivity)]
    have : c / M ^ j ≤ 1 := (div_le_one hMj).2 hcM
    nlinarith
  choose g hg using fun i => exists_mvPolynomial_coeff_approx (f i) (hf i) hε
  set gP : Fin j → MvPowerSeries (Fin j) P :=
    fun i => MvPowerSeries.map (algebraMap E P) ((g i : MvPowerSeries (Fin j) E)) with hgP
  have hcg : ∀ i I, ‖coeff I (gP i)‖ ≤ ‖coeff I (f i)‖ := by
    intro i I; simp only [gP]; rw [norm_coeff_map_algebraMap, MvPolynomial.coeff_coe]; exact (hg i I).1
  have hgR : ∀ i, IsRestricted (gP i) := by
    intro i ε' hε'
    refine (hf i ε' hε').subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    exact hI.trans (hcg i I)
  have hdiff : ∀ i I, ‖coeff I (gP i - fP i)‖ ≤ ε := by
    intro i I
    simp only [gP, fP, map_sub, coeff_map, MvPolynomial.coeff_coe]
    rw [← map_sub, norm_algebraMap', norm_sub_rev]; exact (hg i I).2.le
  have hvdiff : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → ∀ i,
      ‖evalTsum a (gP i) - evalTsum a (fP i)‖ ≤ ε := by
    intro a ha i
    rw [← evalTsum_sub (hgR i) (hNf.restr i) a ha]
    exact norm_evalTsum_le hε.le (hdiff i) a ha
  have hjdiff : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → ∀ i m,
      ‖jacobianMatrixAt gP a i m - jacobianMatrixAt fP a i m‖ ≤ ε := by
    intro a ha i m
    simp only [jacobianMatrixAt, Matrix.of_apply]
    rw [← evalTsum_sub (isRestricted_formalPartialDeriv (hgR i) m) (isRestricted_formalPartialDeriv (hNf.restr i) m) a ha, ← formalPartialDeriv_sub]
    exact norm_evalTsum_le hε.le (fun I => (norm_coeff_formalPartialDeriv_le m _ I).trans (hdiff i _)) a ha
  have hjg : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → ∀ i m, ‖jacobianMatrixAt gP a i m‖ ≤ M := by
    intro a ha i m
    exact norm_evalTsum_le hM0.le
      (fun I => (norm_coeff_formalPartialDeriv_le m _ I).trans ((hcg i _).trans (hMb i _))) a ha
  have hNg : NewtonHypotheses gP M c :=
    { restr := hgR
      M1 := hM1
      bd := fun i I => (hcg i I).trans (hMb i I)
      c0 := hc
      jac := fun a ha => by
        have h1 := hNf.jac a ha
        have h2 := norm_det_sub_le (jacobianMatrixAt gP a) (jacobianMatrixAt fP a) hM1 hε.le (hjg a ha)
          (hNf.norm_jacobianMatrixAt_le a ha) (hjdiff a ha)
        rw [Fintype.card_fin] at h2
        have h3 : ‖(jacobianMatrixAt fP a).det‖ ≤ max ‖(jacobianMatrixAt gP a).det‖ ‖(jacobianMatrixAt fP a).det - (jacobianMatrixAt gP a).det‖ := by
          have e : (jacobianMatrixAt fP a).det = (jacobianMatrixAt gP a).det + ((jacobianMatrixAt fP a).det - (jacobianMatrixAt gP a).det) := by ring
          conv_lhs => rw [e]
          exact IsUltrametricDist.norm_add_le_max _ _
        rw [norm_sub_rev] at h3
        rcases le_max_iff.1 h3 with h4 | h4
        · exact h1.trans h4
        · linarith }
  have hval_g : ∀ a i, evalTsum a (gP i) = MvPolynomial.aeval a (g i) := fun a i => evalTsum_map_coe_eq_aeval _ _
  have hjac_g : ∀ a, jacobianMatrixAt gP a = Matrix.of fun i m => MvPolynomial.aeval a
      (MvPolynomial.pderiv m (g i)) := by
    intro a; ext i m
    simp only [jacobianMatrixAt, Matrix.of_apply, gP, formalPartialDeriv_map, formalPartialDeriv_coe, evalTsum_map_coe_eq_aeval]
  obtain ⟨hZgfin, hZgsep⟩ := setOf_smooth_zeros_finite_and_isSeparable g (P := P)
  have hML : 0 ≤ M * L := by positivity
  have uniq : ∀ a b : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → (∀ m, ‖b m‖ ≤ 1) →
      (∀ i, evalTsum a (fP i) = 0) → (∀ i, evalTsum b (fP i) = 0) →
      (∀ m, ‖b m - a m‖ ≤ L * ε) → a = b := by
    intro a b ha hb hza hzb hab
    refine hNf.eq_of_valueVectorAt_eq_zero a b ha hb (funext hza) (funext hzb) fun m => ?_
    calc ‖b m - a m‖ * (M * L) ≤ L * ε * (M * L) := mul_le_mul_of_nonneg_right (hab m) hML
      _ = M * L ^ 2 * ε := by ring
      _ < 1 := by rw [hq]; norm_num
  have hsub : ∀ (x y z : P) (r : ℝ), ‖x - y‖ ≤ r → ‖y - z‖ ≤ r → ‖x - z‖ ≤ r := by
    intro x y z r h1 h2
    have e : x - z = (x - y) + (y - z) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have partner : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → (∀ i, evalTsum a (fP i) = 0) →
      ∃ a' : Fin j → P, (∀ m, ‖a' m‖ ≤ 1) ∧ valueVectorAt gP a' = 0 ∧ ∀ m, ‖a' m - a m‖ ≤ L * ε := by
    intro a ha hz
    obtain ⟨b, hb1, -, hb0, hbd⟩ := hNg.exists_valueVectorAt_eq_zero_near ⊤ (by simp) (fun _ _ => trivial) a ha
      (fun _ => trivial) hε.le (fun i => by have := hvdiff a ha i; rwa [hz i, sub_zero] at this)
      hLε1 (by rw [hq]; norm_num)
    exact ⟨b, hb1, hb0, hbd⟩
  have inZg : ∀ a' : Fin j → P, (∀ m, ‖a' m‖ ≤ 1) → valueVectorAt gP a' = 0 →
      (∀ i, MvPolynomial.aeval a' (g i) = 0) ∧
        (Matrix.of fun i m => MvPolynomial.aeval a' (MvPolynomial.pderiv m (g i))).det ≠ 0 := by
    intro a' ha' hv
    refine ⟨fun i => ?_, ?_⟩
    · rw [← hval_g]; exact congrFun hv i
    · rw [← hjac_g]; intro h0
      have := hNg.jac a' ha'; rw [h0, norm_zero] at this; linarith
  refine ⟨?_, ?_⟩
  · let Zf := {a : Fin j → P | (∀ m, ‖a m‖ ≤ 1) ∧
      ∀ i, evalTsum a (MvPowerSeries.map (algebraMap E P) (f i)) = 0}
    let Zg := {a : Fin j → P | (∀ i, MvPolynomial.aeval a (g i) = 0) ∧
      (Matrix.of fun i m => MvPolynomial.aeval a (MvPolynomial.pderiv m (g i))).det ≠ 0}
    have hp : ∀ a : Zf, ∃ a' : Zg, ∀ m, ‖(a' : Fin j → P) m - (a : Fin j → P) m‖ ≤ L * ε := by
      intro a
      obtain ⟨a', h1, h2, h3⟩ := partner a.1 a.2.1 a.2.2
      exact ⟨⟨a', inZg a' h1 h2⟩, h3⟩
    choose Φ hΦ using hp
    have hinj : Function.Injective Φ := by
      intro a b hab
      apply Subtype.ext
      apply uniq a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2
      intro m
      have h1 := hΦ a m
      have h2 := hΦ b m
      rw [hab] at h1
      exact hsub _ _ _ _ (by rw [norm_sub_rev]; exact h2) h1
    haveI : Finite Zg := hZgfin.to_subtype
    haveI : Finite Zf := Finite.of_injective Φ hinj
    exact Set.toFinite Zf
  · intro a ha hz m
    obtain ⟨a', h1, h2, h3⟩ := partner a ha hz
    have hZ := inZg a' h1 h2
    have hsep' := hZgsep a' hZ.1 hZ.2
    let K := IntermediateField.adjoin E (Set.range a')
    haveI : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨k, rfl⟩; exact (hsep' k).isIntegral)
    haveI : Algebra.IsSeparable E K :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable E P).2 (by
        rintro _ ⟨k, rfl⟩; exact hsep' k)
    have hKc : IsClosed (K.toSubfield : Set P) := isClosed_of_finiteDimensional K
    have hFS : ∀ i I, coeff I (fP i) ∈ K.toSubfield := by
      intro i I; simp only [fP, coeff_map]; exact K.algebraMap_mem _
    have ha'S : ∀ k, a' k ∈ K.toSubfield := fun k =>
      IntermediateField.subset_adjoin E _ ⟨k, rfl⟩
    have hv' : ∀ i, ‖valueVectorAt fP a' i‖ ≤ ε := by
      intro i
      have := hvdiff a' h1 i
      rw [hval_g, hZ.1 i, zero_sub, norm_neg] at this
      exact this
    obtain ⟨b, hb1, hbS, hb0, hbd⟩ := hNf.exists_valueVectorAt_eq_zero_near K.toSubfield hKc hFS a' h1 ha'S hε.le hv'
      hLε1 (by rw [hq]; norm_num)
    have hab : a = b := uniq a b ha hb1 hz (fun i => congrFun hb0 i) fun k =>
      hsub _ _ _ _ (hbd k) (h3 k)
    have hbm : b m ∈ K := hbS m
    have hmem : a m ∈ K := by rw [congrFun hab m]; exact hbm
    have := Algebra.IsSeparable.isSeparable E (⟨a m, hmem⟩ : K)
    have e : a m = algebraMap K P ⟨a m, hmem⟩ := rfl
    rw [e, IsSeparable, minpoly.algebraMap_eq (algebraMap K P).injective]
    exact this

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end FiniteSeparableCommonZeros

end FiniteSeparableCommonZeros

universe u
namespace Desingularization.NonarchimedeanAnalysis

theorem finiteSeparableCommonZeros_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    FiniteSeparableCommonZeros.{u} :=
  SmoothCommonZeros.finiteSeparableCommonZeros

theorem orthoPBasisPreservedBySeparableAdjoin_of_prime {p : ℕ} [Fact p.Prime] : OrthoPBasisPreservedBySeparableAdjoin.{u} p :=
  SmoothCommonZeros.orthoPBasisPreservedBySeparableAdjoin p

end Desingularization.NonarchimedeanAnalysis
