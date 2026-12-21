module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInSubring

@[expose] public section

section LinearSubstitution

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K]

theorem coeff_single_subst {σ τ : Type*} [Fintype σ] (a : σ → MvPowerSeries τ K)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ K) (j : τ) :
    coeff (Finsupp.single j 1) (subst a F) =
      ∑ s, coeff (Finsupp.single s 1) F * coeff (Finsupp.single j 1) (a s) := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [coeff_subst hs]
  have hterm : ∀ e : σ →₀ ℕ, coeff e F • coeff (Finsupp.single j 1) (e.prod fun s n => a s ^ n) ≠ 0 →
      ∃ s, e = Finsupp.single s 1 := by
    intro e he
    have hlow := coeffsVanishBelow_degree_prod_pow a ha e
    by_cases h0 : e = 0
    · subst h0
      exfalso; apply he
      simp [coeff_one]
    have hdeg : e.degree ≤ 1 := by
      by_contra hc
      apply he
      rw [hlow _ (by rw [Finsupp.degree_single]; omega), smul_zero]
    exact exists_eq_single_of_degree_eq_one (by have := (Finsupp.degree_eq_zero_iff e).not.2 h0; omega)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun s => Finsupp.single s 1) ?_]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro e he
    obtain ⟨s, rfl⟩ := hterm e (Function.mem_support.1 he)
    simp

theorem subst_sum_smul {σ τ ι : Type*} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (s : Finset ι)
    (r : ι → K) (G : ι → MvPowerSeries σ K) :
    subst a (∑ i ∈ s, r i • G i) = ∑ i ∈ s, r i • subst a (G i) := by
  rw [← coe_substAlgHom (R := K) ha, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem sum_smul_sum_smul_eq_mul {σ τ : Type*} [Fintype σ] (A B : Matrix σ σ K) (V : σ → MvPowerSeries τ K) (i : σ) :
    ∑ l, A i l • ∑ n, B l n • V n = ∑ n, (A * B) i n • V n := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem sum_one_smul_eq {σ τ : Type*} [Fintype σ] [DecidableEq σ] (V : σ → MvPowerSeries τ K) (i : σ) :
    ∑ n, (1 : Matrix σ σ K) i n • V n = V i := by
  simp [Matrix.one_apply, ite_smul]

theorem smul_mem_coeffsInSubring (R : Subring K) {σ : Type*} {r : K} (hr : r ∈ R) {F : MvPowerSeries σ K}
    (hF : F ∈ coeffsInSubring R σ) : r • F ∈ coeffsInSubring R σ := by
  intro d
  rw [coeff_smul]
  exact R.mul_mem hr (hF d)

theorem sum_smul_mem_coeffsInSubring (R : Subring K) {σ ι : Type*} (s : Finset ι) (r : ι → K) (G : ι → MvPowerSeries σ K)
    (hr : ∀ i, r i ∈ R) (hG : ∀ i, G i ∈ coeffsInSubring R σ) : ∑ i ∈ s, r i • G i ∈ coeffsInSubring R σ :=
  Subring.sum_mem _ fun i _ => smul_mem_coeffsInSubring R (hr i) (hG i)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end LinearSubstitution

section SubstitutionInverse

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K]

theorem exists_matrix_inverse_mem_of_det_inv_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Subring K) (M : Matrix σ σ K)
    (hM : ∀ i j, M i j ∈ R) (hdet : M.det ∈ R ∧ M.det ≠ 0 ∧ M.det⁻¹ ∈ R) :
    ∃ P : Matrix σ σ K, (∀ i j, P i j ∈ R) ∧ P * M = 1 ∧ M * P = 1 := by
  let MR : Matrix σ σ R := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hmap : MR.map R.subtype = M := by ext i j; rfl
  have hdetR : R.subtype MR.det = M.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det hmap
  have hunit : IsUnit MR.det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨M.det⁻¹, hdet.2.2⟩, ?_⟩
    apply Subtype.ext
    show R.subtype MR.det * M.det⁻¹ = 1
    rw [hdetR, mul_inv_cancel₀ hdet.2.1]
  refine ⟨MR⁻¹.map R.subtype, fun i j => (MR⁻¹ i j).2, ?_, ?_⟩
  · rw [← hmap, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hunit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hunit,
      Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_leftInverse_subst_of_det_inv_mem {σ σ' : Type*} [Fintype σ] [DecidableEq σ] [Finite σ'] (R : Subring K)
    (c : σ → MvPowerSeries σ' K) (a : σ → σ') (hc : ∀ i, c i ∈ coeffsInSubring R σ')
    (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hdet : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det ∈ R ∧
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det ≠ 0 ∧
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det⁻¹ ∈ R) :
    ∃ c' : σ' → MvPowerSeries σ K, (∀ j, c' j ∈ coeffsInSubring R σ) ∧ (∀ j, constantCoeff (c' j) = 0) ∧
      ∀ F, subst c' (subst c F) = F := by
  classical
  have : Fintype σ' := Fintype.ofFinite σ'
  set M : Matrix σ σ K := Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i) with hMdef
  have ha : Function.Injective a := by
    intro l l' hll'
    by_contra hne
    apply hdet.2.1
    exact Matrix.det_zero_of_column_eq hne fun i => by simp [M, hll']
  obtain ⟨P, hPR, hPM, hMP⟩ := exists_matrix_inverse_mem_of_det_inv_mem R M (fun i l => (hc i) _) hdet
  let ρ : σ' → MvPowerSeries σ K := fun j => ∑ l, if a l = j then X l else 0
  have hρ0 : ∀ j, constantCoeff (ρ j) = 0 := fun j => by simp [ρ, apply_ite]
  have hρR : ∀ j, ρ j ∈ coeffsInSubring R σ := fun j =>
    Subring.sum_mem _ fun l _ => by split_ifs; exacts [X_mem_coeffsInSubring R l, Subring.zero_mem _]
  have hρ1 : ∀ j m, coeff (Finsupp.single m 1) (ρ j) = if a m = j then 1 else 0 := by
    intro j m
    simp only [ρ, map_sum]
    rw [Finset.sum_eq_single m]
    · split_ifs <;> simp [coeff_X]
    · intro l _ hlm
      split_ifs
      · rw [coeff_X, if_neg]; intro h; exact hlm (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
    · simp
  have hρs : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  let g : σ → MvPowerSeries σ K := fun i => subst ρ (c i)
  have hgR : ∀ i, g i ∈ coeffsInSubring R σ := fun i => subst_mem_coeffsInSubring R hρs hρR (hc i)
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i => constantCoeff_subst_eq_zero hρs hρ0 (hc0 i)
  have hg1 : ∀ i m, coeff (Finsupp.single m 1) (g i) = M i m := by
    intro i m
    simp only [g]
    rw [coeff_single_subst ρ hρ0]
    simp only [hρ1, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [M]
  let h : σ → MvPowerSeries σ K := fun i => ∑ l, P i l • g l
  have hhR : ∀ i, h i ∈ coeffsInSubring R σ := fun i => sum_smul_mem_coeffsInSubring R _ _ _ (hPR i) hgR
  have hh : ∀ i, CoeffsVanishBelow 2 (h i - X i) := by
    intro i d hd
    rcases Nat.lt_or_ge d.degree 1 with h0 | h1
    · have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst this
      rw [map_sub, show coeff 0 (X i : MvPowerSeries σ K) = 0 by simp, sub_zero]
      simp only [h, map_sum, coeff_smul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [coeff_zero_eq_constantCoeff_apply, hg0, mul_zero]
    · obtain ⟨m, rfl⟩ := exists_eq_single_of_degree_eq_one (show d.degree = 1 by omega)
      simp only [h, map_sub, map_sum, coeff_smul, hg1, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
      rw [← Matrix.mul_apply, hPM, Matrix.one_apply]
      rcases eq_or_ne i m with rfl | hne
      · simp
      · simp [hne, hne.symm]
  obtain ⟨e, heR, he0, he⟩ := exists_subst_eq_X_of_coeffsVanishBelow_two_sub_X R h hh hhR
  have hes : HasSubst e := hasSubst_of_constantCoeff_zero he0
  let lin : σ → MvPowerSeries σ K := fun l => ∑ n, P l n • X n
  have hlin0 : ∀ l, constantCoeff (lin l) = 0 := fun l => by simp [lin]
  have hlinR : ∀ l, lin l ∈ coeffsInSubring R σ := fun l => sum_smul_mem_coeffsInSubring R _ _ _ (hPR l) (X_mem_coeffsInSubring R)
  have hlins : HasSubst lin := hasSubst_of_constantCoeff_zero hlin0
  let d : σ → MvPowerSeries σ K := fun m => subst lin (e m)
  have hdR : ∀ m, d m ∈ coeffsInSubring R σ := fun m => subst_mem_coeffsInSubring R hlins hlinR (heR m)
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m =>
    constantCoeff_subst_eq_zero hlins hlin0 (he0 m)
  have hds : HasSubst d := hasSubst_of_constantCoeff_zero hd0
  have hgh : ∀ i, g i = ∑ l, M i l • h l := fun i => by
    simp only [h]; rw [sum_smul_sum_smul_eq_mul, hMP, sum_one_smul_eq]
  have hdg : ∀ i, subst d (g i) = X i := by
    intro i
    have : subst d (g i) = subst lin (subst e (g i)) := by
      rw [subst_comp_subst_apply hes hlins]
    rw [this, hgh, subst_sum_smul hes]
    simp only [he]
    rw [subst_sum_smul hlins]
    simp only [subst_X hlins, lin]
    rw [sum_smul_sum_smul_eq_mul, hMP, sum_one_smul_eq]
  let c' : σ' → MvPowerSeries σ K := fun j => subst d (ρ j)
  refine ⟨c', fun j => subst_mem_coeffsInSubring R hds hdR (hρR j),
    fun j => constantCoeff_subst_eq_zero hds hd0 (hρ0 j), ?_⟩
  intro F
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc's : HasSubst c' :=
    hasSubst_of_constantCoeff_zero fun j => constantCoeff_subst_eq_zero hds hd0 (hρ0 j)
  rw [subst_comp_subst_apply hcs hc's]
  have : (fun i => subst c' (c i)) = X := by
    funext i
    show subst (fun j => subst d (ρ j)) (c i) = X i
    rw [← subst_comp_subst_apply hρs hds]
    exact hdg i
  rw [this, subst_self]; rfl
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end SubstitutionInverse

section AlgebraicIndependenceOfJacobian

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

theorem algebraicIndependent_of_det_coeff_single_ne_zero {L : Type*} [Field L] {σ σ' : Type*} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ')
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0) :
    AlgebraicIndependent L F := by
  classical
  let c : σ → L := fun i => constantCoeff (F i)
  let F' : σ → MvPowerSeries σ' L := fun i => F i - C (c i)
  have hF'0 : ∀ i, constantCoeff (F' i) = 0 := fun i => by simp [F', c]
  have hlin : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F' i)) =
      Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i) := by
    ext i l; simp [F', coeff_C]
  obtain ⟨c', -, -, hc'⟩ := exists_leftInverse_subst_of_det_inv_mem (⊤ : Subring L) F' a (fun i d => Subring.mem_top _) hF'0
    (by rw [hlin]; exact ⟨Subring.mem_top _, hdet, Subring.mem_top _⟩)
  have hinj' : Function.Injective
      (MvPolynomial.aeval F' : MvPolynomial σ L →ₐ[L] MvPowerSeries σ' L) := by
    intro p q hpq
    have h1 : ∀ p : MvPolynomial σ L,
        subst c' (MvPolynomial.aeval F' p) = (p : MvPowerSeries σ L) :=
      fun p => by rw [← subst_coe, hc']
    have := congrArg (subst c') hpq
    rw [h1, h1] at this
    exact MvPolynomial.coe_injective _ _ this
  let T : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)
  let T' : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c i)
  have hTT : T'.comp T = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [T, T']
  have hcomp : (MvPolynomial.aeval F').comp T = MvPolynomial.aeval F := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [T, F', c, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C]
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_add_cancel]
  unfold AlgebraicIndependent
  intro p q hpq
  have h2 : MvPolynomial.aeval F' (T p) = MvPolynomial.aeval F' (T q) := by
    rw [← AlgHom.comp_apply, hcomp, hpq, ← hcomp, AlgHom.comp_apply]
  have h3 := congrArg T' (hinj' h2)
  rwa [← AlgHom.comp_apply, hTT, ← AlgHom.comp_apply, hTT, AlgHom.id_apply,
    AlgHom.id_apply] at h3
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end AlgebraicIndependenceOfJacobian
