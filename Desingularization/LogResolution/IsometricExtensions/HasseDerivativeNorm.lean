module

public import Desingularization.LogResolution.IsometricExtensions.FrobeniusDecomposition
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section CurryPowerSeries

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [CharP P p]
  [PerfectRing P p]

lemma formalPartialDeriv_eq_aeval_pderiv_frobeniusDecomposition (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i f = MvPolynomial.aeval (fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      (MvPolynomial.pderiv i (frobeniusDecomposition p (N + 1) f)) := by
  classical
  haveI := charP (σ := Fin j) (R := P) p
  conv_lhs => rw [← (isEvalWithPowCoeffs_frobeniusDecomposition (p := p) (N + 1) f).2]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, derivation_aeval_eq_sum_pderiv_add]
  have h0 : mapCoeffsAdd (MvPowerSeries.pderiv (R := P) i).toLinearMap.toAddMonoidHom (frobeniusDecomposition p (N + 1) f) = 0 := by
    refine MvPolynomial.ext _ _ fun K => ?_
    rw [coeff_mapCoeffsAdd, MvPolynomial.coeff_zero, Finsupp.zero_apply]
    obtain ⟨b, hb⟩ := (isEvalWithPowCoeffs_frobeniusDecomposition (p := p) (N + 1) f).1 K
    rw [hb]
    have hz : MvPowerSeries.pderiv (R := P) i (b ^ p ^ (N + 1)) = 0 := by
      rw [Derivation.leibniz_pow, nsmul_eq_mul,
        (CharP.cast_eq_zero_iff (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p _).2 (dvd_pow_self p (Nat.succ_ne_zero N)), zero_mul]
    exact hz
  rw [h0, map_zero, add_zero, Finset.sum_eq_single i]
  · rw [MvPowerSeries.pderiv_X, Pi.single_eq_same, mul_one]
  · intro l _ hl; rw [MvPowerSeries.pderiv_X, Pi.single_eq_of_ne hl, mul_zero]
  · simp

end

theorem eq_of_isTaylorExpansionInCoords {j : ℕ} {P : Type u} [NormedField P] (p : ℕ) [Fact p.Prime] [CharP P p]
    [PerfectRing P p] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hJ : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) ≠ 0)
    (T₁ T₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (h₁ : IsTaylorExpansionInCoords β T₁)
    (h₂ : IsTaylorExpansionInCoords β T₂) : T₁ = T₂ := by
  haveI := charP (σ := Fin j) (R := P) p
  have hu : IsUnit (constantCoeff (T₁.toRingHom (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)).det)) := by
    show IsUnit (constantCoeff (T₁ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)))
    rw [h₁.1]
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hJ)
  have := ringHom_ext_of_isUnit_det_of_map_eq (p := p) (fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) β (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))
    (fun N f => ⟨_, isEvalWithPowCoeffs_frobeniusDecomposition N f⟩)
    (fun N m => ⟨_, isEvalWithPowCoeffs_frobeniusDecomposition (N + 1) (β m), fun i => by
      rw [Matrix.of_apply]; exact formalPartialDeriv_eq_aeval_pderiv_frobeniusDecomposition N (β m) i⟩)
    T₁.toRingHom T₂.toRingHom (fun f => by
      show constantCoeff (T₁ f) = constantCoeff (T₂ f); rw [h₁.1, h₂.1])
    (fun m => by show T₁ (β m) = T₂ (β m); rw [h₁.2, h₂.2]) hu
  exact AlgHom.coe_ringHom_injective this

section
variable {j : ℕ} {P : Type*} [CommRing P]

def curry (b : MvPowerSeries (Fin j ⊕ Fin j) P) : MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) :=
  fun K => fun I => coeff (Finsupp.sumElim I K) b

lemma coeff_coeff_curry (b : MvPowerSeries (Fin j ⊕ Fin j) P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (curry b)) = coeff (Finsupp.sumElim I K) b := rfl

lemma sumElim_eq_zero_iff {I K : Fin j →₀ ℕ} : Finsupp.sumElim I K = 0 ↔ I = 0 ∧ K = 0 := by
  constructor
  · intro h
    constructor
    · ext x; have := congrArg (fun M => M (Sum.inl x)) h; simpa using this
    · ext x; have := congrArg (fun M => M (Sum.inr x)) h; simpa using this
  · rintro ⟨rfl, rfl⟩; simp

lemma coeff_sumElim_mul (a b : MvPowerSeries (Fin j ⊕ Fin j) P) (I K : Fin j →₀ ℕ) :
    coeff (Finsupp.sumElim I K) (a * b) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal I,
      coeff (Finsupp.sumElim y.1 x.1) a * coeff (Finsupp.sumElim y.2 x.2) b := by
  classical
  rw [coeff_mul, ← Finset.sum_product']
  let e := Finsupp.sumFinsuppAddEquivProdFinsupp (α := Fin j) (β := Fin j) (M := ℕ)
  have hl : ∀ M, Finsupp.sumElim (e M).1 (e M).2 = M := fun M => by
    ext (x | x) <;> simp [e, Finsupp.fst_sumFinsuppAddEquivProdFinsupp,
      Finsupp.snd_sumFinsuppAddEquivProdFinsupp]
  refine Finset.sum_nbij' (fun M => (((e M.1).2, (e M.2).2), ((e M.1).1, (e M.2).1)))
    (fun z => (Finsupp.sumElim z.2.1 z.1.1, Finsupp.sumElim z.2.2 z.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hM
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · ext x; have := congrArg (fun M => M (Sum.inr x)) hM
      simpa [e, Finsupp.snd_sumFinsuppAddEquivProdFinsupp] using this
    · ext x; have := congrArg (fun M => M (Sum.inl x)) hM
      simpa [e, Finsupp.fst_sumFinsuppAddEquivProdFinsupp] using this
  · intro z hz
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hz
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    show Finsupp.sumElim z.2.1 z.1.1 + Finsupp.sumElim z.2.2 z.1.2 = _
    rw [← Finsupp.sumElim_add, hz.1, hz.2]
  · intro M _
    simp only [hl]
  · intro z _
    ext x <;> simp [e, Finsupp.fst_sumFinsuppAddEquivProdFinsupp,
      Finsupp.snd_sumFinsuppAddEquivProdFinsupp]
  · intro M _
    simp only [hl]

noncomputable def curryRingHom : MvPowerSeries (Fin j ⊕ Fin j) P →+* MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) where
  toFun := curry
  map_one' := by
    classical
    ext K I
    rw [coeff_coeff_curry, coeff_one, coeff_one]
    by_cases hK : K = 0
    · subst hK; rw [if_pos rfl, coeff_one]
      by_cases hI : I = 0
      · subst hI; simp
      · rw [if_neg (fun h => hI (sumElim_eq_zero_iff.1 h).1), if_neg hI]
    · rw [if_neg (fun h => hK (sumElim_eq_zero_iff.1 h).2), if_neg hK, map_zero]
  map_mul' a b := by
    ext K I
    rw [coeff_coeff_curry, coeff_sumElim_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_mul]; rfl
  map_zero' := by ext K I; simp [coeff_coeff_curry]
  map_add' a b := by ext K I; simp [coeff_coeff_curry]

lemma coeff_coeff_curryRingHom (b : MvPowerSeries (Fin j ⊕ Fin j) P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (curryRingHom b)) = coeff (Finsupp.sumElim I K) b := rfl

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end CurryPowerSeries

section SubstAdd

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [CommRing P]

lemma prod_monomial {τ ι : Type*} (s : Finset ι) (e : ι → τ →₀ ℕ) (c : ι → P) :
    ∏ i ∈ s, (monomial (e i) (c i) : MvPowerSeries τ P) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C_apply]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
      monomial_mul_monomial]

lemma sumElim_eq_sumElim_iff {a b c d : Fin j →₀ ℕ} :
    Finsupp.sumElim a b = Finsupp.sumElim c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · ext x
      have := congrArg (fun M => M (Sum.inl x)) h
      simpa using this
    · ext x
      have := congrArg (fun M => M (Sum.inr x)) h
      simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

lemma X_inl_pow_mul_X_inr_pow_mul_natCast (s : Fin j) (a b c : ℕ) :
    (X (Sum.inl s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ a * X (Sum.inr s) ^ b * (c : MvPowerSeries _ P) =
      monomial (Finsupp.single (Sum.inl s) a + Finsupp.single (Sum.inr s) b) (c : P) := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← map_natCast (C : P →+* MvPowerSeries _ P),
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul, one_mul]

lemma coeff_sumElim_prod_X_add_X_pow (d I K : Fin j →₀ ℕ) :
    coeff (Finsupp.sumElim I K)
        (∏ s, (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ (d s)) =
      if d = I + K then ∏ s, (((I s + K s).choose (K s) : ℕ) : P) else 0 := by
  classical
  simp_rw [add_pow]
  rw [Finset.prod_univ_sum]
  have hF : ∀ κ : Fin j → ℕ, ∏ s, (X (Sum.inl s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ (κ s) *
      X (Sum.inr s) ^ (d s - κ s) * (((d s).choose (κ s) : ℕ) : MvPowerSeries _ P) =
      monomial (Finsupp.sumElim (Finsupp.equivFunOnFinite.symm κ)
        (d - Finsupp.equivFunOnFinite.symm κ)) (∏ s, (((d s).choose (κ s) : ℕ) : P)) := by
    intro κ
    simp_rw [X_inl_pow_mul_X_inr_pow_mul_natCast]
    rw [prod_monomial]
    have hA : (∑ s, (Finsupp.single (Sum.inl s) (κ s) + Finsupp.single (Sum.inr s) (d s - κ s))) =
        Finsupp.sumElim (Finsupp.equivFunOnFinite.symm κ) (d - Finsupp.equivFunOnFinite.symm κ) := by
      ext (x | x)
      · simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
      · simp only [Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Sum.inl.injEq, reduceCtorEq, if_false, zero_add, Sum.inr.injEq, Finsupp.sumElim_inr,
          Finsupp.coe_tsub, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
    rw [hA]
  rw [Finset.sum_congr rfl (fun κ _ => hF κ), map_sum]
  simp_rw [coeff_monomial, sumElim_eq_sumElim_iff]
  split_ifs with hd
  · rw [Finset.sum_eq_single (fun s => I s)]
    · rw [if_pos]
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [hd, Finsupp.add_apply, Nat.choose_symm_add]
      · constructor
        · ext x
          simp
        · ext x
          simp [hd]
    · intro κ _ hκ
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply hκ
      funext s
      have := congrArg (fun M => M s) h1
      simpa using this.symm
    · intro hI
      exfalso
      apply hI
      rw [Fintype.mem_piFinset]
      intro s
      rw [Finset.mem_range, hd, Finsupp.add_apply]
      omega
  · refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hd
    rw [Fintype.mem_piFinset] at hκ
    ext s
    have e1 := congrArg (fun M => M s) h1
    have e2 := congrArg (fun M => M s) h2
    have e3 := hκ s
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_tsub, Pi.sub_apply] at e1 e2
    rw [Finset.mem_range] at e3
    rw [Finsupp.add_apply]
    omega

lemma hasSubst_X_inl_add_X_inr : HasSubst (fun i : Fin j =>
    (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin j ⊕ Fin j) P)) :=
  hasSubst_of_constantCoeff_zero fun i => by simp

noncomputable def substAdd : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j ⊕ Fin j) P :=
  substAlgHom hasSubst_X_inl_add_X_inr

lemma coeff_sumElim_substAdd (f : MvPowerSeries (Fin j) P) (I K : Fin j →₀ ℕ) :
    coeff (Finsupp.sumElim I K) (substAdd f) =
      (∏ s, (((I s + K s).choose (K s) : ℕ) : P)) * coeff (I + K) f := by
  classical
  rw [substAdd, coe_substAlgHom, coeff_subst hasSubst_X_inl_add_X_inr]
  have : ∀ d : Fin j →₀ ℕ, coeff d f • coeff (Finsupp.sumElim I K) (d.prod fun s e =>
      (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ e) =
      if d = I + K then coeff (I + K) f * ∏ s, (((I s + K s).choose (K s) : ℕ) : P) else 0 := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), coeff_sumElim_prod_X_add_X_pow, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [finsum_congr this, finsum_eq_single _ (I + K) (fun d hd => if_neg hd), if_pos rfl, mul_comm]

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end SubstAdd

section TaylorRingHom

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def taylorRingHom : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  curryRingHom.comp (substAdd : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j ⊕ Fin j) P).toRingHom

lemma coeff_coeff_taylorRingHom (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (taylorRingHom f)) = (∏ s, (((I s + K s).choose (K s) : ℕ) : P)) * coeff (I + K) f := by
  show coeff I (coeff K (curryRingHom (substAdd f))) = _
  rw [coeff_coeff_curryRingHom, coeff_sumElim_substAdd]

lemma constantCoeff_taylorRingHom (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (taylorRingHom f) = f := by
  ext I
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_taylorRingHom]
  simp

lemma coeff_single_taylorRingHom (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (b : Fin j) :
    coeff (Finsupp.single b 1) (taylorRingHom f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  classical
  ext I
  rw [coeff_coeff_taylorRingHom, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  congr 1
  rw [Finset.prod_eq_single b]
  · simp
  · intro s _ hs
    simp [Finsupp.single_apply, Ne.symm hs]
  · simp

lemma taylorRingHom_C (c : P) : taylorRingHom (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (C c) := by
  classical
  ext K I
  rw [coeff_coeff_taylorRingHom, coeff_C, coeff_C]
  by_cases hK : K = 0
  · subst hK
    by_cases hI : I = 0
    · subst hI
      simp
    · simp [hI, coeff_C]
  · have : I + K ≠ 0 := fun h => hK (by
      ext s
      have := congrArg (fun M => M s) h
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
    simp [hK, this]

variable [IsUltrametricDist P]

lemma norm_coeff_coeff_taylorRingHom_le (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K I : Fin j →₀ ℕ) :
    ‖coeff I (coeff K (taylorRingHom f))‖ ≤ ‖coeff (I + K) f‖ := by
  rw [coeff_coeff_taylorRingHom, norm_mul, norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      IsUltrametricDist.norm_natCast_le_one P _)

lemma hasBoundedCoeffs_coeff_taylorRingHom {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorRingHom f)) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun I => le_trans (norm_coeff_coeff_taylorRingHom_le f K I) (hc _)⟩

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_inv_le [DecidableEq σ] {f : MvPowerSeries σ P} (h0 : constantCoeff f ≠ 0)
    (hf : ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖) (n : σ →₀ ℕ) :
    ‖coeff n f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv]
    · rw [norm_mul, norm_neg, norm_inv]
      have hc : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 h0
      refine mul_le_of_le_one_right (inv_nonneg.2 hc.le) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
      split_ifs with hx2
      · rw [norm_mul]
        calc ‖coeff x.1 f‖ * ‖coeff x.2 f⁻¹‖ ≤ ‖constantCoeff f‖ * ‖constantCoeff f‖⁻¹ :=
              mul_le_mul (hf _) (ih _ hx2) (norm_nonneg _) hc.le
          _ = 1 := mul_inv_cancel₀ hc.ne'
      · simp

lemma hasBoundedCoeffs_inv_and_mul_inv_of_hasConstantNorm {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f⁻¹ ∧ f * f⁻¹ = 1 := by
  classical
  exact ⟨⟨_, norm_coeff_inv_le hf.1 hf.2⟩, MvPowerSeries.mul_inv_cancel _ hf.1⟩

lemma isUnit_boundedSeries_of_hasConstantNorm {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    IsUnit (⟨f, hb⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := by
  obtain ⟨hi, hm⟩ := hasBoundedCoeffs_inv_and_mul_inv_of_hasConstantNorm hf
  exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hi⟩, Subtype.ext hm⟩

end

section
variable {σ τ : Type} {R : Type*} [CommRing R]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (g : MvPowerSeries σ R) :
    constantCoeff (subst a g) = constantCoeff g := by
  have e : g = algebraMap R _ (constantCoeff g) + (g - C (constantCoeff g)) := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  conv_lhs => rw [e]
  rw [← coe_substAlgHom ha, map_add, AlgHom.commutes, coe_substAlgHom,
    map_add, constantCoeff_subst_eq_zero ha ha0 (by simp), MvPowerSeries.algebraMap_apply]
  simp

lemma subst_C {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (r : R) :
    subst a (C r : MvPowerSeries σ R) = C r := by
  have := (MvPowerSeries.substAlgHom ha).commutes r
  rw [coe_substAlgHom, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

noncomputable def substRingHom {a : σ → MvPowerSeries τ R} (ha : HasSubst a) :
    MvPowerSeries σ R →+* MvPowerSeries τ R := (MvPowerSeries.substAlgHom ha).toRingHom

lemma substRingHom_apply {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) :
    substRingHom ha f = subst a f := by
  rw [substRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end TaylorRingHom

section BoundedLift

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev boundedSubtype (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val.toRingHom

noncomputable def liftBounded (F : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hF : ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K F)) :
    MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  fun K => ⟨coeff K F, hF K⟩

lemma map_boundedSubtype_liftBounded (F : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hF : ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K F)) :
    map (boundedSubtype j P) (liftBounded F hF) = F := by
  ext K; rfl

lemma coeff_liftBounded (F : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hF : ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K F))
    (K : Fin j →₀ ℕ) : ((coeff K (liftBounded F hF) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeff K F := rfl

theorem exists_isTaylorExpansionInCoords_hasBoundedCoeffs (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    ∃ T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsTaylorExpansionInCoords β T ∧
      ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := by
  classical
  have hEb : ∀ m K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorRingHom (β m) - C (β m))) := by
    intro m K
    rw [map_sub, coeff_C]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_coeff_taylorRingHom (hb m) K) ?_
    split_ifs
    · exact hb m
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  set EO : Fin j → MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := fun m => liftBounded _ (hEb m) with hEO
  have hE0 : ∀ m, constantCoeff (EO m) = 0 := by
    intro m; apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, hEO, coeff_liftBounded, coeff_zero_eq_constantCoeff_apply,
      map_sub, constantCoeff_taylorRingHom, constantCoeff_C, sub_self]; rfl
  set AO : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun m l => coeff (Finsupp.single l 1) (EO m) with hAO
  have hAv : ∀ m l, boundedSubtype j P (AO m l) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m) := by
    intro m l
    show ((coeff (Finsupp.single l 1) (EO m) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [hEO, coeff_liftBounded, map_sub, coeff_single_taylorRingHom, coeff_C, if_neg, sub_zero]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hdetv : boundedSubtype j P AO.det = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
    rw [RingHom.map_det]
    congr 1
    ext m l; rw [RingHom.mapMatrix_apply, Matrix.map_apply, hAv]; rfl
  have hdet : IsUnit AO.det := by
    have hbj : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := ⟨_, hJ.2⟩
    have : AO.det = ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β, hbj⟩ := Subtype.ext hdetv
    rw [this]; exact isUnit_boundedSeries_of_hasConstantNorm hJ hbj
  have hAB : AO * AO⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  obtain ⟨hε1, -, hε3⟩ := VirtualCoordinateFiberSystem.formalInverse_spec (A := AO) hE0 (fun m l => rfl) hAB
  set εO := VirtualCoordinateFiberSystem.formalInverse EO AO AO⁻¹
  have hεO0 : ∀ m, constantCoeff (εO m) = 0 := fun m => VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.1 (hε1 m)
  have hsO : HasSubst εO := hasSubst_of_constantCoeff_zero hεO0
  set ε : Fin j → MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => map (boundedSubtype j P) (εO m) with hεdef
  have hε0 : ∀ m, constantCoeff (ε m) = 0 := fun m => by
    rw [hεdef]; simp only [constantCoeff_map, hεO0 m, map_zero]
  have hs : HasSubst ε := hasSubst_of_constantCoeff_zero hε0
  have hsE : ∀ m, subst ε (taylorRingHom (β m) - C (β m)) = X m := by
    intro m
    have := congrArg (map (boundedSubtype j P)) (hε3 m)
    rw [map_subst hsO, map_X] at this
    rw [← this, hEO, map_boundedSubtype_liftBounded]
  refine ⟨{ toRingHom := (substRingHom hs).comp taylorRingHom, commutes' := fun c => ?_ }, ⟨?_, ?_⟩, ?_⟩
  · show (substRingHom hs) (taylorRingHom (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c)) = _
    rw [substRingHom_apply]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, taylorRingHom_C, subst_C hs]
    ext K I
    simp [MvPowerSeries.algebraMap_apply, coeff_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  · intro f
    show constantCoeff ((substRingHom hs) (taylorRingHom f)) = f
    rw [substRingHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero hs hε0, constantCoeff_taylorRingHom]
  · intro m
    show (substRingHom hs) (taylorRingHom (β m)) = _
    have e : taylorRingHom (β m) = C (β m) + (taylorRingHom (β m) - C (β m)) := by ring
    rw [e, map_add, substRingHom_apply, substRingHom_apply, subst_C hs, hsE]
  · intro f hf K
    show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K ((substRingHom hs) (taylorRingHom f)))
    rw [substRingHom_apply, coeff_subst hs]
    have hfin : (Function.support fun d : Fin j →₀ ℕ => coeff d (taylorRingHom f) •
        coeff K (d.prod fun s e => ε s ^ e)).Finite := coeff_subst_finite hs _ K
    rw [finsum_eq_sum _ hfin]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun d _ => ?_
    rw [smul_eq_mul]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_coeff_taylorRingHom hf d) ?_
    have : (d.prod fun s e => ε s ^ e) = map (boundedSubtype j P) (d.prod fun s e => εO s ^ e) := by
      simp only [Finsupp.prod, map_prod, map_pow, hεdef]
    rw [this, coeff_map]
    exact (coeff K (d.prod fun s e => εO s ^ e)).2

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end BoundedLift

section BoundedFrobeniusDecomposition

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

omit [IsUltrametricDist P] in
lemma norm_iterateFrobeniusEquiv_symm_le (N : ℕ) (c : P) : ‖(iterateFrobeniusEquiv P p N).symm c‖ ≤ max 1 ‖c‖ := by
  have hy : ((iterateFrobeniusEquiv P p N).symm c) ^ p ^ N = c :=
    (iterateFrobeniusEquiv P p N).apply_symm_apply c
  rcases le_or_gt ‖(iterateFrobeniusEquiv P p N).symm c‖ 1 with h | h
  · exact le_trans h (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    conv_rhs => rw [← hy]
    rw [norm_pow]
    exact le_self_pow₀ h.le (pow_ne_zero _ hp.out.ne_zero)

omit [IsUltrametricDist P] in
lemma hasBoundedCoeffs_frobeniusRootPart (N : ℕ) (I : Fin j →₀ ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frobeniusRootPart p N I f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun K => ?_⟩
  rw [frobeniusRootPart, coeff_map]
  exact le_trans (norm_iterateFrobeniusEquiv_symm_le N _) (max_le_max le_rfl (by rw [coeff_exponentClassPart]; exact hC _))

noncomputable def boundedX (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Fin j → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := fun i => ⟨X i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i⟩

noncomputable def frobeniusDecompositionBounded (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : MvPolynomial (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  ∑ I ∈ exponentBox j (p ^ N), MvPolynomial.monomial I (⟨frobeniusRootPart p N I f, hasBoundedCoeffs_frobeniusRootPart N I f.2⟩ ^ p ^ N)

lemma map_frobeniusDecompositionBounded (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    MvPolynomial.map (boundedSubtype j P) (frobeniusDecompositionBounded p N f) = frobeniusDecomposition p N f := by
  simp only [frobeniusDecompositionBounded, frobeniusDecomposition, map_sum, MvPolynomial.map_monomial, map_pow]
  rfl

omit [Fact p.Prime] [CharP P p] [PerfectRing P p] in
lemma boundedSubtype_aeval (F : MvPolynomial (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) :
    boundedSubtype j P (MvPolynomial.aeval (boundedX j P) F) =
      MvPolynomial.aeval (fun i => (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (MvPolynomial.map (boundedSubtype j P) F) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map]
  have h1 : (boundedSubtype j P).comp (algebraMap (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) =
      (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).comp (boundedSubtype j P) := by
    ext x; simp
  rw [h1]; rfl

lemma isEvalWithPowCoeffs_frobeniusDecompositionBounded (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : IsEvalWithPowCoeffs p (boundedX j P) N f (frobeniusDecompositionBounded p N f) := by
  classical
  constructor
  · intro K
    rw [frobeniusDecompositionBounded, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  · apply Subtype.ext
    show boundedSubtype j P (MvPolynomial.aeval (boundedX j P) (frobeniusDecompositionBounded p N f)) = boundedSubtype j P f
    rw [boundedSubtype_aeval, map_frobeniusDecompositionBounded]; exact (isEvalWithPowCoeffs_frobeniusDecomposition N f.1).2

lemma boundedFormalPartialDeriv_eq_aeval_pderiv (N : ℕ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (i : Fin j) :
    (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hg i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =
      MvPolynomial.aeval (boundedX j P) (MvPolynomial.pderiv i (frobeniusDecompositionBounded p (N + 1) ⟨g, hg⟩)) := by
  apply Subtype.ext
  show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i g = boundedSubtype j P (MvPolynomial.aeval (boundedX j P) (MvPolynomial.pderiv i (frobeniusDecompositionBounded p (N + 1) ⟨g, hg⟩)))
  rw [boundedSubtype_aeval, ← MvPolynomial.pderiv_map, map_frobeniusDecompositionBounded]
  exact formalPartialDeriv_eq_aeval_pderiv_frobeniusDecomposition N g i

omit [PerfectRing P p] in
lemma charP_boundedSeries : CharP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) p :=
  charP_of_injective_ringHom (algebraMap P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).injective p

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eq_of_map_boundedSubtype_eq {a b : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)} (h : map (boundedSubtype j P) a = map (boundedSubtype j P) b) :
    a = b := by
  refine MvPowerSeries.ext fun K => Subtype.ext ?_
  have := congrArg (coeff K) h
  simpa [coeff_map] using this

noncomputable def mapIsometricBounded (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ((MvPowerSeries.map (g : P →+* P)).comp (boundedSubtype j P)).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun f => by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun I => by
      show ‖coeff I (map (g : P →+* P) f.1)‖ ≤ C
      rw [coeff_map]; exact le_of_eq_of_le (hg _) (hC I)⟩

variable [CompleteSpace P]

noncomputable def compBounded {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1).toRingHom).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun f =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2

end

lemma constantCoeff_comp {j : ℕ} {P : Type u} [NormedField P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end BoundedFrobeniusDecomposition

section BoundedRestriction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def restrictBounded (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) where
  toFun f := liftBounded (T f.1) (hTb f.1 f.2)
  map_one' := eq_of_map_boundedSubtype_eq (by rw [map_boundedSubtype_liftBounded, map_one]; show T 1 = 1; exact map_one T)
  map_mul' f g := eq_of_map_boundedSubtype_eq (by
    rw [map_boundedSubtype_liftBounded, map_mul, map_boundedSubtype_liftBounded, map_boundedSubtype_liftBounded]; show T (f.1 * g.1) = _; exact map_mul T f.1 g.1)
  map_zero' := eq_of_map_boundedSubtype_eq (by rw [map_boundedSubtype_liftBounded, map_zero]; show T 0 = 0; exact map_zero T)
  map_add' f g := eq_of_map_boundedSubtype_eq (by
    rw [map_boundedSubtype_liftBounded, map_add, map_boundedSubtype_liftBounded, map_boundedSubtype_liftBounded]; show T (f.1 + g.1) = _; exact map_add T f.1 g.1)

lemma coeff_restrictBounded (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    ((coeff K (restrictBounded T hTb f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeff K (T f.1) := rfl

theorem coeff_apply_ringHom_eq_of_fixes_coords (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hT : IsTaylorExpansionInCoords β T)
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (S : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (hSβ : ∀ m, S ⟨β m, hb m⟩ = ⟨β m, hb m⟩) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    coeff K (T (S f).1) = (S ⟨coeff K (T f.1), hTb _ f.2 K⟩).1 := by
  haveI := charP_boundedSeries (j := j) (P := P) (p := p)
  have hc0 : ∀ h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, constantCoeff (restrictBounded T hTb h) = h := fun h => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_restrictBounded, coeff_zero_eq_constantCoeff_apply, hT.1]
  have hTOβ : ∀ m, restrictBounded T hTb ⟨β m, hb m⟩ = C ⟨β m, hb m⟩ + X m := fun m => eq_of_map_boundedSubtype_eq (by
    rw [map_add, map_C, map_X]
    show map (boundedSubtype j P) (liftBounded (T (β m)) _) = _
    rw [map_boundedSubtype_liftBounded, hT.2]; rfl)
  have hdet : IsUnit (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det := by
    have hbj : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := ⟨_, hJ.2⟩
    have hv : boundedSubtype j P (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det =
        Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
      rw [RingHom.map_det]; congr 1
    have : (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det =
        ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β, hbj⟩ := Subtype.ext hv
    rw [this]; exact isUnit_boundedSeries_of_hasConstantNorm hJ hbj
  have hΦ := ringHom_ext_of_isUnit_det_of_map_eq (p := p) (boundedX j P) (fun m => ⟨β m, hb m⟩)
    (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P))
    (fun N f => ⟨_, isEvalWithPowCoeffs_frobeniusDecompositionBounded N f⟩)
    (fun N m => ⟨_, isEvalWithPowCoeffs_frobeniusDecompositionBounded (N + 1) ⟨β m, hb m⟩, fun i => by rw [Matrix.of_apply]; exact boundedFormalPartialDeriv_eq_aeval_pderiv N (hb m) i⟩)
    ((restrictBounded T hTb).comp S) ((MvPowerSeries.map S).comp (restrictBounded T hTb))
    (fun f => by
      simp only [RingHom.comp_apply]
      rw [constantCoeff_map, hc0, hc0])
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [hSβ, hTOβ, map_add, map_C, map_X, hSβ])
    (by simp only [RingHom.comp_apply]; rw [hc0]; exact hdet.map S)
  have := congrArg (fun Φ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =>
    ((coeff K (Φ f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) hΦ
  simp only [RingHom.comp_apply, coeff_map] at this
  rw [coeff_restrictBounded] at this
  exact this

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end BoundedRestriction

section HasseDerivativeNorm

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems

open Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition in
theorem hasseDerivNormAtOriginEqSupNorm_of_charP {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : HasseDerivNormAtOriginEqSupNorm k := by
  intro j P _ _ _ β hBig hb hJ hHom
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : ExpChar P p := ExpChar.prime Fact.out
  haveI : IsAlgClosed P := hBig.ac
  haveI : PerfectRing P p := PerfectField.toPerfectRing p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨T0, hT0, hT0b⟩ := exists_isTaylorExpansionInCoords_hasBoundedCoeffs β hb hJ
  have huniq : ∀ T, IsTaylorExpansionInCoords β T → T = T0 := fun T hT => eq_of_isTaylorExpansionInCoords p β hJ.1 T T0 hT hT0
  refine ⟨⟨T0, hT0, fun T hT => huniq T hT⟩, fun T hT => ?_⟩
  obtain rfl := huniq T hT
  refine ⟨fun f K hf => hT0b f hf K, fun 𝒦 K c hc f hf hker I => ?_⟩
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  have hhb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := hT0b f hfb K
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hBig hhb (lt_of_lt_of_le hlt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hhb I))
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -⟩ := hHom P (RingHom.id P) hBig (fun x => rfl) a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (fun m => (hτ.1 m).2)
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, hρ m⟩
  have hg' : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), g.apply_symm_apply]
  have hvS : ∀ h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) h).1 =
      map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ h.1) := fun h => rfl
  have hSβ : ∀ m, ((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) ⟨β m, hb m⟩ = ⟨β m, hb m⟩ := by
    intro m
    apply Subtype.ext
    rw [hvS]
    have := hτβ m
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    show map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m)) = β m
    have hid : (g.symm : P →+* P).comp (g : P →+* P) = RingHom.id P := by ext x; simp
    rw [this, map_map, hid, MvPowerSeries.map_id, RingHom.id_apply]
  have key := coeff_apply_ringHom_eq_of_fixes_coords p β hb hJ T hT0 hT0b _ hSβ
  have hSint : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) ⟨f, hfb⟩).1 := by
    intro J
    rw [hvS, coeff_map]
    show ‖g.symm _‖ ≤ 1
    rw [hg']
    exact le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le hfb) J)
      (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le hfb) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))
  have hSker : ∀ K' ∈ 𝒦,
      coeff K' (T (((mapIsometricBounded g.symm hg').comp (compBounded hadm hρ0 hρ1)) ⟨f, hfb⟩).1) = 0 := by
    intro K' hK'
    rw [key ⟨f, hfb⟩ K']
    have : (⟨coeff K' (T f), hT0b _ hfb K'⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = 0 := Subtype.ext (hker K' hK')
    rw [this, map_zero]
    rfl
  have hbound := hc _ hSint hSker
  rw [key ⟨f, hfb⟩ K, hvS, constantCoeff_map, constantCoeff_comp] at hbound
  have ea : (fun m => constantCoeff (τ m)) = a := funext hτ0
  rw [ea] at hbound
  have : ‖(g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum a (coeff K (T f)))‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (coeff K (T f))‖ := hg' _
  rw [this] at hbound
  linarith

end Desingularization.LogResolution.FiberSystems

end HasseDerivativeNorm
