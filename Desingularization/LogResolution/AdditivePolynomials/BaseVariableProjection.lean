module

public import Desingularization.LogResolution.AdditivePolynomials.BlockJacobian

@[expose] public section

section TangentComparison

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {σ τ : Type} {R : Type u} [CommRing R]

lemma coeff_subst_eq_of_coeff_eq_of_degree_le [Finite σ] [Finite τ] {a : σ → MvPowerSeries τ R} (h0 : ∀ i, constantCoeff (a i) = 0)
    {f g : MvPowerSeries σ R} {d : ℕ} (hfg : ∀ J : σ →₀ ℕ, J.degree ≤ d → coeff J f = coeff J g)
    (I : τ →₀ ℕ) (hI : I.degree ≤ d) : coeff I (subst a f) = coeff I (subst a g) := by
  have ht : truncTotal (d + 1) f = truncTotal (d + 1) g := by
    ext J
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with hJ
    · exact hfg J (by omega)
    · rfl
  have h1 := truncTotal_subst (k := d + 1) (f := f) h0
  have h2 := truncTotal_subst (k := d + 1) (f := g) h0
  rw [ht, ← h2] at h1
  have := congrArg (MvPolynomial.coeff I) h1
  rwa [coeff_truncTotal _ (by omega), coeff_truncTotal _ (by omega)] at this

end

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {P : Type u} [NormedField P]
  [Algebra k P] {p n : ℕ}

lemma eq_X_of_subst_eq_of_isVirtualCoordinates {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (hp : 1 < p)
    (σ' : Fin n → MvPowerSeries (Fin n) P) (h0 : ∀ m, constantCoeff (σ' m) = 0)
    (hfix : ∀ h, subst σ' (Φ h) = Φ h) (m : Fin n) : σ' m = X m := by
  have hs : HasSubst σ' := hasSubst_of_constantCoeff_zero h0
  ext I
  obtain ⟨r, h, a, -, hbox⟩ := hΦ.gen I.degree m 2 one_lt_two
  set F : MvPowerSeries (Fin n) P := ∑ s, a s • Φ (h s) with hF
  have hsF : subst σ' F = F := by
    rw [hF, ← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, coe_substAlgHom, hfix]
  have hlow : ∀ J : Fin n →₀ ℕ, J.degree ≤ I.degree → coeff J (X m : MvPowerSeries (Fin n) P) = coeff J F := by
    intro J hJ
    refine (hbox J fun m' => ?_).symm
    have h1 : J m' ≤ J.degree := by
      rw [Finsupp.degree_apply]
      by_cases hm : m' ∈ J.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      · rw [Finsupp.notMem_support_iff.1 hm]; exact Nat.zero_le _
    exact lt_of_le_of_lt (h1.trans hJ) (Nat.lt_pow_self hp)
  have := coeff_subst_eq_of_coeff_eq_of_degree_le h0 hlow I le_rfl
  rw [subst_X hs, hsF] at this
  rw [this, hlow I le_rfl]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n : ℕ}

lemma norm_constantCoeff_jacobian_eq_one {a b : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (ha : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a m) ∧ constantCoeff (a m) = 0)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (b m) ∧ constantCoeff (b m) = 0) (hab : ∀ m, subst b (a m) = X m) :
    ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian b)‖ = 1 := by
  have haA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 a := fun m => ⟨(ha m).1, by rw [(ha m).2, norm_zero]⟩
  have hbA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 b := fun m => ⟨(hb m).1, by rw [(hb m).2, norm_zero]⟩
  have hj := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hbA haA le_rfl zero_lt_one
  have h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp b (a m) = X m := fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hb l).2), hab]
  rw [funext h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X] at hj
  have hc := congrArg constantCoeff hj
  rw [map_one, map_mul] at hc
  have n1 : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp b (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian a))‖ ≤ 1 :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.1
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hbA le_rfl zero_le_one zero_le_one
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (ha m).1))))
  have n2 : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian b)‖ ≤ 1 :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hb m).1)
  have hn := congrArg norm hc
  rw [norm_one, norm_mul] at hn
  nlinarith [norm_nonneg (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp b (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian a))), norm_nonneg (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian b))]

lemma isPolydiscAutomorphism_of_subst_eq_X {a b : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (ha : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a m) ∧ constantCoeff (a m) = 0)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (b m) ∧ constantCoeff (b m) = 0) (hab : ∀ m, subst b (a m) = X m) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism b :=
  ⟨fun m => ⟨(hb m).1, by rw [(hb m).2, norm_zero]; exact zero_lt_one⟩, norm_constantCoeff_jacobian_eq_one ha hb hab⟩

end

end Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion

end TangentComparison

section PowerSeriesOrder

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion

section
variable {ι : Type} {R : Type u} [CommRing R]

def HasOrderAtLeast (d : ℕ) (g : MvPowerSeries ι R) : Prop := ∀ J : ι →₀ ℕ, J.degree < d → coeff J g = 0

lemma HasOrderAtLeast.mono {d e : ℕ} {g : MvPowerSeries ι R} (h : HasOrderAtLeast d g) (he : e ≤ d) : HasOrderAtLeast e g :=
  fun J hJ => h J (lt_of_lt_of_le hJ he)

lemma hasOrderAtLeast_zero (d : ℕ) : HasOrderAtLeast d (0 : MvPowerSeries ι R) := fun J _ => by simp

lemma HasOrderAtLeast.add {d : ℕ} {f g : MvPowerSeries ι R} (hf : HasOrderAtLeast d f) (hg : HasOrderAtLeast d g) : HasOrderAtLeast d (f + g) :=
  fun J hJ => by rw [map_add, hf J hJ, hg J hJ, add_zero]

lemma HasOrderAtLeast.mul {a b : ℕ} {f g : MvPowerSeries ι R} (hf : HasOrderAtLeast a f) (hg : HasOrderAtLeast b g) : HasOrderAtLeast (a + b) (f * g) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hdeg : x.1.degree + x.2.degree = J.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : MvPowerSeries ι R} (h : constantCoeff g = 0) : HasOrderAtLeast 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma hasOrderAtLeast_pow {d : ℕ} {g : MvPowerSeries ι R} (h : HasOrderAtLeast d g) (e : ℕ) : HasOrderAtLeast (d * e) (g ^ e) := by
  induction e with
  | zero => exact fun J hJ => absurd hJ (Nat.not_lt_zero _)
  | succ e ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma hasOrderAtLeast_pow_sub {d : ℕ} {f g : MvPowerSeries ι R} (hf : HasOrderAtLeast 1 f) (hg : HasOrderAtLeast 1 g) (hfg : HasOrderAtLeast d (f - g))
    (e : ℕ) : HasOrderAtLeast (d + e - 1) (f ^ e - g ^ e) := by
  induction e with
  | zero => simpa using hasOrderAtLeast_zero _
  | succ e ih =>
    have hsplit : f ^ (e + 1) - g ^ (e + 1) = f ^ e * (f - g) + (f ^ e - g ^ e) * g := by ring
    rw [hsplit]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa using hfg
    · refine HasOrderAtLeast.add ((hasOrderAtLeast_pow hf e).mul hfg |>.mono (by omega)) ((ih.mul hg).mono (by omega))

variable {σ : Type}

noncomputable def monomialOf (A : σ → MvPowerSeries ι R) (K : σ →₀ ℕ) : MvPowerSeries ι R :=
  K.prod fun s e => A s ^ e

lemma monomialOf_add (A : σ → MvPowerSeries ι R) (K K' : σ →₀ ℕ) : monomialOf A (K + K') = monomialOf A K * monomialOf A K' := by
  classical
  unfold monomialOf
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomialOf_single (A : σ → MvPowerSeries ι R) (s : σ) (e : ℕ) : monomialOf A (Finsupp.single s e) = A s ^ e := by
  unfold monomialOf; exact Finsupp.prod_single_index (pow_zero _)

lemma monomialOf_zero (A : σ → MvPowerSeries ι R) : monomialOf A 0 = 1 := by simp [monomialOf]

lemma hasOrderAtLeast_monomialOf {A : σ → MvPowerSeries ι R} (hA : ∀ s, HasOrderAtLeast 1 (A s)) (K : σ →₀ ℕ) : HasOrderAtLeast K.degree (monomialOf A K) := by
  classical
  induction K using Finsupp.induction_linear with
  | zero => rw [monomialOf_zero, map_zero]; exact fun J hJ => absurd hJ (Nat.not_lt_zero _)
  | add K K' h1 h2 => rw [monomialOf_add, map_add]; exact h1.mul h2
  | single s e => rw [monomialOf_single, Finsupp.degree_single]; simpa using hasOrderAtLeast_pow (hA s) e

lemma hasOrderAtLeast_monomialOf_sub {A B : σ → MvPowerSeries ι R} (hA : ∀ s, HasOrderAtLeast 1 (A s)) (hB : ∀ s, HasOrderAtLeast 1 (B s)) {d : ℕ}
    (hAB : ∀ s, HasOrderAtLeast d (A s - B s)) (K : σ →₀ ℕ) : HasOrderAtLeast (d + K.degree - 1) (monomialOf A K - monomialOf B K) := by
  classical
  induction K using Finsupp.induction_linear with
  | zero => simpa [monomialOf_zero] using hasOrderAtLeast_zero _
  | add K K' h1 h2 =>
    rw [monomialOf_add, monomialOf_add, map_add]
    have hsplit : monomialOf A K * monomialOf A K' - monomialOf B K * monomialOf B K' =
        monomialOf A K * (monomialOf A K' - monomialOf B K') + (monomialOf A K - monomialOf B K) * monomialOf B K' := by ring
    rw [hsplit]
    rcases Nat.eq_zero_or_pos K.degree with hK | hK
    · rw [Finsupp.degree_eq_zero_iff] at hK; subst hK
      simpa [monomialOf_zero] using h2
    rcases Nat.eq_zero_or_pos K'.degree with hK' | hK'
    · rw [Finsupp.degree_eq_zero_iff] at hK'; subst hK'
      simpa [monomialOf_zero] using h1
    exact HasOrderAtLeast.add (((hasOrderAtLeast_monomialOf hA K).mul h2).mono (by omega)) ((h1.mul (hasOrderAtLeast_monomialOf hB K')).mono (by omega))
  | single s e => rw [monomialOf_single, monomialOf_single, Finsupp.degree_single]; exact hasOrderAtLeast_pow_sub (hA s) (hB s) (hAB s) e

end

section
variable {σ ι : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [Field R]

lemma eq_single_of_degree_eq_one {K : σ →₀ ℕ} (h : K.degree = 1) : ∃ b, K = Finsupp.single b 1 := by
  have hK : K ≠ 0 := by rintro rfl; simp at h
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hK
  rw [Finsupp.degree_apply, ← Finset.add_sum_erase _ _ hb] at h
  have hb' := Finsupp.mem_support_iff.1 hb
  have hKb : K b = 1 := by omega
  have hrest : ∑ x ∈ K.support.erase b, K x = 0 := by omega
  refine ⟨b, ?_⟩
  ext i
  by_cases hi : i = b
  · subst hi; simp [hKb]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hi)]
    by_contra hne
    have hmem : i ∈ K.support.erase b := Finset.mem_erase.2 ⟨hi, Finsupp.mem_support_iff.2 hne⟩
    exact hne (Finset.sum_eq_zero_iff.1 hrest i hmem)

theorem eq_of_subst_eq_of_det_ne_zero (β : σ → MvPowerSeries σ R)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    {A B : σ → MvPowerSeries ι R} (hA : ∀ s, constantCoeff (A s) = 0) (hB : ∀ s, constantCoeff (B s) = 0)
    (h : ∀ i, subst A (β i) = subst B (β i)) : A = B := by
  classical
  have hsA : HasSubst A := hasSubst_of_constantCoeff_zero hA
  have hsB : HasSubst B := hasSubst_of_constantCoeff_zero hB
  have hA1 : ∀ s, HasOrderAtLeast 1 (A s) := fun s => hasOrderAtLeast_one_of_constantCoeff_eq_zero (hA s)
  have hB1 : ∀ s, HasOrderAtLeast 1 (B s) := fun s => hasOrderAtLeast_one_of_constantCoeff_eq_zero (hB s)
  have key : ∀ d, ∀ s, HasOrderAtLeast d (A s - B s) := by
    intro d
    induction d with
    | zero => intro s J hJ; exact absurd hJ (Nat.not_lt_zero _)
    | succ d ih =>
      have hv : ∀ J : ι →₀ ℕ, J.degree = d → ∀ s, coeff J (A s - B s) = 0 := by
        intro J hJd
        have hM : Matrix.mulVec (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a))
            (fun s => coeff J (A s - B s)) = 0 := by
          funext i
          have e1 := congrArg (coeff J) (h i)
          rw [coeff_subst hsA, coeff_subst hsB, ← sub_eq_zero,
            ← finsum_sub_distrib (coeff_subst_finite hsA _ _) (coeff_subst_finite hsB _ _)] at e1
          have e2 : ∑ᶠ K, coeff K (β i) • coeff J (monomialOf A K - monomialOf B K) = 0 := by
            rw [← e1]; refine finsum_congr fun K => ?_; rw [map_sub, smul_sub]; rfl
          rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun b => Finsupp.single b 1) ?_,
            Finset.sum_image ?_] at e2
          · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
            rw [← e2]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [monomialOf_single, monomialOf_single, pow_one, pow_one, smul_eq_mul]
          · intro b _ b' _ hbb
            exact Finsupp.single_left_injective one_ne_zero hbb
          · intro K hK
            rw [Function.mem_support, smul_eq_mul] at hK
            have hne := right_ne_zero_of_mul hK
            have hdeg : K.degree = 1 := by
              rcases Nat.lt_or_ge K.degree 2 with h2 | h2
              · rcases Nat.lt_or_ge K.degree 1 with h1 | h1
                · exfalso
                  have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
                  subst this; exact hne (by simp [monomialOf_zero])
                · omega
              · exfalso
                exact hne (hasOrderAtLeast_monomialOf_sub hA1 hB1 ih K J (by omega))
            obtain ⟨b, rfl⟩ := eq_single_of_degree_eq_one hdeg
            simp
        have := Matrix.eq_zero_of_mulVec_eq_zero hdet hM
        intro s; exact congrFun this s
      intro s J hJ
      rcases Nat.lt_succ_iff_lt_or_eq.1 hJ with hlt | heq
      · exact ih s J hlt
      · exact hv J heq s
  funext s
  ext J
  have := key (J.degree + 1) s J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end

end Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion

end PowerSeriesOrder

section BaseVariableProjection

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

section
variable {P : Type u} [Field P] {n j : ℕ}

noncomputable def baseVars (hj : j ≤ n) : Fin n → MvPowerSeries (Fin j) P :=
  fun l => if h : (l : ℕ) < j then X ⟨l, h⟩ else 0

lemma constantCoeff_baseVars (hj : j ≤ n) (l : Fin n) : constantCoeff (baseVars (P := P) hj l) = 0 := by
  unfold baseVars
  split_ifs <;> simp

lemma hasSubst_baseVars (hj : j ≤ n) : HasSubst (baseVars (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_baseVars hj)

lemma hasSubst_X_castLE (hj : j ≤ n) :
    HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X (R := P) _)

noncomputable def projBase (hj : j ≤ n) : Fin n → MvPowerSeries (Fin n) P :=
  fun l => subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (baseVars (P := P) hj l)

lemma constantCoeff_projBase (hj : j ≤ n) (l : Fin n) : constantCoeff (projBase (P := P) hj l) = 0 := by
  unfold projBase
  exact constantCoeff_subst_eq_zero (hasSubst_X_castLE (P := P) hj)
    (fun m => constantCoeff_X (R := P) _) (constantCoeff_baseVars hj l)

lemma hasSubst_projBase (hj : j ≤ n) : HasSubst (projBase (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_projBase hj)

lemma subst_projBase (hj : j ≤ n) (g : MvPowerSeries (Fin n) P) :
    subst (projBase hj) g = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (baseVars (P := P) hj) g) := by
  rw [subst_comp_subst_apply (hasSubst_baseVars (P := P) hj) (hasSubst_X_castLE (P := P) hj)]
  rfl

lemma projBase_castLE (hj : j ≤ n) (m : Fin j) :
    projBase (P := P) hj (Fin.castLE hj m) = X (Fin.castLE hj m) := by
  have : baseVars (P := P) hj (Fin.castLE hj m) = X m := by
    unfold baseVars
    rw [dif_pos (by simp)]
    rfl
  rw [projBase, this, subst_X (hasSubst_X_castLE (P := P) hj)]

lemma subst_projBase_subst_X_castLE (hj : j ≤ n) (f : MvPowerSeries (Fin j) P) :
    subst (projBase hj) (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f := by
  rw [subst_comp_subst_apply (hasSubst_X_castLE (P := P) hj) (hasSubst_projBase (P := P) hj)]
  congr 1
  funext m
  rw [subst_X (hasSubst_projBase (P := P) hj), projBase_castLE]

theorem eq_subst_baseVars_of_subst_eq (hj : j ≤ n) (β β' : Fin j → MvPowerSeries (Fin j) P)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    (τ : Fin n → MvPowerSeries (Fin n) P) (h0 : ∀ m, constantCoeff (τ m) = 0)
    (h : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β i)) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β' i)) (i : Fin j) :
    τ (Fin.castLE hj i) = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (baseVars (P := P) hj) (τ (Fin.castLE hj i))) := by
  have hτ : HasSubst τ := hasSubst_of_constantCoeff_zero h0
  set A : Fin j → MvPowerSeries (Fin n) P := fun m => τ (Fin.castLE hj m) with hA
  have hA0 : ∀ m, constantCoeff (A m) = 0 := fun m => h0 _
  have hsA : HasSubst A := hasSubst_of_constantCoeff_zero hA0
  have hcomp : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β i)) =
      subst A (β i) := fun i => by
    rw [subst_comp_subst_apply (hasSubst_X_castLE (P := P) hj) hτ]
    congr 1
    funext m
    rw [subst_X hτ]
  set B : Fin j → MvPowerSeries (Fin n) P := fun m => subst (projBase hj) (A m) with hB
  have hB0 : ∀ m, constantCoeff (B m) = 0 := fun m =>
    constantCoeff_subst_eq_zero (hasSubst_projBase (P := P) hj) (constantCoeff_projBase hj) (hA0 m)
  have hBA : ∀ i, subst B (β i) = subst A (β i) := fun i => by
    rw [hB, ← subst_comp_subst_apply hsA (hasSubst_projBase (P := P) hj), ← hcomp, h, subst_projBase_subst_X_castLE]
  have := eq_of_subst_eq_of_det_ne_zero β hdet hB0 hA0 hBA
  have hi := congrFun this i
  rw [← subst_projBase]
  exact hi.symm

end

end Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion

end BaseVariableProjection
