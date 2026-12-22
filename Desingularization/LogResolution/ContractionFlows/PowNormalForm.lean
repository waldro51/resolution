module

public import Desingularization.LogResolution.ContractionFlows.DerivationOn
public import Desingularization.LogResolution.IsometricExtensions.PolydiscSeriesTranslation

@[expose] public section

section DeterminantNormBounds

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

lemma norm_det_le_one_of_norm_entries_le_one (M : Matrix (Fin n) (Fin n) P) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one P _) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_apply_le_one_of_norm_det_eq_one (M : Matrix (Fin n) (Fin n) P) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1)
    (i j : Fin n) : ‖M⁻¹ i j‖ ≤ 1 := by
  have hd0 : M.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one_of_norm_entries_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact h _ _

lemma norm_le_of_norm_vecMul_le (T : Matrix (Fin n) (Fin n) P) (hT : ∀ l b, ‖T l b‖ ≤ 1) (hd : ‖T.det‖ = 1)
    (v : Fin n → P) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, ‖∑ l, v l * T l b‖ ≤ C) (l : Fin n) :
    ‖v l‖ ≤ C := by
  have hd0 : T.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  have hinv : ∀ i j, ‖T⁻¹ i j‖ ≤ 1 := norm_inv_apply_le_one_of_norm_det_eq_one T hT hd
  have hv : v = Matrix.vecMul (Matrix.vecMul v T) T⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd0), Matrix.vecMul_one]
  rw [hv]
  simp only [Matrix.vecMul, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b _ => ?_
  rw [norm_mul]
  calc _ ≤ C * 1 := mul_le_mul (hw b) (hinv b l) (norm_nonneg _) hC
    _ = C := mul_one C

lemma norm_apply_eq_of_trivialOnGraded {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h := hg x hx
  have : g x = x + (g x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

lemma coeff_single_one_eq_constantCoeff_formalPartialDeriv (b : Fin n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    coeff (Finsupp.single b 1) f = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

theorem norm_coeff_formalPartialDeriv_le_of_homogeneous {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hhom : ∀ a : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (g : P ≃ₐ[k] P) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F = map (g : P →+* P) F)
    (i : Fin n) (hi : ∀ l, ‖coeff (Finsupp.single l 1) F‖ ≤ ‖coeff (Finsupp.single i 1) F‖) :
    ∀ l I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)‖ ≤ ‖coeff (Finsupp.single i 1) F‖ := by
  have : CompleteSpace P := FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  intro l I
  refine FiberSystems.GenericTaylorFiberSystem.norm_coeff_le_of_norm_evalTsum_le hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hF l) (fun a ha => ?_) I
  obtain ⟨g, τ, hg, hτ, hτa, hcmp⟩ := hhom a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτa]; exact hρ m⟩
  set T : Matrix (Fin n) (Fin n) P := Matrix.of fun l b => coeff (Finsupp.single b 1) (τ l) with hTdef
  have hT : ∀ l b, ‖T l b‖ ≤ 1 := fun l b => (hτ.1 l).1 _
  have hdet : ‖T.det‖ = 1 := by
    have h1 := hτ.2
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det] at h1
    convert h1 using 3
    ext l b
    simp only [hTdef, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact coeff_single_one_eq_constantCoeff_formalPartialDeriv b _
  have hτ0 : (fun m => constantCoeff (τ m)) = a := funext hτa
  have hw : ∀ b, g (coeff (Finsupp.single b 1) F) = ∑ l, Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F) * T l b := by
    intro b
    have h1 : g (coeff (Finsupp.single b 1) F) = coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) := by
      rw [hcmp, coeff_map]; rfl
    rw [h1, coeff_single_one_eq_constantCoeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hadm hρ0 hρ1 hF b, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, FiberSystems.GenericTaylorFiberSystem.constantCoeff_comp, hτ0, ← coeff_single_one_eq_constantCoeff_formalPartialDeriv]; rfl
  exact norm_le_of_norm_vecMul_le T hT hdet (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)) (norm_nonneg _)
    (fun b => by rw [← hw b, norm_apply_eq_of_trivialOnGraded hg]; exact hi b) l

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

end DeterminantNormBounds

section SubstPowVarExponent

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {R : Type u} [CommRing R] {n : ℕ} (p : ℕ) (i : Fin n)

noncomputable def substPowVar : Fin n → MvPowerSeries (Fin n) R := fun m => if m = i then X m ^ p else X m

noncomputable def substPowVarExponent (J : Fin n →₀ ℕ) : Fin n →₀ ℕ := J + Finsupp.single i ((p - 1) * J i)

variable {p i}

lemma substPowVarExponent_apply (hp : 1 ≤ p) (J : Fin n →₀ ℕ) (t : Fin n) :
    substPowVarExponent p i J t = if t = i then p * J i else J t := by
  classical
  simp only [substPowVarExponent, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · subst h2; have : p = (p - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

lemma substPowVarExponent_injective (hp : 1 ≤ p) : Function.Injective (substPowVarExponent (n := n) p i) := by
  intro J J' h
  ext t
  have := congrArg (fun K => K t) h
  simp only [substPowVarExponent_apply hp] at this
  by_cases ht : t = i
  · subst ht; simp only [if_pos rfl] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · simpa [if_neg ht] using this

lemma hasSubst_substPowVar (hp : 1 ≤ p) : HasSubst (substPowVar (R := R) p i) := by
  apply hasSubst_of_constantCoeff_zero
  intro m; simp only [substPowVar]; split_ifs
  · rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  · exact constantCoeff_X m

lemma constantCoeff_substPowVar (hp : 1 ≤ p) (m : Fin n) : constantCoeff (substPowVar (R := R) p i m) = 0 := by
  simp only [substPowVar]; split_ifs
  · rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  · exact constantCoeff_X m

lemma substPowVar_pow_eq_monomial (hp : 1 ≤ p) (s : Fin n) (e : ℕ) :
    substPowVar (R := R) p i s ^ e = monomial (Finsupp.single s (if s = i then p * e else e)) 1 := by
  simp only [substPowVar]; split_ifs
  · rw [← pow_mul, X_pow_eq]
  · rw [X_pow_eq]

lemma prod_substPowVar_pow_eq_monomial (hp : 1 ≤ p) (d : Fin n →₀ ℕ) :
    (d.prod fun s e => substPowVar (R := R) p i s ^ e) = monomial (substPowVarExponent p i d) 1 := by
  classical
  unfold Finsupp.prod
  simp_rw [substPowVar_pow_eq_monomial hp]
  rw [prod_monomial, Finset.prod_const_one]
  refine congrArg (fun J => monomial J (1 : R)) ?_
  ext t
  rw [Finsupp.finsetSum_apply, substPowVarExponent_apply hp]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single t]
  · by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  · intro b _ hb; rw [if_neg hb]
  · intro ht; rw [Finsupp.notMem_support_iff] at ht; simp [ht]

lemma coeff_substPowVarExponent_subst_substPowVar (hp : 1 ≤ p) (G : MvPowerSeries (Fin n) R) (J : Fin n →₀ ℕ) :
    coeff (substPowVarExponent p i J) (subst (substPowVar p i) G) = coeff J G := by
  classical
  rw [coeff_subst (hasSubst_substPowVar hp)]
  simp_rw [prod_substPowVar_pow_eq_monomial hp, coeff_monomial]
  rw [finsum_eq_single _ J]
  · simp
  · intro d hd; rw [if_neg, smul_zero]; intro h; exact hd (substPowVarExponent_injective hp h).symm

lemma coeff_subst_substPowVar_eq_zero_of_ne (hp : 1 ≤ p) (G : MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ)
    (hK : ∀ J, substPowVarExponent p i J ≠ K) : coeff K (subst (substPowVar (R := R) p i) G) = 0 := by
  classical
  rw [coeff_subst (hasSubst_substPowVar (R := R) hp)]
  simp_rw [prod_substPowVar_pow_eq_monomial hp, coeff_monomial]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (Ne.symm (hK d)), smul_zero]

lemma substPowVarExponent_apply_self (hp : 1 ≤ p) (J : Fin n →₀ ℕ) : substPowVarExponent p i J i = p * J i := by
  rw [substPowVarExponent_apply hp, if_pos rfl]

lemma exists_substPowVarExponent_eq_of_dvd (hp : 1 ≤ p) (K : Fin n →₀ ℕ) (hK : p ∣ K i) : ∃ J, substPowVarExponent p i J = K := by
  classical
  refine ⟨K.update i (K i / p), ?_⟩
  ext t
  rw [substPowVarExponent_apply hp]
  by_cases ht : t = i
  · subst ht; rw [if_pos rfl, Finsupp.update_apply, if_pos rfl]; exact Nat.mul_div_cancel' hK
  · rw [if_neg ht, Finsupp.update_apply, if_neg ht]

lemma substPowVarExponent_ne_of_not_dvd (hp : 1 ≤ p) (K : Fin n →₀ ℕ) (hK : ¬ p ∣ K i) (J : Fin n →₀ ℕ) :
    substPowVarExponent p i J ≠ K := by
  intro h; apply hK; rw [← h, substPowVarExponent_apply_self hp]; exact dvd_mul_right p _

lemma substPowVarExponent_ne_single_one (hp : 2 ≤ p) (J : Fin n →₀ ℕ) : substPowVarExponent p i J ≠ Finsupp.single i 1 := by
  apply substPowVarExponent_ne_of_not_dvd (by omega)
  rw [Finsupp.single_eq_same]; intro h; exact absurd (Nat.le_of_dvd one_pos h) (by omega)

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

end SubstPowVarExponent

section NthRoot

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

noncomputable def nthRoot (p : ℕ) (hp : 0 < p) [IsAlgClosed P] (x : P) : P :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x hp)

lemma nthRoot_pow {p : ℕ} (hp : 0 < p) [IsAlgClosed P] (x : P) : nthRoot p hp x ^ p = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)

lemma norm_nthRoot_le_max {p : ℕ} (hp : 0 < p) [IsAlgClosed P] (x : P) {S : ℝ} (hS : ‖x‖ ≤ S) :
    ‖nthRoot p hp x‖ ≤ max 1 S := by
  by_cases h : ‖nthRoot p hp x‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hle : ‖nthRoot p hp x‖ ≤ ‖nthRoot p hp x‖ ^ p := le_self_pow₀ h.le (by omega)
    rw [← norm_pow, nthRoot_pow] at hle
    exact hle.trans (hS.trans (le_max_right _ _))

lemma exists_smul_eq_of_dvd {p : ℕ} (hp : 0 < p) (K : Fin n →₀ ℕ) (hK : ∀ l, p ∣ K l) :
    ∃ J, p • J = K := by
  refine ⟨Finsupp.mapRange (fun x => x / p) (by simp) K, ?_⟩
  ext l
  simp [Nat.mul_div_cancel' (hK l)]

lemma substPowVarExponent_single_self (p : ℕ) (hp : 1 ≤ p) (i : Fin n) : substPowVarExponent p i (Finsupp.single i 1) = p • Finsupp.single i 1 := by
  classical
  ext t
  rw [substPowVarExponent_apply hp]
  by_cases ht : t = i
  · subst ht
    simp
  · simp [ht, Finsupp.single_apply, Ne.symm ht]

variable {p : ℕ} [Fact p.Prime] [CharP P p] {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {i : Fin n}
  {c0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

lemma coeff_subst_eq_zero_of_not_dvd_of_pow_eq (hg : g ^ p = subst (substPowVar p i) (subst c0 F)) (J : Fin n →₀ ℕ) (l : Fin n) (hl : l ≠ i)
    (hJ : ¬ p ∣ J l) : coeff J (subst c0 F) = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [← coeff_substPowVarExponent_subst_substPowVar hp1, ← hg]
  apply coeff_pow_eq_zero_of_not_dvd p g (i := l)
  rwa [substPowVarExponent_apply hp1, if_neg hl]

lemma coeff_single_subst_eq_pow_of_pow_eq (hg : g ^ p = subst (substPowVar p i) (subst c0 F)) :
    coeff (Finsupp.single i 1) (subst c0 F) = coeff (Finsupp.single i 1) g ^ p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [← coeff_substPowVarExponent_subst_substPowVar hp1, ← hg, substPowVarExponent_single_self p hp1, coeff_smul_pow]

lemma norm_coeff_subst_le_of_not_dvd {k : Type u} [Field k] [Algebra k P] [CharP k p] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hc0 : ∀ m, CoeffNormLeOne (c0 m) ∧ constantCoeff (c0 m) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hHN : ∀ l I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)‖ ≤ B) (J : Fin n →₀ ℕ) (hJ : ¬ p ∣ J i) :
    ‖coeff J (subst c0 F)‖ ≤ B := by
  classical
  have : CompleteSpace P := FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  have hJi : 1 ≤ J i := by
    rcases Nat.eq_zero_or_pos (J i) with h | h
    · exact absurd (h ▸ dvd_zero p) hJ
    · exact h
  set K := J - Finsupp.single i 1 with hK
  have hKJ : K + Finsupp.single i 1 = J := by
    apply tsub_add_cancel_of_le
    intro t
    by_cases ht : t = i
    · subst ht
      simpa using hJi
    · simp [Finsupp.single_apply, Ne.symm ht]
  have hKi : K i + 1 = J i := by
    have := congrArg (fun L => L i) hKJ
    simpa using this
  have hcoef : coeff K (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (subst c0 F)) = ((J i : ℕ) : P) * coeff J (subst c0 F) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, hKJ, hKi]
  have hnorm : ‖((J i : ℕ) : P)‖ = 1 := by
    have h1 : ((J i : ℕ) : P) = algebraMap k P ((J i : ℕ) : k) := by rw [map_natCast]
    rw [h1]
    apply hP.triv
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact hJ
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c0 := fun m => ⟨(hc0 m).1, by rw [(hc0 m).2, norm_zero]⟩
  have h0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have hpd := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hadm le_rfl zero_lt_one hF i
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0] at hpd
  have key : ‖coeff K (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (subst c0 F))‖ ≤ B := by
    rw [hpd, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun j _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hB zero_le_one
      (norm_coeff_subst_le h0 (fun m => (hc0 m).1) hB (hHN j))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hc0 j).1 i) K
    simpa using h2
  rw [hcoef, norm_mul, hnorm, one_mul] at key
  exact key

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

end NthRoot

section PowNormalForm

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}
  {p : ℕ} [Fact p.Prime] [CharP P p] {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {i : Fin n}
  {c0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

lemma hasBoundedCoeffs_subst {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c f) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨max S 0, norm_coeff_subst_le (fun m => (hc m).2) (fun m => (hc m).1) (le_max_right _ _)
    (fun I => (hS I).trans (le_max_left _ _))⟩

theorem exists_subst_eq_smul_X_add_pow {k : Type u} [Field k] [Algebra k P] [CharP k p] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hHN : ∀ l I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)‖ ≤ ‖coeff (Finsupp.single i 1) F‖)
    (hc0 : ∀ m, CoeffNormLeOne (c0 m) ∧ constantCoeff (c0 m) = 0) (hdet : ‖(linearPartMatrix c0).det‖ = 1)
    (hg : g ^ p = subst (substPowVar p i) (subst c0 F)) (hgi : coeff (Finsupp.single i 1) g ≠ 0) :
    ∃ (c1 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (κ : P) (G1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P),
      (∀ m, CoeffNormLeOne (c1 m) ∧ constantCoeff (c1 m) = 0) ∧ ‖(linearPartMatrix c1).det‖ = 1 ∧ κ ≠ 0 ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G1 ∧
      subst c1 F = κ • X i + G1 ^ p := by
  classical
  have : IsAlgClosed P := hP.ac
  have hpp : p.Prime := Fact.out
  have hp0 : 0 < p := hpp.pos
  have hp2 : 2 ≤ p := hpp.two_le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  set F0 := subst c0 F with hF0
  set κ := coeff (Finsupp.single i 1) F0 with hκdef
  have hκ0 : κ ≠ 0 := by rw [hκdef, coeff_single_subst_eq_pow_of_pow_eq hg]; exact pow_ne_zero _ hgi
  have hnot1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd one_pos h) (by omega)
  have hκF : ‖coeff (Finsupp.single i 1) F‖ ≤ ‖κ‖ := by
    refine norm_le_of_norm_vecMul_le (linearPartMatrix c0) (fun j l => (hc0 j).1 _) hdet (fun j => coeff (Finsupp.single j 1) F)
      (norm_nonneg κ) (fun b => ?_) i
    have : ∑ l, coeff (Finsupp.single l 1) F * linearPartMatrix c0 l b = coeff (Finsupp.single b 1) F0 := by
      rw [hF0, coeff_single_one_subst h0c0]; rfl
    rw [this]
    by_cases hb : b = i
    · rw [hb]
    · rw [coeff_subst_eq_zero_of_not_dvd_of_pow_eq hg (Finsupp.single b 1) b hb (by simpa using hnot1), norm_zero]; exact norm_nonneg _
  have hE : ∀ J, ¬ p ∣ J i → ‖coeff J F0‖ ≤ ‖κ‖ := fun J hJ =>
    norm_coeff_subst_le_of_not_dvd hP hF hc0 (norm_nonneg _) (fun l I => (hHN l I).trans hκF) J hJ
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ I, ‖coeff I F0‖ ≤ S := by
    obtain ⟨S, hS⟩ := hasBoundedCoeffs_subst hc0 hF
    exact ⟨max S 0, le_max_right _ _, fun I => (hS I).trans (le_max_left _ _)⟩
  let Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun J => if p ∣ J i then coeff J F0 else 0
  have hQc : ∀ J, coeff J Q = if p ∣ J i then coeff J F0 else 0 := fun J => rfl
  let G0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun J => nthRoot p hp0 (coeff (p • J) F0)
  have hG0c : ∀ J, coeff J G0 = nthRoot p hp0 (coeff (p • J) F0) := fun J => rfl
  have hG0 : G0 ^ p = Q := by
    ext K
    by_cases hall : ∀ l, p ∣ K l
    · obtain ⟨J, rfl⟩ := exists_smul_eq_of_dvd hp0 K hall
      rw [coeff_smul_pow, hG0c, nthRoot_pow, hQc, if_pos (hall i)]
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      rw [coeff_pow_eq_zero_of_not_dvd p G0 hl, hQc]
      by_cases hKi : p ∣ K i
      · rw [if_pos hKi]
        have hli : l ≠ i := by rintro rfl; exact hl hKi
        exact (coeff_subst_eq_zero_of_not_dvd_of_pow_eq hg K l hli hl).symm
      · rw [if_neg hKi]
  have hG0b : ∀ J, ‖coeff J G0‖ ≤ max 1 S := fun J => norm_nthRoot_le_max hp0 _ (hS _)
  set R := F0 - Q with hR
  have hRc : ∀ J, coeff J R = if p ∣ J i then 0 else coeff J F0 := by
    intro J; rw [hR, map_sub, hQc]; split_ifs <;> simp
  set φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := κ⁻¹ • R with hφ
  have hφc : ∀ J, coeff J φ = κ⁻¹ * coeff J R := fun J => by rw [hφ, coeff_smul]
  have hφint : CoeffNormLeOne φ := by
    intro J; rw [hφc, hRc]
    split_ifs with hJ
    · simp
    · rw [norm_mul, norm_inv]
      calc ‖κ‖⁻¹ * ‖coeff J F0‖ ≤ ‖κ‖⁻¹ * ‖κ‖ := mul_le_mul_of_nonneg_left (hE J hJ) (by positivity)
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hκ0)
  have hφ0 : constantCoeff φ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφc, hRc, if_pos (by simp), mul_zero]
  have hφlin : ∀ l, coeff (Finsupp.single l 1) φ = if l = i then 1 else 0 := by
    intro l; rw [hφc, hRc]
    by_cases hl : l = i
    · subst hl; rw [if_neg (by simpa using hnot1), if_pos rfl, ← hκdef, inv_mul_cancel₀ hκ0]
    · rw [if_pos (by simp [Finsupp.single_apply, hl]), if_neg hl, mul_zero]
  let χ0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun l => if l = i then φ else X l
  have hχ0 : ∀ l, CoeffNormLeOne (χ0 l) ∧ constantCoeff (χ0 l) = 0 := by
    intro l; by_cases hl : l = i
    · simp only [χ0, if_pos hl]; exact ⟨hφint, hφ0⟩
    · simp only [χ0, if_neg hl]; exact ⟨coeffNormLeOne_X l, constantCoeff_X l⟩
  have hlinχ0 : linearPartMatrix χ0 = 1 := by
    ext l m
    simp only [linearPartMatrix, Matrix.of_apply, Matrix.one_apply, χ0]
    by_cases hl : l = i
    · subst hl; rw [if_pos rfl, hφlin]; simp only [eq_comm]
    · rw [if_neg hl, coeff_X]
      by_cases hm : l = m
      · subst hm; simp
      · rw [if_neg hm, if_neg]; intro h; exact hm (Finsupp.single_left_injective one_ne_zero h).symm
  obtain ⟨χ, hχ, hχχ0, -, hLL⟩ := exists_subst_inverse_of_norm_det_eq_one χ0 hχ0 (by rw [hlinχ0, Matrix.det_one, norm_one])
  have hlinχ : linearPartMatrix χ = 1 := by rwa [hlinχ0, one_mul] at hLL
  have hχφ : subst χ φ = X i := by have := hχχ0 i; simpa [χ0] using this
  have h0χ : ∀ m, constantCoeff (χ m) = 0 := fun m => (hχ m).2
  refine ⟨fun l => subst χ (c0 l), κ, subst χ G0, fun l => ⟨coeffNormLeOne_subst h0χ (fun m => (hχ m).1)
    (hc0 l).1, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero h0χ) h0χ (h0c0 l)⟩, ?_, hκ0,
    hasBoundedCoeffs_subst hχ ⟨max 1 S, hG0b⟩, ?_⟩
  · have : linearPartMatrix (fun l => subst χ (c0 l)) = linearPartMatrix c0 * linearPartMatrix χ := by
      ext l m; simp only [linearPartMatrix, Matrix.of_apply, Matrix.mul_apply]; rw [coeff_single_one_subst h0χ]
    rw [this, hlinχ, mul_one, hdet]
  · have hdec : F0 = G0 ^ p + κ • φ := by
      rw [hG0, hφ, smul_smul, mul_inv_cancel₀ hκ0, one_smul, hR]; ring
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero h0c0) (hasSubst_of_constantCoeff_eq_zero h0χ), ← hF0, hdec,
      ← substAlgHom_apply (hasSubst_of_constantCoeff_eq_zero h0χ), map_add, map_pow, map_smul, substAlgHom_apply,
      substAlgHom_apply, hχφ, add_comm]

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

end PowNormalForm
