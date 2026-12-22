module

public import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section MonomialExpansion

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p] [PerfectRing P p]

noncomputable def toFinsuppExponent (I : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

@[simp] lemma toFinsuppExponent_apply (I : Fin j → Fin p) (m : Fin j) : toFinsuppExponent I m = (I m : ℕ) := rfl

noncomputable def monomialX (I : Fin j → Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := ∏ m, X m ^ (I m : ℕ)

lemma monomialX_eq_monomial (I : Fin j → Fin p) : (monomialX I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = monomial (toFinsuppExponent I) 1 := by
  classical
  unfold monomialX
  simp_rw [X_pow_eq]
  have key : ∀ s : Finset (Fin j),
      (∏ m ∈ s, (monomial (Finsupp.single m (I m : ℕ)) (1 : P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
        monomial (∑ m ∈ s, Finsupp.single m (I m : ℕ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, monomial_mul_monomial, Finset.sum_insert ha, one_mul]
  have hs : ∑ m, Finsupp.single m (I m : ℕ) = toFinsuppExponent I := by
    ext m
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [key, hs]

lemma norm_coeff_expand_le {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {C : ℝ} (hC : 0 ≤ C) (hh : ∀ K, ‖coeff K h‖ ≤ C) (L : Fin j →₀ ℕ) :
    ‖coeff L (expand p hp.out.ne_zero h)‖ ≤ C := by
  by_cases hd : ∀ m, p ∣ L m
  · have hL : L = p • (Finsupp.equivFunOnFinite.symm fun m => L m / p) := by
      ext m
      simp [Nat.mul_div_cancel' (hd m)]
    rw [hL, coeff_expand_smul]
    exact hh _
  · push Not at hd
    obtain ⟨m, hm⟩ := hd
    rw [coeff_expand_of_not_dvd p hp.out.ne_zero h hm, norm_zero]
    exact hC

theorem exists_eq_sum_monomialX_mul_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ a : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (a I) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧ f = ∑ I, monomialX I * a I ^ p := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : ExpChar P p := ExpChar.prime hp.out
  let h : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I K => coeff (toFinsuppExponent I + p • K) f
  have hh : ∀ I K, coeff K (h I) = coeff (toFinsuppExponent I + p • K) f := fun I K => rfl
  let a : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => map ((frobeniusEquiv P p).symm : P →+* P) (h I)
  have hpow : ∀ I, a I ^ p = expand p hp0 (h I) := by
    intro I
    rw [← map_frobenius_expand p hp0 (f := a I), map_expand, map_map]
    have hc : (frobenius P p).comp ((frobeniusEquiv P p).symm : P →+* P) = RingHom.id P := by
      ext x
      exact frobenius_apply_frobeniusEquiv_symm P p x
    rw [hc, map_id]
    rfl
  have hS : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hb : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a I) := by
    intro I
    refine ⟨max 1 (Desingularization.NonarchimedeanAnalysis.supNorm f), fun K => ?_⟩
    set y := (frobeniusEquiv P p).symm (coeff K (h I))
    have hy : coeff K (a I) = y := by simp [a, coeff_map, y]
    rw [hy]
    by_cases h1 : ‖y‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      refine le_trans ?_ (le_max_right _ _)
      have hyp : ‖y‖ ^ p = ‖coeff K (h I)‖ := by
        rw [← norm_pow]
        congr 1
        exact frobeniusEquiv_symm_pow_p P p _
      calc ‖y‖ ≤ ‖y‖ ^ p := le_self_pow₀ h1.le hp0
        _ = _ := hyp
        _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _
  refine ⟨a, fun I => ⟨hb I, ?_⟩, ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hb I), hpow]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hS (norm_coeff_expand_le hS (fun K => by rw [hh]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _))
  · ext J
    rw [map_sum]
    simp_rw [hpow, monomialX_eq_monomial, coeff_monomial_mul]
    let I₀ : Fin j → Fin p := fun m => ⟨J m % p, Nat.mod_lt _ hp.out.pos⟩
    let K₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => J m / p
    have hJ : toFinsuppExponent I₀ + p • K₀ = J := by
      ext m
      simp [I₀, K₀, Nat.mod_add_div]
    rw [Finset.sum_eq_single I₀]
    · have hle : toFinsuppExponent I₀ ≤ J := by
        rw [← hJ]
        exact le_self_add
      rw [if_pos hle, one_mul]
      have hsub : J - toFinsuppExponent I₀ = p • K₀ := by rw [← hJ, add_tsub_cancel_left]
      rw [hsub, coeff_expand_smul, hh, hJ]
    · intro I _ hI
      split_ifs with hle
      · have hex : ∃ m, ¬ p ∣ (J - toFinsuppExponent I) m := by
          by_contra hc
          push Not at hc
          apply hI
          funext m
          apply Fin.ext
          have h1 := hc m
          rw [Finsupp.tsub_apply, toFinsuppExponent_apply] at h1
          have h2 : (I m : ℕ) ≤ J m := by
            have := hle m
            simpa using this
          have h3 : (I m : ℕ) < p := (I m).2
          show (I m : ℕ) = J m % p
          have h4 : (I m : ℕ) % p = J m % p := (Nat.modEq_iff_dvd' h2).mpr h1
          rwa [Nat.mod_eq_of_lt h3] at h4
        obtain ⟨m, hm⟩ := hex
        rw [coeff_expand_of_not_dvd p hp0 _ hm, mul_zero]
      · rfl
    · intro h'
      exact absurd (Finset.mem_univ _) h'

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end MonomialExpansion

section CoeffClose

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := fun I => by
  classical
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma hasIntegralCoeffs_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_one]; split_ifs <;> simp

lemma hasIntegralCoeffs_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact hasIntegralCoeffs_mul ih hf

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

def CoeffClose (ε : ℝ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ I, ‖coeff I (f - g)‖ ≤ ε

lemma coeffClose_refl {ε : ℝ} (hε : 0 ≤ ε) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : CoeffClose ε f f := fun I => by simpa using hε

lemma CoeffClose.mul {ε : ℝ} {f f' g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hε : 0 ≤ ε) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g')
    (h1 : CoeffClose ε f f') (h2 : CoeffClose ε g g') : CoeffClose ε (f * g) (f' * g') := fun I => by
  classical
  have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hε hf h2 I
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hε zero_le_one h1 hg' I

lemma CoeffClose.pow {ε : ℝ} {f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hε : 0 ≤ ε) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hf' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f')
    (h : CoeffClose ε f f') (n : ℕ) : CoeffClose ε (f ^ n) (f' ^ n) := by
  induction n with
  | zero => simpa using coeffClose_refl hε (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  | succ n ih => rw [pow_succ, pow_succ]; exact CoeffClose.mul hε (hasIntegralCoeffs_pow hf n) hf' ih h

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : Fin j) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single s n) = τ s ^ n := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma hasIntegralCoeffs_monomialSubst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero]; exact hasIntegralCoeffs_one
  · intro s n I _ _ ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single]; exact hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hτ s) n) ih

lemma coeffClose_monomialSubst {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hτ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' m)) (h : ∀ m, CoeffClose ε (τ m) (τ' m)) (I : Fin j →₀ ℕ) :
    CoeffClose ε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ' I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero]; exact coeffClose_refl hε _
  · intro s n I _ _ ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single, monomialSubst_single]
    exact CoeffClose.mul hε (hasIntegralCoeffs_pow (hτ s) n) (hasIntegralCoeffs_monomialSubst hτ' I) (CoeffClose.pow hε (hτ s) (hτ' s) (h s) n) ih

lemma norm_coeff_comp_sub_comp_le [CompleteSpace P] {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hτ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ') (h : ∀ m, CoeffClose ε (τ m) (τ' m))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' f)‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← Summable.tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ' hρ0 hρ1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  have := coeffClose_monomialSubst hε (fun m => (hτ m).1) (fun m => (hτ' m).1) h I J
  rwa [map_sub] at this

lemma isAdmissibleSubst_X {ρ : ℝ} (hρ0 : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
  ⟨hasIntegralCoeffs_X m, by simpa using hρ0⟩

lemma norm_coeff_comp_sub_self_le [CompleteSpace P] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hd : ∀ m, CoeffClose ρ (δ m) (X m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f)‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have := norm_coeff_comp_sub_comp_le hρ0 hρ1 hρ0 hδ (isAdmissibleSubst_X hρ0) hd hf J
  rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self] at this

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def toGaussField (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : G.E := G.ψ ⟨f, (G.O_eq f).2 hf⟩

lemma norm_toGaussField {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖toGaussField G f hf‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := G.iso _

lemma toGaussField_X (m : Fin j) : toGaussField G (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) = G.ψ (G.u m) :=
  congrArg G.ψ (Subtype.ext (G.u_eq m).symm)

lemma toGaussField_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    toGaussField G (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = toGaussField G f hf - toGaussField G g hg := by
  unfold toGaussField; rw [← map_sub]; rfl

lemma toGaussField_congr {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : f = g) : toGaussField G f hf = toGaussField G g hg := by
  subst h; rfl

lemma toGaussField_coe (f : G.O) : toGaussField G (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ((G.O_eq f).1 f.2) = G.ψ f := rfl

lemma charP_field [hp : Fact p.Prime] [CharP P p] : CharP G.E p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : ((p : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
    rw [SubringClass.coe_natCast, ← map_natCast (C : P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), CharP.cast_eq_zero, map_zero]
  rw [← map_natCast G.ψ, show (p : G.O) = 0 from Subtype.ext h0, map_zero]

end

section
variable {σ : Type} {E : Type u} [CommRing E]

lemma coeff_single_one_mul [DecidableEq σ] (b : σ) (F H : MvPowerSeries σ E) :
    coeff (Finsupp.single b 1) (F * H) =
      constantCoeff F * coeff (Finsupp.single b 1) H + coeff (Finsupp.single b 1) F * constantCoeff H := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end CoeffClose

section LinearTaylorSubPderiv

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma mem_boundedSubalgebra_of_hasBoundedCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : f ∈ G.O := (G.O_eq f).2 hf
lemma hasBoundedCoeffs_of_mem_boundedSubalgebra (g : G.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 g.2

lemma formalPartialDeriv_X (b m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if b = m then 1 else 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_X]; split_ifs <;> simp_all

noncomputable def linearTaylorSubPderiv (b : Fin j) : G.O →+ G.E where
  toFun g := coeff (Finsupp.single b 1) (G.taylor (G.ψ g)) -
    G.ψ ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩
  map_zero' := by
    have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((0 : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G 0) b)⟩ : G.O) = 0 :=
      Subtype.ext (by ext I; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv])
    rw [this]; simp
  map_add' g h := by
    have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((g + h : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (g + h)) b)⟩ : G.O) =
        ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩ + ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b h, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G h) b)⟩ :=
      Subtype.ext (by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add])
    simp only [this, map_add]; ring

lemma linearTaylorSubPderiv_apply (b : Fin j) (g : G.O) : linearTaylorSubPderiv G b g = coeff (Finsupp.single b 1) (G.taylor (G.ψ g)) -
    G.ψ ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩ := rfl

lemma linearTaylorSubPderiv_mul (b : Fin j) (g h : G.O) : linearTaylorSubPderiv G b (g * h) = G.ψ g * linearTaylorSubPderiv G b h + G.ψ h * linearTaylorSubPderiv G b g := by
  classical
  rw [linearTaylorSubPderiv_apply, linearTaylorSubPderiv_apply, linearTaylorSubPderiv_apply, map_mul, map_mul, coeff_single_one_mul, G.constantCoeff_taylor, G.constantCoeff_taylor]
  have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((g * h : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (g * h)) b)⟩ : G.O) =
      g * ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b h, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G h) b)⟩ + h * ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩ :=
    Subtype.ext (by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul])
  rw [this, map_add, map_mul, map_mul]; ring

lemma linearTaylorSubPderiv_one (b : Fin j) : linearTaylorSubPderiv G b 1 = 0 := by
  have h := linearTaylorSubPderiv_mul G b 1 1
  simp only [mul_one, one_mul, map_one] at h
  linear_combination -1 * h

lemma linearTaylorSubPderiv_pow_succ (b : Fin j) (g : G.O) (n : ℕ) :
    linearTaylorSubPderiv G b (g ^ (n + 1)) = ((n : G.E) + 1) * G.ψ g ^ n * linearTaylorSubPderiv G b g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, linearTaylorSubPderiv_mul, ih, map_pow]; push_cast; ring

lemma linearTaylorSubPderiv_pow_of_eq_zero (b : Fin j) {g : G.O} (hg : linearTaylorSubPderiv G b g = 0) (n : ℕ) : linearTaylorSubPderiv G b (g ^ n) = 0 := by
  cases n with
  | zero => rw [pow_zero]; exact linearTaylorSubPderiv_one G b
  | succ n => rw [linearTaylorSubPderiv_pow_succ, hg, mul_zero]

lemma linearTaylorSubPderiv_pow_char [hp : Fact p.Prime] [CharP P p] (b : Fin j) (g : G.O) : linearTaylorSubPderiv G b (g ^ p) = 0 := by
  have := charP_field G
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have e : g ^ p = g ^ (n + 1) := congrArg (fun k => g ^ k) hn
  rw [e, linearTaylorSubPderiv_pow_succ]
  have h0 : ((n : G.E) + 1) = 0 := by
    have h := CharP.cast_eq_zero G.E p
    have e2 : ((p : ℕ) : G.E) = ((n + 1 : ℕ) : G.E) := congrArg (fun k : ℕ => (k : G.E)) hn
    rw [e2] at h; push_cast at h; exact h
  rw [h0, zero_mul, zero_mul]

lemma linearTaylorSubPderiv_coordinate (b m : Fin j) : linearTaylorSubPderiv G b (G.u m) = 0 := by
  classical
  rw [linearTaylorSubPderiv_apply, G.taylor_coordinate, map_add, coeff_C, if_neg (by simp [Finsupp.single_eq_zero]), zero_add, coeff_X]
  have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((G.u m : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (G.u m)) b)⟩ : G.O) =
      if b = m then 1 else 0 := by
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (G.u m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [G.u_eq, formalPartialDeriv_X]; split_ifs <;> simp
  rw [this]
  by_cases h : b = m
  · subst h; simp
  · rw [if_neg h, if_neg (by rw [Finsupp.single_left_inj one_ne_zero]; exact h)]; simp

theorem coeff_single_one_taylor_toGaussField [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (b : Fin j) : coeff (Finsupp.single b 1) (G.taylor (toGaussField G f hf)) = toGaussField G (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hf b) := by
  classical
  obtain ⟨a, ha, hdec⟩ := exists_eq_sum_monomialX_mul_pow (p := p) hf
  let g : G.O := ⟨f, mem_boundedSubalgebra_of_hasBoundedCoeffs G hf⟩
  let xo : (Fin j → Fin p) → G.O := fun I => ∏ m, G.u m ^ (I m : ℕ)
  let ao : (Fin j → Fin p) → G.O := fun I => ⟨a I, mem_boundedSubalgebra_of_hasBoundedCoeffs G (ha I).1⟩
  have hg : g = ∑ I, xo I * ao I ^ p := by
    apply Subtype.ext
    simp only [g, xo, ao, AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finset_prod, G.u_eq]
    rw [hdec]; rfl
  have hxo : ∀ I, linearTaylorSubPderiv G b (xo I) = 0 := by
    intro I
    simp only [xo]
    induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact linearTaylorSubPderiv_one G b
    | insert m s hm ih =>
      rw [Finset.prod_insert hm, linearTaylorSubPderiv_mul, ih, linearTaylorSubPderiv_pow_of_eq_zero G b (linearTaylorSubPderiv_coordinate G b m)]; ring
  have hD : linearTaylorSubPderiv G b g = 0 := by
    rw [hg, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [linearTaylorSubPderiv_mul, hxo, linearTaylorSubPderiv_pow_char]; ring
  have := hD; rw [linearTaylorSubPderiv_apply] at this
  exact sub_eq_zero.1 this

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end LinearTaylorSubPderiv

section TaylorSubConst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {E : Type u} [NormedField E]

lemma hasOrderAtLeast_zero (n : ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (0 : MvPowerSeries (Fin j) E) := fun _ _ => by simp

lemma hasOrderAtLeast_sum {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries (Fin j) E) (n : ℕ)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (f i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasOrderAtLeast_one_iff_constantCoeff_eq_zero (g : MvPowerSeries (Fin j) E) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g ↔ constantCoeff g = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h J hJ
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_forall_hasOrderAtLeast (g : MvPowerSeries (Fin j) E) (h : ∀ n, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) : g = 0 := by
  ext J; exact h (J.degree + 1) J (Nat.lt_succ_self _)

lemma norm_sum_le_of_forall_norm_le [IsUltrametricDist E] {ι : Type} (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def coordMonomial (I : Fin j → Fin p) : G.O := ∏ m, G.u m ^ (I m : ℕ)

lemma exists_eq_sum_coordMonomial_mul_pow [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] (g : G.O) :
    ∃ ao : (Fin j → Fin p) → G.O,
    (∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (ao I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ g = ∑ I, coordMonomial G I * ao I ^ p := by
  classical
  obtain ⟨a, ha, hdec⟩ := exists_eq_sum_monomialX_mul_pow (p := p) (hasBoundedCoeffs_of_mem_boundedSubalgebra G g)
  refine ⟨fun I => ⟨a I, mem_boundedSubalgebra_of_hasBoundedCoeffs G (ha I).1⟩, fun I => (ha I).2, ?_⟩
  apply Subtype.ext
  simp only [coordMonomial, AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finset_prod, G.u_eq]
  exact hdec

lemma apply_coordMonomial_eq_of_apply_coordinate_eq {R : Type*} [CommRing R] (φ₁ φ₂ : G.O →+* R) (h : ∀ m, φ₁ (G.u m) = φ₂ (G.u m))
    (I : Fin j → Fin p) : φ₁ (coordMonomial G I) = φ₂ (coordMonomial G I) := by
  simp [coordMonomial, map_prod, map_pow, h]

variable {ρ : ℝ} {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

noncomputable def compRingHom (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : G.O →+* G.O where
  toFun g := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hδ hρ0 hρ1.le (hasBoundedCoeffs_of_mem_boundedSubalgebra G g))⟩
  map_one' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one δ)
  map_mul' g h := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hδ hρ0 hρ1 (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) (hasBoundedCoeffs_of_mem_boundedSubalgebra G h))
  map_zero' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero δ)
  map_add' g h := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hδ hρ0 hρ1 (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) (hasBoundedCoeffs_of_mem_boundedSubalgebra G h))

lemma hasBoundedCoeffs_taylor (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor x) := ⟨‖x‖, G.norm_coeff_taylor_le x⟩

noncomputable def taylorBounded : G.O →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) G.E :=
  (G.taylor.comp G.ψ).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) G.E) fun g => hasBoundedCoeffs_taylor G (G.ψ g)

noncomputable def taylorSubConst (hδb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  fun m => G.taylor (toGaussField G (δ m) (hδb m)) - C (G.ψ (G.u m))

lemma isAdmissibleSubst_taylorSubConst (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hd : ∀ m, CoeffClose ρ (δ m) (X m)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (taylorSubConst G hδ.hasBoundedCoeffs) := by
  intro m
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 (hd m)
  have hsub : G.ψ (G.u m) = toGaussField G (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) := (toGaussField_X G m).symm
  have hc : toGaussField G (δ m) (hδ.hasBoundedCoeffs m) - G.ψ (G.u m) = toGaussField G (δ m - X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) := by
    rw [hsub, toGaussField_sub]
  constructor
  · intro I
    simp only [taylorSubConst]
    rw [map_sub, coeff_C]
    split_ifs with hI
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, hc, norm_toGaussField]; exact hs.trans hρ1.le
    · rw [sub_zero]
      exact (G.norm_coeff_taylor_le _ I).trans (by rw [norm_toGaussField]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m).1)
  · simp only [taylorSubConst]
    rw [map_sub, constantCoeff_C, G.constantCoeff_taylor, hc, norm_toGaussField]; exact hs

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  {ρ : ℝ} {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma hasIntegralCoeffs_coordMonomial (I : Fin j → Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coordMonomial G I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  simp only [coordMonomial, SubmonoidClass.coe_finset_prod, SubmonoidClass.coe_pow, G.u_eq]
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasIntegralCoeffs_one
  | insert m s hm ih => rw [Finset.prod_insert hm]; exact hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hasIntegralCoeffs_X m) _) ih

theorem comp_taylorSubConst_taylor_toGaussField (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hd : ∀ m, CoeffClose ρ (δ m) (X m))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorSubConst G hδ.hasBoundedCoeffs) (G.taylor (toGaussField G f hf)) =
      G.taylor (toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hδ hρ0 hρ1.le hf)) := by
  classical
  have hA := isAdmissibleSubst_taylorSubConst G hρ0 hρ1 hδ hd
  have hchar := charP_field G
  let A : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hA hρ0 hρ1).toRingHom.comp (taylorBounded G)
  let B : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := (G.taylor.comp G.ψ).comp (compRingHom G hδ hρ0 hρ1)
  have hAa : ∀ g : G.O, A g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorSubConst G hδ.hasBoundedCoeffs) (G.taylor (G.ψ g)) := fun g => rfl
  have hBa : ∀ g : G.O, B g = G.taylor (G.ψ (compRingHom G hδ hρ0 hρ1 g)) := fun g => rfl
  have hcmpO : ∀ g : G.O, ((compRingHom G hδ hρ0 hρ1 g : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g := fun g => rfl
  have hu : ∀ m, A (G.u m) = B (G.u m) := by
    intro m
    rw [hAa, hBa, G.taylor_coordinate, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    have : compRingHom G hδ hρ0 hρ1 (G.u m) = ⟨δ m, mem_boundedSubalgebra_of_hasBoundedCoeffs G (hδ.hasBoundedCoeffs m)⟩ := by
      apply Subtype.ext; rw [hcmpO, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    rw [this]; simp only [taylorSubConst]; rw [add_sub_cancel]; rfl
  let H₁ : G.O →+* G.E := (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E →+* G.E).comp A
  let H₂ : G.O →+* G.E := (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E →+* G.E).comp B
  have hH : ∀ m, H₁ (G.u m) = H₂ (G.u m) := fun m => by
    simp only [H₁, H₂, RingHom.comp_apply, hu m]
  have hz : ∀ m, ‖constantCoeff (taylorSubConst G hδ.hasBoundedCoeffs m)‖ ≤ ρ := fun m => (hA m).2
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => constantCoeff (taylorSubConst G hδ.hasBoundedCoeffs m)) := fun m => (hz m).trans_lt hρ1
  have hB1 : ∀ g : G.O, H₂ g = G.ψ (compRingHom G hδ hρ0 hρ1 g) := fun g => G.constantCoeff_taylor _
  have hA1 : ∀ g : G.O, H₁ g = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (taylorSubConst G hδ.hasBoundedCoeffs m)) (G.taylor (G.ψ g)) :=
    fun g => constantCoeff_comp hA hρ0 hρ1 (hasBoundedCoeffs_taylor G _)
  have b0 : ∀ g : G.O, ‖H₁ g - H₂ g‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro g
    have e1 : ‖H₁ g - G.ψ g‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      rw [hA1]
      have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖G.ψ g‖ 1 (G.taylor (G.ψ g) - C (G.ψ g)) := by
        intro J
        rw [map_sub, coeff_C]
        split_ifs with hJ
        · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]; positivity
        · rw [sub_zero]
          have : 1 - J.degree = 0 := by
            have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
            omega
          rw [this, pow_zero, mul_one]; exact G.norm_coeff_taylor_le _ J
      have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hz (norm_nonneg _) hfil
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (hasBoundedCoeffs_taylor G _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, pow_one, G.iso] at h1
      rw [mul_comm]; exact h1
    have e2 : ‖G.ψ g - H₂ g‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      rw [hB1, ← map_sub, G.iso]
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun J => ?_
      have := norm_coeff_comp_sub_self_le hρ0 hρ1 hδ hd (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) J
      show ‖coeff J ((g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g)‖ ≤ _
      rw [← neg_sub, map_neg, norm_neg]; exact this
    calc ‖H₁ g - H₂ g‖ = ‖(H₁ g - G.ψ g) + (G.ψ g - H₂ g)‖ := by ring_nf
      _ ≤ max ‖H₁ g - G.ψ g‖ ‖G.ψ g - H₂ g‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le e1 e2
  have bN : ∀ N (g : G.O), ‖H₁ g - H₂ g‖ ≤ ρ ^ (p ^ N) * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro N
    induction N with
    | zero => intro g; rw [pow_zero, pow_one]; exact b0 g
    | succ N ih =>
      intro g
      obtain ⟨ao, hao, hg⟩ := exists_eq_sum_coordMonomial_mul_pow G g
      have hx : ∀ I, H₁ (coordMonomial G I) = H₂ (coordMonomial G I) := apply_coordMonomial_eq_of_apply_coordinate_eq G H₁ H₂ hH
      have hsum : H₁ g - H₂ g = ∑ I, H₂ (coordMonomial G I) * (H₁ (ao I) - H₂ (ao I)) ^ p := by
        rw [hg, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hx, sub_pow_char, mul_sub]
      rw [hsum]
      refine norm_sum_le_of_forall_norm_le _ _ (mul_nonneg (pow_nonneg hρ0 _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun I _ => ?_
      rw [norm_mul, norm_pow]
      have hxn : ‖H₂ (coordMonomial G I)‖ ≤ 1 := by
        rw [hB1, G.iso, hcmpO]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hδ hρ0 hρ1.le (hasBoundedCoeffs_of_mem_boundedSubalgebra G _)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hasIntegralCoeffs_coordMonomial G I))
      have hi := ih (ao I)
      calc ‖H₂ (coordMonomial G I)‖ * ‖H₁ (ao I) - H₂ (ao I)‖ ^ p
          ≤ 1 * (ρ ^ (p ^ N) * Desingularization.NonarchimedeanAnalysis.supNorm (ao I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ^ p :=
            mul_le_mul hxn (pow_le_pow_left₀ (norm_nonneg _) hi p) (by positivity) zero_le_one
        _ = ρ ^ (p ^ (N + 1)) * Desingularization.NonarchimedeanAnalysis.supNorm (ao I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p := by rw [one_mul, mul_pow, ← pow_mul, pow_succ]
        _ ≤ ρ ^ (p ^ (N + 1)) * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
            mul_le_mul_of_nonneg_left (hao I) (pow_nonneg hρ0 _)
  have h0 : ∀ g : G.O, H₁ g = H₂ g := by
    intro g
    refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hρ0 hρ1 (A := Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) fun N => ?_)
    refine (bN N g).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self hp.out.one_lt).le) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  letI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) p :=
    charP_of_injective_algebraMap (algebraMap G.E (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)).injective p
  have sN : ∀ N (g : G.O), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (A g - B g) := by
    intro N
    induction N with
    | zero =>
      intro g; rw [pow_zero, hasOrderAtLeast_one_iff_constantCoeff_eq_zero, map_sub]; exact sub_eq_zero.2 (h0 g)
    | succ N ih =>
      intro g
      obtain ⟨ao, -, hg⟩ := exists_eq_sum_coordMonomial_mul_pow G g
      have hx : ∀ I, A (coordMonomial G I) = B (coordMonomial G I) := apply_coordMonomial_eq_of_apply_coordinate_eq G A B hu
      have hsum : A g - B g = ∑ I, B (coordMonomial G I) * (A (ao I) - B (ao I)) ^ p := by
        rw [hg, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hx, sub_pow_char, mul_sub]
      rw [hsum]
      refine hasOrderAtLeast_sum _ _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left ?_ _
      rw [pow_succ]; exact (ih (ao I)).pow p
  have key := eq_zero_of_forall_hasOrderAtLeast _ fun n J hJ =>
    sN n ⟨f, mem_boundedSubalgebra_of_hasBoundedCoeffs G hf⟩ J (lt_of_lt_of_le hJ (Nat.lt_pow_self hp.out.one_lt).le)
  exact sub_eq_zero.1 key

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end TaylorSubConst

section AdmissibleSubstAtZero

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma constantCoeff_eq_zero_of_isAdmissibleSubst_zero {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (m : Fin j) : constantCoeff (V m) = 0 :=
  norm_le_zero_iff.1 (h m).2

lemma isAdmissibleSubst_of_isAdmissibleSubst_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ V :=
  fun m => ⟨(h m).1, (h m).2.trans hρ0⟩

lemma comp_eq_subst_of_isAdmissibleSubst_zero {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp V f = subst V f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_eq_zero_of_isAdmissibleSubst_zero h) f

lemma constantCoeff_comp_of_isAdmissibleSubst_zero {V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp V f) = constantCoeff f := by
  rw [constantCoeff_comp h le_rfl zero_lt_one hf]
  have hz : (fun m => constantCoeff (V m)) = fun _ => (0 : Q) := funext (constantCoeff_eq_zero_of_isAdmissibleSubst_zero h)
  rw [hz, evalTsum_zero]

lemma eq_of_subst_eq_of_supNorm_subst_eq {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W)
    (hsup : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst W g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm g) {x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (hy : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y) (h : (subst W x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = subst W y) : x = y := by
  have hs : (subst W (x - y) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = 0 := by
    rw [subst_sub (hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isAdmissibleSubst_zero hW)), h, sub_self]
  have key := hsup _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx hy)
  rw [hs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at key
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx hy) key.symm)

lemma norm_constantCoeff_comp_le_of_isAdmissibleSubst_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {τ V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hτA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (a : Fin j) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a))‖ ≤ ρ := by
  rw [constantCoeff_comp hτA hρ0 hρ1 ((isAdmissibleSubst_of_isAdmissibleSubst_zero hρ0 hV).hasBoundedCoeffs a)]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 (V a) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_zero_of_isAdmissibleSubst_zero hV a, norm_zero]
      positivity
    · have hd : 1 - J.degree = 0 := by
        have hne : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [hd, pow_zero, mul_one]
      exact (hV a).1 J
  have key := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le (fun m => (hτA m).2) zero_le_one hfil
  simpa using key

theorem exists_isPolydiscAutomorphism_comp_eq_of_subst {V Wt τ B' T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 V) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hWt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 Wt)
    (hsup : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst Wt g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm g) (hjW : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt) ≠ 0)
    (hinv : ∀ a, ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a) = subst Wt h)
    (hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian V))‖ = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt)‖)
    (hB' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (B' m)) (hT : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T m))
    (hB : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (B' m)) = subst Wt (T m)) :
    ∃ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' ∧ (∀ m, constantCoeff (τ' m) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V m))) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (B' m) = T m := by
  choose τ' hτ'b hτ'e using hinv
  obtain ⟨ρ, hρ0, hρ1, hτA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  have hVρ := isAdmissibleSubst_of_isAdmissibleSubst_zero hρ0 hV
  have hint : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' a) := by
    intro a
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (τ' a) = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a)) := by rw [hτ'e, hsup _ (hτ'b a)]
    have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a)) ≤ 1 :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτA hρ0 hρ1.le (hVρ.hasBoundedCoeffs a)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hV a).1)
    exact fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hτ'b a) I).trans (h1 ▸ h2)
  have hc : ∀ a, constantCoeff (τ' a) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (V a)) := by
    intro a
    rw [hτ'e, ← comp_eq_subst_of_isAdmissibleSubst_zero hWt, constantCoeff_comp_of_isAdmissibleSubst_zero hWt (hτ'b a)]
  have hjeq : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian V) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Wt (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτA hVρ hρ0 hρ1, ← jacobian_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero hρ0 hWt) hτ'b hρ0 hρ1]
    congr 1
    funext a
    rw [comp_eq_subst_of_isAdmissibleSubst_zero hWt, ← hτ'e]
  have hjτ' : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ')‖ = 1 := by
    have key := congrArg (fun x => ‖constantCoeff x‖) hjeq
    simp only [map_mul, norm_mul] at key
    rw [hjac, hτ.2, mul_one, constantCoeff_comp_of_isAdmissibleSubst_zero hWt (hasBoundedCoeffs_jacobian hτ'b)] at key
    have hpos : 0 < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt)‖ := norm_pos_iff.2 hjW
    have h2 : (‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ')‖ - 1) * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Wt)‖ = 0 := by
      rw [sub_mul, one_mul]
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · exact absurd h hpos.ne'
  have hτ'A : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' := ⟨fun a => ⟨hint a, by
    rw [hc]
    exact (norm_constantCoeff_comp_le_of_isAdmissibleSubst_zero hρ0 hρ1 hτA hV a).trans_lt hρ1⟩, hjτ'⟩
  refine ⟨τ', hτ'A, hc, fun m => ?_⟩
  obtain ⟨ρ', hρ'0, hρ'1, hτ'A'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ'A
  have hr0 : 0 ≤ max ρ ρ' := le_max_of_le_left hρ0
  have hr1 : max ρ ρ' < 1 := max_lt hρ1 hρ'1
  apply eq_of_subst_eq_of_supNorm_subst_eq hWt hsup (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ'A' hρ'0 hρ'1.le (hB' m)) (hT m)
  rw [← hB, ← comp_eq_subst_of_isAdmissibleSubst_zero hWt,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero hr0 hWt) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτ'A' (le_max_right ρ ρ')) hr0 hr1 (hB' m),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left ρ ρ')) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hVρ (le_max_left ρ ρ')) hr0 hr1 (hB' m)]
  congr 1
  funext a
  rw [comp_eq_subst_of_isAdmissibleSubst_zero hWt, ← hτ'e]

theorem hasConstantNorm_jacobian_of_eq_subst {β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w)
    (hwq : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) (hsup : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm g)
    (hβeq : ∀ m, β m = subst w (β' m)) (hjβ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := by
  have hfun : β = fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (β' a) := funext fun a => by rw [hβeq, comp_eq_subst_of_isAdmissibleSubst_zero hw]
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w := by
    rw [hfun]
    exact jacobian_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero le_rfl hw) hβ' le_rfl zero_lt_one
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := hasBoundedCoeffs_jacobian hβ'
  have hbc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_of_isAdmissibleSubst_zero le_rfl hw) le_rfl zero_le_one hb'
  have hs1 : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ := by
    rw [hj, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hbc ⟨_, hwq.2⟩, comp_eq_subst_of_isAdmissibleSubst_zero hw, hsup _ hb', supNorm_of_hasConstantNorm hwq]
  have hc1 : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := by
    rw [hj, map_mul, constantCoeff_comp_of_isAdmissibleSubst_zero hw hb']
  have hpos : 0 < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ := norm_pos_iff.2 hwq.1
  have hne : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0 := by
    intro h
    apply hjβ.1
    rw [hc1, h, zero_mul]
  have heq : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')‖ := by
    have h := supNorm_of_hasConstantNorm hjβ
    rw [hs1, hc1, norm_mul] at h
    exact mul_right_cancel₀ hpos.ne' h
  exact ⟨hne, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb' I).trans heq.le⟩

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

end AdmissibleSubstAtZero
