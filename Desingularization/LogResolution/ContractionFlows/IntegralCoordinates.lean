module

public import Desingularization.LogResolution.ContractionFlows.KilledByHasseDerivatives
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
public import Desingularization.LogResolution.ContractionFlows.IterateEqZeroExpansion

@[expose] public section

section IntegersSeriesInclusion

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

theorem exists_derivation_comp_eq_of_injective {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (Φ : A →ₐ[R] B) (hΦ : Function.Injective Φ) (v : B →ₗ[R] B)
    (hv : ∀ a, v (Φ a) ∈ Set.range Φ) (hleib : ∀ a b, v (Φ a * Φ b) = Φ a * v (Φ b) + Φ b * v (Φ a)) :
    ∃ d : Derivation R A A, ∀ a, Φ (d a) = v (Φ a) := by
  choose g hg using hv
  let D : A →ₗ[R] A :=
    { toFun := g
      map_add' := fun a b => hΦ (by rw [map_add, hg, hg, hg, map_add, map_add])
      map_smul' := fun r a => hΦ (by rw [hg, map_smul, map_smul, map_smul, hg]; rfl) }
  refine ⟨Derivation.mk' D (fun a b => hΦ ?_), fun a => hg a⟩
  show Φ (g (a * b)) = Φ (a • g b + b • g a)
  rw [hg, map_mul, hleib, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hg, hg]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

variable (P) in
noncomputable abbrev integers : ValuationSubring P := (NormedField.valuation (K := P)).valuationSubring

lemma mem_integers_iff (x : P) : x ∈ integers P ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

lemma norm_coe_integers_le_one (x : integers P) : ‖(x : P)‖ ≤ 1 := (mem_integers_iff _).1 x.2

lemma isUnit_integers_iff_norm_eq_one (x : integers P) : IsUnit x ↔ ‖(x : P)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := norm_coe_integers_le_one (u : integers P)
    have h2 := norm_coe_integers_le_one (↑u⁻¹ : integers P)
    have h3 : ((u : integers P) : P) * ((↑u⁻¹ : integers P) : P) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    by_contra hne
    have : ‖((u : integers P) : P)‖ < 1 := lt_of_le_of_ne h1 hne
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) this h2
    linarith
  · intro h
    have hx0 : (x : P) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hmem : (x : P)⁻¹ ∈ integers P := by rw [mem_integers_iff, norm_inv, h, inv_one]
    have hxy : x * ⟨_, hmem⟩ = 1 := Subtype.ext (by
      show (x : P) * (x : P)⁻¹ = 1
      exact mul_inv_cancel₀ hx0)
    exact ⟨⟨x, ⟨_, hmem⟩, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

variable {σ : Type}

noncomputable def integersSeriesInclusion : MvPowerSeries σ (integers P) →+* MvPowerSeries σ P := MvPowerSeries.map (integers P).subtype

lemma coeff_integersSeriesInclusion (G : MvPowerSeries σ (integers P)) (I : σ →₀ ℕ) :
    coeff I (integersSeriesInclusion G) = ((coeff I G : integers P) : P) := by
  simp [integersSeriesInclusion]

lemma constantCoeff_integersSeriesInclusion (G : MvPowerSeries σ (integers P)) :
    constantCoeff (integersSeriesInclusion G) = ((constantCoeff G : integers P) : P) := by
  simp [integersSeriesInclusion]

lemma integersSeriesInclusion_injective : Function.Injective (integersSeriesInclusion : MvPowerSeries σ (integers P) →+* MvPowerSeries σ P) := by
  intro G H h
  ext I
  have := congrArg (coeff I) h
  rw [coeff_integersSeriesInclusion, coeff_integersSeriesInclusion] at this
  exact this

lemma coeffNormLeOne_integersSeriesInclusion (G : MvPowerSeries σ (integers P)) : CoeffNormLeOne (integersSeriesInclusion G) := fun I => by
  rw [coeff_integersSeriesInclusion]; exact norm_coe_integers_le_one _

noncomputable def liftToIntegers (f : MvPowerSeries σ P) (hf : CoeffNormLeOne f) : MvPowerSeries σ (integers P) :=
  fun I => ⟨coeff I f, (mem_integers_iff _).2 (hf I)⟩

lemma integersSeriesInclusion_liftToIntegers (f : MvPowerSeries σ P) (hf : CoeffNormLeOne f) : integersSeriesInclusion (liftToIntegers f hf) = f := by
  ext I; rw [coeff_integersSeriesInclusion]; rfl

lemma exists_integersSeriesInclusion_eq_of_coeffNormLeOne {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : ∃ G, integersSeriesInclusion G = f := ⟨_, integersSeriesInclusion_liftToIntegers f hf⟩

lemma integersSeriesInclusion_X (m : σ) : integersSeriesInclusion (X m : MvPowerSeries σ (integers P)) = X m := by simp [integersSeriesInclusion]

lemma isUnit_iff_norm_constantCoeff_eq_one (G : MvPowerSeries σ (integers P)) : IsUnit G ↔ ‖constantCoeff (integersSeriesInclusion G)‖ = 1 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_integers_iff_norm_eq_one, constantCoeff_integersSeriesInclusion]

lemma integersSeriesInclusion_subst [Finite σ] (w : σ → MvPowerSeries σ (integers P)) (hw : ∀ m, constantCoeff (w m) = 0)
    (G : MvPowerSeries σ (integers P)) : integersSeriesInclusion (subst w G) = subst (fun m => integersSeriesInclusion (w m)) (integersSeriesInclusion G) := by
  unfold integersSeriesInclusion
  rw [map_subst (hasSubst_of_constantCoeff_zero hw)]

instance instCharPIntegers (p : ℕ) [CharP P p] : CharP (integers P) p :=
  (integers P).subtype.charP Subtype.val_injective p
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end IntegersSeriesInclusion

section CoeffNormLeOneSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u

namespace Desingularization.LogResolution.ArtinSchreierFlows.CoefficientNormSubstitution

variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma coeffNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (n : ℕ) : CoeffNormLeOne (f ^ n) := by
  induction n with
  | zero => simpa using (coeffNormLeOne_one (σ := σ) (P := P))
  | succ n ih =>
    rw [pow_succ]
    exact coeffNormLeOne_mul ih hf

lemma coeffNormLeOne_finsuppProd_pow (a : σ → MvPowerSeries τ P) (ha : ∀ s, CoeffNormLeOne (a s)) (d : σ →₀ ℕ) :
    CoeffNormLeOne (d.prod fun s e => (a s) ^ e) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun f => CoeffNormLeOne f) (fun _ _ h1 h2 => coeffNormLeOne_mul h1 h2) coeffNormLeOne_one
    (fun s _ => coeffNormLeOne_pow (ha s) _)

lemma exists_norm_coeff_subst_le_of_hasSubst (a : σ → MvPowerSeries τ P) (ha : HasSubst a)
    (hint : ∀ s, CoeffNormLeOne (a s)) (F : MvPowerSeries σ P) (I : τ →₀ ℕ) :
    ∃ K : σ →₀ ℕ, ‖coeff I (subst a F)‖ ≤ ‖coeff K F‖ := by
  classical
  rw [coeff_subst ha]
  have hfin := coeff_subst_finite ha F I
  rw [finsum_eq_sum _ hfin]
  rcases hfin.toFinset.eq_empty_or_nonempty with h | h
  · exact ⟨0, by rw [h, Finset.sum_empty, norm_zero]; exact norm_nonneg _⟩
  · obtain ⟨K, -, hK⟩ := Finset.exists_max_image _ (fun d => ‖coeff d F‖) h
    refine ⟨K, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun d hd => ?_⟩
    rw [smul_eq_mul, norm_mul]
    calc ‖coeff d F‖ * ‖coeff I (d.prod fun s e => (a s) ^ e)‖ ≤ ‖coeff d F‖ * 1 :=
          mul_le_mul_of_nonneg_left (coeffNormLeOne_finsuppProd_pow a hint d I) (norm_nonneg _)
      _ ≤ ‖coeff K F‖ := by rw [mul_one]; exact hK d hd

end Desingularization.LogResolution.ArtinSchreierFlows.CoefficientNormSubstitution

namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

theorem exists_norm_coeff_subst_le {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (Λ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hΛ : ∀ m, CoeffNormLeOne (Λ m) ∧ constantCoeff (Λ m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ∃ K : Fin j →₀ ℕ, ‖coeff I (subst Λ F)‖ ≤ ‖coeff K F‖ :=
  CoefficientNormSubstitution.exists_norm_coeff_subst_le_of_hasSubst Λ
    (hasSubst_of_constantCoeff_zero fun m => (hΛ m).2) (fun m => (hΛ m).1) F I

theorem coeffNormLeOne_subst {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (Λ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hΛ : ∀ m, CoeffNormLeOne (Λ m) ∧ constantCoeff (Λ m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : CoeffNormLeOne F) :
    CoeffNormLeOne (subst Λ F) := by
  intro I
  obtain ⟨K, hK⟩ := exists_norm_coeff_subst_le Λ hΛ F I
  exact hK.trans (hF K)

theorem isCoeffwiseInjectiveSubst_of_leftInverse {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (c Λ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0)
    (hΛ : ∀ m, CoeffNormLeOne (Λ m) ∧ constantCoeff (Λ m) = 0)
    (hinv : ∀ m, subst Λ (c m) = (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Desingularization.LogResolution.ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c := by
  have hc' : HasSubst c := hasSubst_of_constantCoeff_zero fun m => (hc m).2
  have hΛ' : HasSubst Λ := hasSubst_of_constantCoeff_zero fun m => (hΛ m).2
  refine ⟨hc, fun g _ I => ?_⟩
  have hg : subst Λ (subst c g) = g := by
    rw [subst_comp_subst_apply hc' hΛ',
      show (fun s => subst Λ (c s)) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from funext hinv, subst_self]
    rfl
  obtain ⟨K, hK⟩ := exists_norm_coeff_subst_le Λ hΛ (subst c g) I
  rw [hg] at hK
  exact ⟨K, hK⟩

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end CoeffNormLeOneSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasSubst_of_coeffNormLeOne (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) : HasSubst c :=
  hasSubst_of_constantCoeff_zero (fun m => (hc m).2)

lemma constantCoeff_subst_of_constantCoeff_eq_zero {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ m, constantCoeff (c m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (subst c f) = constantCoeff f := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h1 : constantCoeff (subst c (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero ha hc (by simp)
  have h2 : subst c (C (constantCoeff f) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff f) := by
    have := (substAlgHom ha).commutes (constantCoeff f)
    rw [coe_substAlgHom] at this
    simpa [MvPowerSeries.algebraMap_apply] using this
  rw [subst_sub ha, h2, map_sub, constantCoeff_C] at h1
  exact sub_eq_zero.1 h1

lemma hasBoundedCoeffs_subst {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c g) := by
  obtain ⟨B, hB⟩ := hg
  exact ⟨B, fun I => by
    obtain ⟨K, hK⟩ := exists_norm_coeff_subst_le c hc g I
    exact hK.trans (hB K)⟩

lemma isCoeffwiseInjectiveSubst_comp {a b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : IsCoeffwiseInjectiveSubst a) (hb : IsCoeffwiseInjectiveSubst b) :
    IsCoeffwiseInjectiveSubst (fun m => subst a (b m)) := by
  have ha' := hasSubst_of_coeffNormLeOne a ha.1
  have hb' := hasSubst_of_coeffNormLeOne b hb.1
  refine ⟨fun m => ⟨coeffNormLeOne_subst a ha.1 _ (hb.1 m).1,
    constantCoeff_subst_eq_zero ha' (fun m => (ha.1 m).2) (hb.1 m).2⟩, fun g hg I => ?_⟩
  obtain ⟨I', hI'⟩ := hb.2 g hg I
  obtain ⟨I'', hI''⟩ := ha.2 (subst b g) (hasBoundedCoeffs_subst hb.1 hg) I'
  refine ⟨I'', hI'.trans (hI''.trans (le_of_eq ?_))⟩
  rw [subst_comp_subst_apply hb' ha']

lemma eq_zero_of_subst_eq_zero_of_isCoeffwiseInjectiveSubst {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : IsCoeffwiseInjectiveSubst c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g)
    (h0 : subst c g = 0) : g = 0 := by
  ext I
  obtain ⟨I', hI'⟩ := hc.2 g hg I
  rw [h0, map_zero, norm_zero] at hI'
  simpa using norm_le_zero_iff.1 hI'

lemma isCoeffwiseInjectiveSubst_X : IsCoeffwiseInjectiveSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine ⟨fun m => ⟨fun I => ?_, by simp⟩, fun g _ I => ⟨I, ?_⟩⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [show (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = X from rfl, subst_self]; rfl

lemma hasBoundedCoeffs_of_coeffNormLeOne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

def IsIntegralOfLevel (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Prop := CoeffNormLeOne f ∧ IsKilledByHasseDerivatives T i (p ^ N) f

def IsIntegralCoordinates (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ) (N : ℕ)
    (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  IsCoeffwiseInjectiveSubst c ∧ (∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne g → IsIntegralOfLevel T i p N (subst c g)) ∧
    (∀ f, IsIntegralOfLevel T i p N f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne g ∧ f = subst c g)

variable (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ)

lemma isIntegralCoordinates_zero_X : IsIntegralCoordinates T i p 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine ⟨isCoeffwiseInjectiveSubst_X, fun g hg => ?_, fun f hf => ⟨f, hf.1, ?_⟩⟩
  · rw [show (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = X from rfl, subst_self]
    exact ⟨hg, fun n h0 hn => by rw [pow_zero] at hn; omega⟩
  · rw [show (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = X from rfl, subst_self]; rfl

structure LevelData (N : ℕ) where
  e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  m₀ : Fin j
  κ : P
  crd : IsIntegralCoordinates T i p N e
  hH : hasseDerivAlong T i (p ^ N) (e m₀) = C κ
  hW : ∀ m, m ≠ m₀ → IsKilledByHasseDerivatives T i (p ^ (N + 1)) (e m)
  hκ : κ ≠ 0
  hbd : ∀ f, IsIntegralOfLevel T i p N f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖κ‖
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
