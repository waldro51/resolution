module

public import Desingularization.WeightedSupNorm.UltrametricNormFractionField
public import Desingularization.WeightedSupNorm.PthRootDecomposition
public import Desingularization.WeightedSupNorm.BinomialMatrix
public import Desingularization.LogResolution.UniformizationStates.TriangularFrames
public import Mathlib.Algebra.BigOperators.Field
public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation

@[expose] public section

section AlmostOrthonormalPBasis

section WeightedSupNorm

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ReducedExponent

section
variable {n : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {r : ℝ}

lemma weightedSupNorm_C (hr0 : 0 < r) (hr1 : r ≤ 1) (c : E) : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (C c : MvPowerSeries (Fin n) E) = ‖c‖ := by
  refine le_antisymm (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_le fun I => ?_) ?_
  · rw [coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · simpa using Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.le_weightedSupNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (σ := Fin n) c) hr0.le hr1 0

lemma weightedSupNorm_le_one {f : MvPowerSeries (Fin n) E} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : ∀ I, ‖coeff I f‖ ≤ 1) : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r f ≤ 1 :=
  Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_le fun I => mul_le_one₀ (h I) (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)

lemma weightedSupNorm_C_add_X_le_one (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {c : E} (hc : ‖c‖ ≤ 1) (s : Fin n) :
    Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (C c + X s : MvPowerSeries (Fin n) E) ≤ 1 := by
  refine weightedSupNorm_le_one hr0 hr1 fun I => ?_
  rw [map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [coeff_C]; split_ifs <;> simp [hc]
  · rw [coeff_X]; split_ifs <;> simp

end

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]
  {n : ℕ} {r : ℝ} {O : Subring (MvPowerSeries (Fin n) Ω)}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CharP H p] (ψ : O →+* H)

lemma X_mem (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (s : Fin n) : (X s : MvPowerSeries (Fin n) Ω) ∈ O :=
  (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X s)

lemma monomial_reducedExponent_mem (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin n → Fin p) :
    monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω) ∈ O := (hO _).2 (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.hasBoundedCoeffs_monomial _)

lemma monomial_reducedExponent_eq_prod (J : Fin n → Fin p) :
    monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω) = ∏ s, (X s : MvPowerSeries (Fin n) Ω) ^ (J s : ℕ) := by
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent_apply]

lemma apply_monomial_reducedExponent_eq_prod (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin n → Fin p) :
    ψ ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ = ∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ) := by
  have : (⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ : O) = ∏ s, (⟨X s, X_mem hO s⟩ : O) ^ (J s : ℕ) := by
    apply Subtype.ext; push_cast; exact monomial_reducedExponent_eq_prod J
  rw [this, map_prod]; simp only [map_pow]

include hp in
lemma exists_common_denominator (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : ι → H) : ∃ D : O, ψ D ≠ 0 ∧ ∀ i, ∃ g : O, ψ g = ψ D * b i := by
  choose f d hd hb using fun i => hfrac (b i)
  refine ⟨∏ i, d i, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hd i,
    fun i => ⟨f i * ∏ j ∈ Finset.univ.erase i, d j, ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hb i]
  field_simp
  exact (mul_div_cancel_right₀ _ (hd i)).symm

theorem pow_degree_mul_norm_pow_le_norm_sum (hr0 : 0 < r) (hr1 : r ≤ 1) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω))
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d)
    (b : (Fin n → Fin p) → H) (K : Fin n → Fin p) :
    r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree * ‖b K‖ ^ p ≤ ‖∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * b J ^ p‖ := by
  obtain ⟨D, hD, hg⟩ := exists_common_denominator ψ hfrac b
  choose g hg using hg
  set G : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω := fun J => (g J : MvPowerSeries (Fin n) Ω)
  have hGb : ∀ J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G J) := fun J => (hO _).1 (g J).2
  have hsum : (ψ D) ^ p * ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * b J ^ p =
      ψ (∑ J, ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ * g J ^ p) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, hg J, apply_monomial_reducedExponent_eq_prod ψ hO J, mul_pow]; ring
  have hcoe : ((∑ J, ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ * g J ^ p : O) :
      MvPowerSeries (Fin n) Ω) = ∑ J, monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω) * G J ^ p := by
    push_cast; rfl
  have h1 := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.pow_mul_weightedSupNorm_pow_le hr0 hr1 G hGb K
  have h2 : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (G K) = ‖ψ D‖ * ‖b K‖ := by rw [← hψ, hg K, norm_mul]
  rw [h2, mul_pow, ← hcoe, ← hψ, ← hsum, norm_mul, norm_pow] at h1
  have hDp : 0 < ‖ψ D‖ ^ p := pow_pos (norm_pos_iff.2 hD) _
  refine le_of_mul_le_mul_left ?_ hDp
  calc ‖ψ D‖ ^ p * (r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree * ‖b K‖ ^ p)
      = r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree * (‖ψ D‖ ^ p * ‖b K‖ ^ p) := by ring
    _ ≤ _ := h1

theorem exists_eq_sum_prod_X_pow_mul_pow (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c)
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) (x : H) :
    ∃ c : (Fin n → Fin p) → H, x = ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * c J ^ p := by
  obtain ⟨f, d, hd, rfl⟩ := hfrac x
  set F : O := f * d ^ (p - 1) with hFdef
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F : MvPowerSeries (Fin n) Ω) := (hO _).1 F.2
  let g : (Fin n → Fin p) → O := fun J => ⟨Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.pthRootPart rt (F : MvPowerSeries (Fin n) Ω) J,
    (hO _).2 (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.hasBoundedCoeffs_pthRootPart rt hrt hFb J)⟩
  have hF : F = ∑ J, ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ * g J ^ p := by
    apply Subtype.ext; push_cast; exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.eq_sum_monomial_mul_pthRootPart_pow rt hrt _
  refine ⟨fun J => ψ (g J) / ψ d, ?_⟩
  have hdp : ψ d ^ p ≠ 0 := pow_ne_zero _ hd
  have hψF : ψ F = ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * ψ (g J) ^ p := by
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, apply_monomial_reducedExponent_eq_prod ψ hO J]
  have hS : ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * (ψ (g J) / ψ d) ^ p = ψ F / ψ d ^ p := by
    rw [hψF, Finset.sum_div]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [div_pow, mul_div_assoc]
  rw [hS, hFdef, map_mul, map_pow, div_eq_div_iff hd hdp, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hp.out.one_le]

end
end Desingularization.LogResolution.AdditivePolynomials.ReducedExponent

end WeightedSupNorm

section AlmostOrthonormalPBasis

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ReducedExponent

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]
  {n : ℕ} {r : ℝ} {O : Subring (MvPowerSeries (Fin n) Ω)}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CharP H p] (ψ : O →+* H)

lemma degree_reducedExponent_le (K : Fin n → Fin p) : (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree ≤ n * p := by
  rw [Finsupp.degree_eq_sum]
  simp only [Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent_apply]
  exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedDegree_le K

theorem isAlmostOrthonormalPBasis_C_add_X (hr0 : 0 < r) (hr1 : r ≤ 1) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω))
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c)
    (a : Fin n → Ω) (z : Fin n → O) (ha : ∀ s, ‖a s‖ ≤ 1)
    (hz : ∀ s, (z s : MvPowerSeries (Fin n) Ω) = C (a s) + X s) :
    IsAlmostOrthonormalPBasis p (fun s => ψ (z s)) (r⁻¹ ^ (n * p)) := by
  have hCmem : ∀ c : Ω, (C c : MvPowerSeries (Fin n) Ω) ∈ O := fun c => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)
  set u : Fin n → H := fun s => ψ ⟨X s, X_mem hO s⟩ with hu_def
  set β : Fin n → H := fun s => ψ ⟨C (rt (a s)), hCmem _⟩ with hβ_def
  have hzs : ∀ s, ψ (z s) = u s + β s ^ p := by
    intro s
    rw [hu_def, hβ_def]
    dsimp only
    rw [← map_pow, ← map_add]
    congr 1
    apply Subtype.ext
    push_cast
    rw [hz, ← map_pow, hrt, add_comm]
  have hβ : ∀ s, ‖β s‖ ≤ 1 := by
    intro s
    rw [hβ_def]; dsimp only
    rw [hψ]
    show Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (C (rt (a s))) ≤ 1
    rw [weightedSupNorm_C hr0 hr1]
    have h1 : ‖rt (a s)‖ ^ p ≤ 1 := by rw [← norm_pow, hrt]; exact ha s
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1
  have hnegβ : ∀ s, (-β s) ^ p = -(β s ^ p) := by
    intro s
    have : ExpChar H p := ExpChar.prime hp.out
    simpa [frobenius_def] using map_neg (frobenius H p) (β s)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    dsimp only
    rw [hψ, hz]
    exact weightedSupNorm_C_add_X_le_one hr0.le hr1 (ha s) s
  · intro x
    obtain ⟨c, hc⟩ := exists_eq_sum_prod_X_pow_mul_pow ψ hO rt hrt hfrac x
    refine ⟨fun I => ∑ K, Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.binomialMatrix (fun s => -β s) K I * c K, ?_⟩
    rw [hc]
    have hu : ∀ s, ψ ⟨X s, X_mem hO s⟩ = ψ (z s) + (-β s) ^ p := by
      intro s; rw [hnegβ, hzs]; ring
    simp_rw [hu]
    exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.sum_prod_add_pow_mul_pow_eq (fun s => ψ (z s)) (fun s => -β s) c
  · intro a' J
    dsimp only
    set b : (Fin n → Fin p) → H := fun K => ∑ I, Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.binomialMatrix β I K * a' I with hb_def
    have hy : ∑ I, (∏ s, ψ (z s) ^ (I s : ℕ)) * a' I ^ p =
        ∑ K, (∏ s, u s ^ (K s : ℕ)) * b K ^ p := by
      simp only [hzs]; exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.sum_prod_add_pow_mul_pow_eq u β a'
    obtain ⟨K0, -, hK0⟩ := Finset.univ.exists_max_image (fun K => ‖b K‖) Finset.univ_nonempty
    have ht := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.norm_le_of_norm_sum_binomialMatrix_mul_le hβ a' (B := ‖b K0‖) (fun K => hK0 K (Finset.mem_univ K)) J
    have hN := pow_degree_mul_norm_pow_le_norm_sum ψ hr0 hr1 hO hψ hfrac b K0
    have hrr : r ^ (n * p) ≤ r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K0).degree := pow_le_pow_of_le_one hr0.le hr1 (degree_reducedExponent_le K0)
    have hrp : 0 < r ^ (n * p) := pow_pos hr0 _
    rw [hy, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hrp]
    calc ‖a' J‖ ^ p * r ^ (n * p) ≤ ‖b K0‖ ^ p * r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K0).degree :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht p) hrr hrp.le (pow_nonneg (norm_nonneg _) _)
      _ = r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K0).degree * ‖b K0‖ ^ p := mul_comm _ _
      _ ≤ _ := hN

end
end Desingularization.LogResolution.AdditivePolynomials.ReducedExponent

end AlmostOrthonormalPBasis

end AlmostOrthonormalPBasis

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.ReducedExponent Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem existsGaussNormFieldBoundedSeries {p : ℕ} [hp : Fact p.Prime] : ExistsGaussNormFieldBoundedSeries.{u} p := by
  intro Ω _ _ _ _ n r O hr0 hr1 hO
  set N : O → ℝ := fun f => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) with hN_def
  have hbdd : ∀ f : O, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries (Fin n) Ω) := fun f => (hO _).1 f.2
  have hNo : ∀ f : O, N f = 0 ↔ f = 0 := fun f => by
    rw [hN_def]
    dsimp only
    rw [Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_eq_zero (hbdd f) hr0 hr1]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  have hNmul : ∀ a b : O, N (a * b) = N a * N b := fun a b =>
    Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_mul (hbdd a) (hbdd b) hr0 hr1
  haveI : NoZeroDivisors O := ⟨fun {a b} h => by
    have h1 := congrArg N h
    rw [hNmul, (hNo 0).2 rfl] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl ((hNo a).1 h2)
    · exact Or.inr ((hNo b).1 h2)⟩
  haveI : IsDomain O := NoZeroDivisors.to_isDomain O
  have hMN : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.IsMulUltrametricNorm N :=
    { mul := hNmul
      add := fun a b => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_add_le_max hr0.le _ _ (hbdd a) (hbdd b) hr1
      nonneg := fun a => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_nonneg hr0.le _
      eq_zero := hNo
      one := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_one hr0 hr1 }
  letI NF : NormedField (FractionRing O) := (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.fractionAbsoluteValue hMN).toNormedField
  haveI UM : IsUltrametricDist (FractionRing O) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.fractionValue_add_le_max hMN)
  have hp0 : ((p : O) : MvPowerSeries (Fin n) Ω) = 0 := by
    push_cast
    rw [← map_natCast (C (σ := Fin n) (R := Ω)) p, CharP.cast_eq_zero, map_zero]
  haveI CP : CharP (FractionRing O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap O (FractionRing O)) p]
    rw [show (p : O) = 0 from Subtype.ext hp0, map_zero]
  have hψ : ∀ f : O, ‖algebraMap O (FractionRing O) f‖ = Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) :=
    fun f => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.fractionValue_algebraMap hMN f
  have hfrac : ∀ x : FractionRing O, ∃ f d : O, algebraMap O (FractionRing O) d ≠ 0 ∧
      x = algebraMap O (FractionRing O) f / algebraMap O (FractionRing O) d := fun x => by
    obtain ⟨a, b, hb, h⟩ := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.exists_eq_div x
    exact ⟨a, b, Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.algebraMap_ne_zero hb, h⟩
  let rt : Ω → Ω := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.out.pos)
  have hrt : ∀ c, rt c ^ p = c := fun c =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.out.pos)
  refine ⟨FractionRing O, NF, UM, algebraMap O (FractionRing O), fun f => hψ f, ?_⟩
  intro a z ha hz
  exact isAlmostOrthonormalPBasis_C_add_X (algebraMap O (FractionRing O)) hr0 hr1 hO hψ hfrac rt hrt a z ha hz

end Desingularization.LogResolution.AdditivePolynomials
