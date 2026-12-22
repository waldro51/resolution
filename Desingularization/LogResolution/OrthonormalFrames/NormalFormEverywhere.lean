module

public import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
public import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
public import Desingularization.CompleteValuedFields.EvalTsum
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
public import Desingularization.LogResolution.OrthonormalFrames.ValuationPBasis

@[expose] public section

section IdentitySubstitution

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IdentityCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma subst_X_self (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) f = f :=
  congrFun (subst_self (σ := Fin j) (R := P)) f

lemma evalTsum_X (a : Fin j → P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum a (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = a m := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.evalTsum, tsum_eq_single (Finsupp.single m 1) (fun I hI => by simp [coeff_X, hI])]
  simp

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma hasIntegralCoeffs_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma jacobian_X : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
  classical
  have h : (Matrix.of fun a b : Fin j => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
    ext a b I
    have h0 : coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
    rw [Matrix.of_apply, h0, coeff_X, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hI : I = 0
      · subst hI; simp
      · have : I + Finsupp.single a 1 ≠ Finsupp.single a 1 := fun h => hI (by simpa using h)
        simp [this, hI, coeff_one]
    · have : I + Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h => by
        have h1 := DFunLike.congr_fun h b
        simp [Ne.symm hab] at h1
      simp [this, hab]
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, h, Matrix.det_one]

lemma hasConstantNorm_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  refine ⟨by simp, fun I => ?_⟩
  simpa using hasIntegralCoeffs_one (j := j) (P := P) I

lemma supNorm_zero : Desingularization.NonarchimedeanAnalysis.supNorm (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp [Desingularization.NonarchimedeanAnalysis.supNorm]

lemma isQuotientPolydisc_X (p : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  classical
  refine ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, by rw [jacobian_X]; exact hasConstantNorm_one,
    ⟨1, fun _ => 1, fun _ => hasIntegralCoeffs_one, fun f _ => ⟨fun _ => f, fun _ => ‹_›, ?_⟩, fun c _ i => ?_⟩,
    0, 0, one_pos.trans_le' le_rfl, fun f hf => ⟨f, hf, ?_⟩⟩
  · simp [subst_X_self]
  · have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [subst_X_self]
  · simp [subst_X_self, supNorm_zero]

lemma isAutFixingOrigin_X : FiberSystems.IsAutFixingOrigin (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  classical
  refine ⟨⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, ?_⟩, fun m => by simp⟩
  rw [jacobian_X]; simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma hasBoundedCoeffs_baseMap (S : TangentModelData p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) :=
  ⟨_, fun _ => S.vc.contr _ _⟩

theorem isQuotientCoordinates_whole_X (S : TangentModelData p ι t j) (hj : j ≤ n) :
    IsQuotientCoordinates S hj .top (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (baseMap S hj) := by
  classical
  refine ⟨isQuotientPolydisc_X p, ⟨0, FiberSystems.IsArtinSchreierTower.base _ isAutFixingOrigin_X⟩, fun m => ⟨hasBoundedCoeffs_baseMap S hj m, (subst_X_self _).symm⟩,
    fun a a' ha _ => ?_, fun E S' _ a a' ha _ => ?_⟩
  · exact ⟨fun h => ⟨ha, funext fun m => by simpa only [evalTsum_X] using h m⟩,
      fun h m => by rw [h.2]⟩
  · exact ⟨fun h => ⟨ha, funext fun m => by simpa only [map_X, evalTsum_X] using h m⟩,
      fun h m => by rw [h.2]⟩
end

end Desingularization.LogResolution.DeckTransformations.IdentityCoordinates

end IdentitySubstitution

section ValuationIndependence

open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.ValuationPBasis

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem multiplicativelyIndependentValues_of_isValueGroupModPBasis {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {x : Fin m → K}
    (hx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x) : Desingularization.MultiplicativelyIndependentValues v x := by
  obtain ⟨hx0, -, hx3⟩ := hx
  refine ⟨hx0, ?_⟩
  have hv0 : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx0 i
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hdiv : ∀ a : Fin m → ℤ, ∏ i, v (x i) ^ a i = 1 → ∀ i, (p : ℤ) ∣ a i := by
    intro a ha
    let r : Fin m → Fin p := fun i => ⟨(a i % p).toNat, by
      have h1 := Int.emod_nonneg (a i) hpos.ne'
      have h2 := Int.emod_lt_of_pos (a i) hpos
      omega⟩
    let q : Fin m → ℤ := fun i => a i / p
    have hrq : ∀ i, ((r i : ℕ) : ℤ) = a i - p * q i := fun i => by
      have h1 := Int.emod_nonneg (a i) hpos.ne'
      simp only [r, q, Int.toNat_of_nonneg h1]
      exact Int.emod_def _ _
    let z : K := ∏ i, x i ^ (-q i)
    have hz : z ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
    have hvz : v z ^ p = ∏ i, v (x i) ^ ((r i : ℕ) : ℤ) := by
      simp only [z, map_prod, map_zpow₀, hrq]
      rw [← Finset.prod_pow]
      have : ∏ i, v (x i) ^ (a i - p * q i) = (∏ i, v (x i) ^ a i) * ∏ i, (v (x i) ^ (-q i)) ^ p := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hv0 i)]
        congr 1; ring
      rw [this, ha, one_mul]
    have h0 := hx3 r z (by rw [hvz]; simp)
    intro i
    have hri : ((r i : ℕ) : ℤ) = 0 := by simp [h0]
    rw [hrq] at hri
    exact ⟨q i, by linarith⟩
  have hall : ∀ N : ℕ, ∀ a : Fin m → ℤ, ∏ i, v (x i) ^ a i = 1 → ∀ i, ((p : ℤ) ^ N) ∣ a i := by
    intro N
    induction N with
    | zero => intro a _ i; simp
    | succ N ih =>
      intro a ha i
      have hd := hdiv a ha
      let a' : Fin m → ℤ := fun i => a i / p
      have ha' : ∀ i, a i = p * a' i := fun i => (Int.mul_ediv_cancel' (hd i)).symm
      have h1 : ∏ i, v (x i) ^ a' i = 1 := by
        have h2 : (∏ i, v (x i) ^ a' i) ^ p = 1 := by
          rw [← Finset.prod_pow]
          rw [← ha]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_natCast, ← zpow_mul, ha' i]
          ring_nf
        exact (pow_eq_one_iff_of_nonneg (by positivity) hp.out.ne_zero).1 h2
      obtain ⟨c, hc⟩ := ih a' h1 i
      exact ⟨c, by rw [ha' i, hc, pow_succ]; ring⟩
  intro a ha
  funext i
  have h := hall ((a i).natAbs + 1) a ha i
  refine Int.eq_zero_of_abs_lt_dvd h ?_
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have h3 : |a i| < (2 : ℤ) ^ ((a i).natAbs + 1) := by
    rw [Int.abs_eq_natAbs]
    have := Nat.lt_two_pow_self (n := (a i).natAbs + 1)
    exact_mod_cast (Nat.lt_succ_self _).trans this
  exact h3.trans_le (pow_le_pow_left₀ (by norm_num) h2 _)

theorem eq_of_valuation_monomial_eq {m : ℕ} {x : Fin m → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) {β β' : Fin m →₀ ℕ}
    (h : v (∏ i, x i ^ β i) = v (∏ i, x i ^ β' i)) : β = β' := by
  have hv0 : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx.1 i
  have h1 : ∏ i, v (x i) ^ ((β i : ℤ) - β' i) = 1 := by
    have : ∏ i, v (x i) ^ ((β i : ℤ) - β' i) = (∏ i, v (x i) ^ β i) * (∏ i, v (x i) ^ β' i)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hv0 i), zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [this]
    simp only [map_prod, map_pow] at h
    rw [h, mul_inv_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv0 i)
  have h2 := hx.2 _ h1
  ext i
  have := congrFun h2 i
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

theorem valuation_sum_value_monomials_eq_sup {m : ℕ} {x : Fin m → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) (S : Finset (Fin m →₀ ℕ)) (hS : S.Nonempty)
    (y : (Fin m →₀ ℕ) → K) (hy : ∀ β ∈ S, v (y β) = 1) :
    v (∑ β ∈ S, y β * ∏ i, x i ^ β i) = S.sup' hS fun β => v (∏ i, x i ^ β i) := by
  classical
  obtain ⟨β0, hβ0, hmax⟩ := S.exists_max_image (fun β => v (∏ i, x i ^ β i)) hS
  have hval : ∀ β ∈ S, v (y β * ∏ i, x i ^ β i) = v (∏ i, x i ^ β i) := fun β hβ => by
    rw [map_mul, hy β hβ, one_mul]
  rw [Valuation.map_sum_eq_of_lt v hβ0, hval β0 hβ0]
  · exact le_antisymm (Finset.le_sup' (fun β => v (∏ i, x i ^ β i)) hβ0) (Finset.sup'_le _ _ hmax)
  · intro β hβ
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hβ
    rw [hval β hβ.1, hval β0 hβ0]
    exact lt_of_le_of_ne (hmax β hβ.1) fun h => hβ.2 (eq_of_valuation_monomial_eq hx h)

variable (kap : Subfield K)

theorem algebraicIndependent_of_multiplicativelyIndependentValues (htr : ∀ c ∈ kap, c ≠ 0 → v c = 1) {m : ℕ} {x : Fin m → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) :
    AlgebraicIndependent kap x := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have hS : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hne (MvPolynomial.support_eq_empty.1 h)
  have h1 : MvPolynomial.aeval x P = ∑ β ∈ P.support, ((AddMonoidAlgebra.coeff P β : kap) : K) * ∏ i, x i ^ β i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have h2 := valuation_sum_value_monomials_eq_sup hx P.support hS (fun β => ((AddMonoidAlgebra.coeff P β : kap) : K)) fun β hβ =>
    htr _ (AddMonoidAlgebra.coeff P β).2 (by
      have := (MvPolynomial.mem_support_iff.1 hβ)
      exact_mod_cast this)
  rw [← h1, hP, map_zero] at h2
  obtain ⟨β, hβ, -⟩ := P.support.exists_max_image (fun β => v (∏ i, x i ^ β i)) hS
  have h3 := Finset.le_sup' (fun β => v (∏ i, x i ^ β i)) hβ
  rw [← h2] at h3
  have h4 : v (∏ i, x i ^ β i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [map_pow]; exact pow_ne_zero _ (by simpa using hx.1 i)
  exact h4 (le_antisymm h3 (by positivity))

theorem algebraicIndependent_of_algebraicIndependentResidues {m : ℕ} {W : Fin m → K} (hW : Desingularization.AlgebraicIndependentResidues kap v W) : AlgebraicIndependent kap W := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have := hW P hne
  rw [hP, map_zero] at this
  exact zero_ne_one this

theorem valuation_sum_residue_value_monomials_eq_sup (htr : ∀ c ∈ kap, c ≠ 0 → v c = 1) {b r : ℕ} {W : Fin b → K} {x : Fin r → K}
    (hW : Desingularization.AlgebraicIndependentResidues kap v W) (hx : Desingularization.MultiplicativelyIndependentValues v x) (c : ((Fin b →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K)
    (hck : ∀ ab, c ab ∈ kap) (hc : c ≠ 0) :
    v (c.sum fun ab y => y * (∏ i : Fin b, W i ^ ab.1 i) * ∏ i : Fin r, x i ^ ab.2 i) =
      c.support.sup' (Finsupp.support_nonempty_iff.mpr hc) fun ab => v (∏ i : Fin r, x i ^ ab.2 i) := by
  classical
  set B := c.support.image Prod.snd with hBdef
  have hB : B.Nonempty := (Finsupp.support_nonempty_iff.mpr hc).image _
  let Pβ : (Fin r →₀ ℕ) → MvPolynomial (Fin b) kap := fun β =>
    ∑ ab ∈ c.support.filter (fun ab => ab.2 = β), MvPolynomial.monomial ab.1 (⟨c ab, hck ab⟩ : kap)
  have hsum : (c.sum fun ab y => y * (∏ i : Fin b, W i ^ ab.1 i) * ∏ i : Fin r, x i ^ ab.2 i) =
      ∑ β ∈ B, MvPolynomial.aeval W (Pβ β) * ∏ i, x i ^ β i := by
    rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B)
      (fun ab h => Finset.mem_image_of_mem _ h)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Pβ, map_sum, MvPolynomial.aeval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [(Finset.mem_filter.1 hab).2, Finsupp.prod_pow]
    rfl
  have hne : ∀ β ∈ B, Pβ β ≠ 0 := by
    intro β hβ h0
    obtain ⟨ab0, hab0, rfl⟩ := Finset.mem_image.1 hβ
    have h1 := congrArg (AddMonoidAlgebra.coeff · ab0.1) h0
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ab0] at h1
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at h1
      have h2 : c ab0 = 0 := congrArg Subtype.val h1
      exact (Finsupp.mem_support_iff.1 hab0) h2
    · intro ab hab hne'
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact hne' (Prod.ext h (Finset.mem_filter.1 hab).2)
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hab0, (rfl : ab0.2 = ab0.2)⟩) h
  rw [hsum, valuation_sum_value_monomials_eq_sup hx B hB _ fun β hβ => hW _ (hne β hβ)]
  exact Finset.sup'_image hB _

private theorem trdeg_finite_of_essFiniteType {F E : Type u} [Field F] [Field E] [Algebra F E] [Algebra.EssFiniteType F E] :
    Algebra.trdeg F E < Cardinal.aleph0 := by
  haveI : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra F E) E :=
    IsLocalization.isAlgebraic E (Algebra.EssFiniteType.submonoid F E)
  refine lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk F
    ((Algebra.EssFiniteType.finset F E : Finset E) : Set E) (alg := this)) ?_
  exact Cardinal.lt_aleph0_of_finite _

theorem essFiniteType_of_exists_finset_closure_eq_top (hfg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤) :
    Algebra.EssFiniteType kap K := by
  obtain ⟨S, hS⟩ := hfg
  rw [← IntermediateField.fg_top_iff]
  refine ⟨S, ?_⟩
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield]
  convert hS using 3
  ext c
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨a, b, rfl⟩; exact b
  · intro h; exact ⟨c, h, rfl⟩

theorem card_le_trdeg_of_algebraicIndependent {m : ℕ} {x : Fin m → K} (hx : AlgebraicIndependent kap x) (D : ℕ)
    (hD : Algebra.trdeg kap K = D) : m ≤ D := by
  have h := hx.lift_cardinalMk_le_trdeg
  rw [hD] at h
  simpa using h

theorem pos_of_rationalRank_add_residueTrdeg_lt_trdeg {p : ℕ} [Fact p.Prime] [CharP K p] [CharP kap p]
    (hfg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤)
    (htr : ∀ c ∈ kap, c ≠ 0 → v c = 1) {e b c : ℕ} (hk : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p kap e)
    {M : ℕ} (hK : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (e + b + c + M)) {W : Fin b → K} {x : Fin c → K} (hW : Desingularization.AlgebraicIndependentResidues kap v W)
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hcork : ((Desingularization.rationalRank v + Desingularization.residueTrdeg kap v : ℕ) : Cardinal.{u}) < Algebra.trdeg kap K) :
    0 < M := by
  haveI := essFiniteType_of_exists_finset_closure_eq_top kap hfg
  obtain ⟨D, hD⟩ := Cardinal.lt_aleph0.1 (trdeg_finite_of_essFiniteType (F := kap) (E := K))
  have h1 := Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg p kap K e D hk hD
  have h2 := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p K (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p K _ hK)).2 _ _ hK h1
  have hbD : b ≤ Desingularization.residueTrdeg kap v := by
    refine le_csSup ⟨D, fun m ⟨W', hW'⟩ => card_le_trdeg_of_algebraicIndependent kap (algebraicIndependent_of_algebraicIndependentResidues kap hW') D hD⟩ ⟨W, hW⟩
  have hcD : c ≤ Desingularization.rationalRank v := by
    refine le_csSup ⟨D, fun m ⟨x', hx'⟩ => card_le_trdeg_of_algebraicIndependent kap (algebraicIndependent_of_multiplicativelyIndependentValues kap htr hx') D hD⟩ ⟨x, hx⟩
  rw [hD] at hcork
  have h3 : Desingularization.rationalRank v + Desingularization.residueTrdeg kap v < D := by exact_mod_cast hcork
  omega

end
end Desingularization.LogResolution.DeckTransformations.ValuationPBasis

end ValuationIndependence

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ValuationPBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {p n : ℕ}

noncomputable def wholeFieldTangentModel (ι : K →ₐ[k] P) (t : Fin n → K) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P)
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι Φ) : TangentModelData p ι t n where
  M := ⊤
  a := 0
  pow_mem _ := IntermediateField.mem_top
  base_mem _ := IntermediateField.mem_top
  Φ := Φ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom
  vc :=
    { const := fun h => hΦ.const h.1
      contr := fun h I => hΦ.contr h.1 I
      gen := fun N m c hc => by
        obtain ⟨r, h, a, h1, h2⟩ := hΦ.gen N m c hc
        exact ⟨r, fun s => ⟨h s, IntermediateField.mem_top⟩, a, h1, h2⟩ }
  base m := fun _ _ m' _ => m'.2

lemma hasNormDetectingFibers_at_full_level {ι : K →ₐ[k] P} {t : Fin n → K} (S : TangentModelData p ι t n) : S.HasNormDetectingFibers := by
  classical
  have : IsEmpty (Desingularization.NonarchimedeanAnalysis.FrameIndex n n) := ⟨fun l => absurd l.2 (not_le.2 l.1.2)⟩
  refine ⟨isEmptyElim, fun l => isEmptyElim l, fun G I => ⟨0, ?_⟩⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty G]
  simp [MvPowerSeries.algebraMap_apply]

lemma fiberCloseToConstant_at_full_level {ι : K →ₐ[k] P} {t : Fin n → K} (S : TangentModelData p ι t n) (s e' : ℕ) : HasFiberCloseToConstant k p S s e' :=
  ⟨0, one_pos, fun b hb _ hj => absurd hb (not_lt.2 hj)⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_isLargeValuedField_isometric_card_lt_residueField (hB : FiberSystems.ExistsBigIsometricExtension k) {v : Valuation K ℝ≥0}
    (htr : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
      Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P ∧ (∀ g, ‖ι g‖ = v g) ∧
      (Cardinal.mk (Set.range ι) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := by
  let φ : K →+* Henselization.SpectralValuation.WithValuationAbs v := (WithAbs.equiv (Henselization.SpectralValuation.absoluteValueOfValuation v)).symm.toRingHom
  let _ : Algebra k (Henselization.SpectralValuation.WithValuationAbs v) := (φ.comp (algebraMap k K)).toAlgebra
  have hn : ∀ c : k, c ≠ 0 → ‖algebraMap k (Henselization.SpectralValuation.WithValuationAbs v) c‖ = 1 := fun c hc => by
    have h1 := htr c hc
    change ((v (algebraMap k K c) : ℝ≥0) : ℝ) = 1
    rw [h1]; rfl
  obtain ⟨Q, i1, i2, i3, i, hQ, hI, hc⟩ := hB (Henselization.SpectralValuation.WithValuationAbs v) hn (max (Cardinal.mk K) Cardinal.aleph0)
  let ι : K →ₐ[k] Q :=
    { (i : Henselization.SpectralValuation.WithValuationAbs v →+* Q).comp φ with commutes' := fun c => i.commutes c }
  refine ⟨Q, i1, i2, i3, ι, hQ, fun g => ?_, ?_, ?_⟩
  · change ‖i (φ g)‖ = _
    rw [hI]
    rfl
  · exact (Cardinal.mk_range_le.trans (le_max_left _ _)).trans_lt hc
  · exact (le_max_right _ _).trans_lt hc
end

section
variable {p : ℕ}

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

lemma finAppend_eq_sumElim_finSumFinEquiv_symm {R : Type u} {m m' : ℕ} (x : Fin m → R) (y : Fin m' → R) :
    Fin.append x y = fun i => Sum.elim x y (finSumFinEquiv.symm i) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem isPBasis_finAppend_of_sumElim {R : Type u} [CommRing R] {m m' : ℕ} {x : Fin m → R} {y : Fin m' → R}
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim x y)) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.append x y) := by
  rw [finAppend_eq_sumElim_finSumFinEquiv_symm]
  exact isPBasis_comp_equiv finSumFinEquiv.symm h

end

section
variable {K : Type u} [Field K]

lemma seqOfFin_finAppend_of_lt {m m' : ℕ} (x : Fin m → K) (y : Fin m' → K) (i : ℕ) (hi : i < m) :
    seqOfFin (Fin.append x y) i = x ⟨i, hi⟩ := by
  unfold seqOfFin
  rw [dif_pos (by omega)]
  exact Fin.append_left x y ⟨i, hi⟩

lemma seqOfFin_finAppend_add {m m' : ℕ} (x : Fin m → K) (y : Fin m' → K) (i : ℕ) :
    seqOfFin (Fin.append x y) (m + i) = seqOfFin y i := by
  unfold seqOfFin
  by_cases hi : i < m'
  · rw [dif_pos (by omega), dif_pos hi]
    exact Fin.append_right x y ⟨i, hi⟩
  · rw [dif_neg (by omega), dif_neg hi]
end

section
variable {k : Type u} [Field k] {p : ℕ}

theorem existsInitialState_of_existsVirtualCoordinatesPolydisc [Fact p.Prime] [CharP k p] (hD : ExistsVirtualCoordinatesPolydisc k p) (hB : FiberSystems.ExistsBigIsometricExtension k) : ExistsInitialState k p := by
  intro K _ _ v G htr hvff hth hN hcork
  obtain ⟨a, b, c, d, M, sI, W, x', s', t'', h1, h2, h3, h4, h5⟩ := hN
  have h3' := h5
  let G' : GroundField p K v :=
    { kap := G.kap, e := a + d, s := Fin.append sI s', pb := isPBasis_finAppend_of_sumElim h2, fg := G.fg, triv := G.triv }
  let tt : Fin (a + (b + (c + (d + M)))) → K :=
    Fin.append (fun i => (sI i : K)) (Fin.append W (Fin.append x' (Fin.append (fun i => (s' i : K)) t'')))
  have hsep : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tt := by
    let σ : Fin (a + (b + (c + (d + M)))) ≃ Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))))
    have e : tt = fun i => (Sum.elim (fun i => (sI i : K)) (Sum.elim W (Sum.elim x'
        (Sum.elim (fun i => (s' i : K)) t'')))) (σ i) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      · simp [tt, σ]
    rw [e]
    exact isPBasis_comp_equiv σ h1
  have hW : ∀ i : Fin b, seqOfFin tt (a + (i : ℕ)) = W i := fun i => by
    simp only [tt, seqOfFin_finAppend_add, seqOfFin_finAppend_of_lt _ _ _ i.2]
  have hx : ∀ i : Fin c, seqOfFin tt (a + b + (i : ℕ)) = x' i := fun i => by
    simp only [tt, add_assoc, seqOfFin_finAppend_add, seqOfFin_finAppend_of_lt _ _ _ i.2]
  have hs : ∀ i : Fin (a + d), ((G'.s i : G.kap) : K) =
      if (i : ℕ) < a then seqOfFin tt i else seqOfFin tt (a + b + c + ((i : ℕ) - a)) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [G', Fin.append_left, Fin.val_castAdd, i.2, if_true, tt, seqOfFin_finAppend_of_lt _ _ _ i.2]
    · have h0 : ¬ ((Fin.natAdd a i : ℕ) < a) := by simp
      rw [if_neg h0]
      have h1 : a + b + c + ((Fin.natAdd a i : ℕ) - a) = a + (b + (c + (i : ℕ))) := by simp; omega
      simp only [G', Fin.append_right, h1, tt, seqOfFin_finAppend_add, seqOfFin_finAppend_of_lt _ _ _ i.2]
  have hM : 0 < M := by
    haveI : CharP K p := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.charP_of_charP (k := k)
    haveI : CharP G.kap p := (RingHom.charP_iff_charP (algebraMap G.kap K) p).2 inferInstance
    have hK : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (a + d + b + c + M) := by
      have h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (a + (b + (c + (d + M)))) := ⟨tt, hsep⟩
      rwa [show a + (b + (c + (d + M))) = a + d + b + c + M by omega] at h
    exact pos_of_rationalRank_add_residueTrdeg_lt_trdeg G.kap G.fg G.triv ⟨Fin.append sI s', isPBasis_finAppend_of_sumElim h2⟩ hK h5
      (multiplicativelyIndependentValues_of_isValueGroupModPBasis h4) hcork
  have hsn : a + b + c ≤ a + (b + (c + (d + M))) := by omega
  have hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p tt (a + b + c) := by
    have key : ∀ j : Fin (a + b + c), tt (Fin.castLE hsn j) = Sum.elim (Sum.elim (fun i => (sI i : K)) W) x'
        ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))) j) := by
      have hv : ∀ j : Fin (a + b + c), tt (Fin.castLE hsn j) = seqOfFin tt (j : ℕ) := fun j => by
        unfold seqOfFin
        rw [dif_pos (lt_of_lt_of_le j.2 hsn)]
        rfl
      intro j
      rw [hv]
      refine Fin.addCases (fun j' => ?_) (fun k => ?_) j
      · refine Fin.addCases (fun i => ?_) (fun w => ?_) j'
        · simp only [Fin.val_castAdd, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
            Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
          exact seqOfFin_finAppend_of_lt _ _ _ i.2
        · simp only [Fin.val_castAdd, Fin.val_natAdd, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inr]
          exact hW w
      · simp only [Fin.val_natAdd, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Equiv.refl_apply]
        exact hx k
    let σ0 : Desingularization.NonarchimedeanAnalysis.FinBelow (a + (b + (c + (d + M)))) (a + b + c) ≃ Fin (a + b + c) :=
      { toFun := fun m => ⟨m.1, m.2⟩
        invFun := fun j => ⟨Fin.castLE hsn j, j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hG := isValuationPBasis_comp_equiv (σ0.trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))) (isValuationPBasis_sumElim h3 h4)
    have hfun : (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow (a + (b + (c + (d + M)))) (a + b + c) => tt m.1) = fun m =>
        Sum.elim (Sum.elim (fun i => (sI i : K)) W) x' ((σ0.trans (finSumFinEquiv.symm.trans
          (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))) m) := by
      funext m
      exact key (σ0 m)
    rw [← hfun] at hG
    exact hG
  have hF : ValuedPBasisFrame k p v G' tt (a + b + c) d := by
    refine ⟨hvff, hth, hsep, hgr, by omega, ⟨a, b, c, rfl, by omega, by omega, hs, ?_, ?_⟩⟩
    · intro cc hck hc
      simp only [hW, hx]
      exact valuation_sum_residue_value_monomials_eq_sup G.kap G.triv h3' (multiplicativelyIndependentValues_of_isValueGroupModPBasis h4) cc hck hc
    · intro bb hbb
      simp only [hx, map_prod, map_zpow₀] at hbb
      exact (multiplicativelyIndependentValues_of_isValueGroupModPBasis h4).2 bb hbb
  refine ⟨G', rfl, _, tt, a + b + c, d, hF, ?_⟩
  obtain ⟨P, i1, i2, i3, ι, hBig, hι, hsm⟩ := exists_isLargeValuedField_isometric_card_lt_residueField hB htr
  have hPF := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued hF htr
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := hD K v hPF (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hF) _ tt (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) P hBig ι hι
  let S := wholeFieldTangentModel ι tt Φ hΦ
  exact ⟨P, i1, i2, i3, ι, hBig, hι, hsm, S, hasNormDetectingFibers_at_full_level S, fiberCloseToConstant_at_full_level S _ _⟩

theorem hasNormalFormEverywhere : HasNormalFormEverywhere k p := by
  intro K P _ _ _ _ _ v G η _ _ _ _ n t j hj S _
  exact ⟨_, _, IdentityCoordinates.isQuotientCoordinates_whole_X S hj⟩

end
end Desingularization.LogResolution.DeckTransformations.ValuationPBasis
