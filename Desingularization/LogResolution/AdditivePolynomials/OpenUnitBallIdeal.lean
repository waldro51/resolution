module

public import Desingularization.LogResolution.AdditivePolynomials.PowerCombinationApproximation

@[expose] public section

section PowerCombinationApprox

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [Fact p.Prime] [CharP P p]

lemma isPowerCombinationApprox_mul_monomialEval (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : IsAffinoidGenerated K' C a)
    {j : ℕ} (u : Fin j → K') (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (A : Subring P) (hCA : ∀ x ∈ C, x ∈ A)
    {s : ℕ} (z : Fin s → P) {ε : ℝ} (hε : 0 ≤ ε)
    (hgen : ∀ (I : Fin j → Fin p) (J : Fin r → Fin p),
      IsPowerCombinationApprox p A z ε (evalMonomial (fun m => (u m : P)) I * evalMonomial a J))
    (cK : P) (hcK : cK ∈ K') (hcK1 : ‖cK‖ ≤ 1) (K : Fin r →₀ ℕ) :
    IsPowerCombinationApprox p A z ε (cK * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨b, hb⟩ := hopb.1 ⟨cK, hcK⟩
  have hb1 : ∀ I, ‖(b I : P)‖ ≤ 1 := fun I => by
    have h := (hopb.2 b I).1
    rw [← hb] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp (h.trans hcK1)
  have hcP : cK = ∑ I, evalMonomial (fun m => (u m : P)) I * (b I : P) ^ p := by
    have := congrArg (fun x : K' => (x : P)) hb
    simpa [evalMonomial] using this
  have hKC : ∀ x ∈ K', x ∈ C := fun x hx => haff.2.2.1 hx
  rw [hcP, Finset.sum_mul]
  refine isPowerCombinationApprox_sum hε _ _ fun I _ => ?_
  rw [monomialEval_eq_evalMonomial_mul_pow hp a K]
  set W := ∏ ν, a ν ^ (K ν / p)
  have hW : W ∈ C := C.prod_mem fun ν _ => C.pow_mem (haff.1 ν).1 _
  have hW1 : ‖W‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
      (fun ν _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (haff.1 ν).2)
  rw [show evalMonomial (fun m => (u m : P)) I * (b I : P) ^ p *
      (evalMonomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p)) * W ^ p) =
      (evalMonomial (fun m => (u m : P)) I * evalMonomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p))) *
        ((b I : P) * W) ^ p by ring]
  refine isPowerCombinationApprox_mul_pow hε (hgen I _) _ (hCA _ (C.mul_mem (hKC _ (b I).2) hW)) ?_
  rw [norm_mul]; exact mul_le_one₀ (hb1 I) (norm_nonneg _) hW1

lemma isPowerCombinationApprox_of_mem (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : IsAffinoidGenerated K' C a)
    {j : ℕ} (u : Fin j → K') (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (A : Subring P) (hCA : ∀ x ∈ C, x ∈ A)
    {s : ℕ} (z : Fin s → P) {ε : ℝ} (hε : 0 < ε)
    (hgen : ∀ (I : Fin j → Fin p) (J : Fin r → Fin p),
      IsPowerCombinationApprox p A z ε (evalMonomial (fun m => (u m : P)) I * evalMonomial a J))
    (x : P) (hx : x ∈ C) (hx1 : ‖x‖ ≤ 1) : IsPowerCombinationApprox p A z ε x := by
  obtain ⟨F, c, hc, hxF⟩ := exists_norm_sub_sum_monomialEval_le K' C a haff x hx ε hε
  rw [show x = (x - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K) + ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K by ring]
  exact isPowerCombinationApprox_add (isPowerCombinationApprox_of_norm_le hxF) (isPowerCombinationApprox_sum hε.le _ _ fun K _ =>
    isPowerCombinationApprox_mul_monomialEval K' C a haff u hopb A hCA z hε.le hgen (c K) (hc K).1 ((hc K).2.trans hx1) K)

lemma isPowerCombinationApprox_of_mem_closureLocalization (C : Subring P) (f : C) (hf1 : ‖(f : P)‖ = 1) (hf : (f : P) ≠ 0) {s : ℕ}
    (z : Fin s → P) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (happ : ∀ x ∈ C, ‖x‖ ≤ 1 → IsPowerCombinationApprox p (closureLocalization C f hf) z ε x)
    (y : P) (hy : y ∈ closureLocalization C f hf) (hy1 : ‖y‖ ≤ 1) : IsPowerCombinationApprox p (closureLocalization C f hf) z ε y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h := hy
  rw [← SetLike.mem_coe, coe_closureLocalization, Metric.mem_closure_iff] at h
  obtain ⟨b, ⟨x, e, rfl⟩, hb⟩ := h ε hε
  rw [dist_eq_norm] at hb
  have hfE : ∀ n : ℕ, ‖(f : P) ^ n‖ = 1 := fun n => by rw [norm_pow, hf1, one_pow]
  have hx1 : ‖(x : P)‖ ≤ 1 := by
    have h2 := norm_sub_le_max y (y - (x : P) / (f : P) ^ e)
    rw [sub_sub_cancel, norm_div, hfE, div_one] at h2
    exact h2.trans (max_le hy1 (hb.le.trans hε1))
  have hpe : (p - 1) * e + e = e * p := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hid : (x : P) / (f : P) ^ e = ((x : P) * (f : P) ^ ((p - 1) * e)) * (((f : P) ^ e)⁻¹) ^ p := by
    rw [inv_pow, ← pow_mul, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← hpe, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf), one_mul]
  have hxx : (x : P) * (f : P) ^ ((p - 1) * e) ∈ C := C.mul_mem x.2 (C.pow_mem f.2 _)
  have key := isPowerCombinationApprox_mul_pow hε.le (happ _ hxx (by rw [norm_mul, hfE, mul_one]; exact hx1))
    (((f : P) ^ e)⁻¹) (inv_pow_mem_closureLocalization C f hf e) (by rw [norm_inv, hfE, inv_one])
  rw [← hid] at key
  rw [show y = (y - (x : P) / (f : P) ^ e) + (x : P) / (f : P) ^ e by ring]
  exact isPowerCombinationApprox_add (isPowerCombinationApprox_of_norm_le hb.le) key
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end PowerCombinationApprox

section LocalizationClosureOrthonormalPBasis

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [Fact p.Prime] [CharP P p]

theorem isOrthonormalPBasisOfRing_closureLocalization (P₀ K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) {j : ℕ}
    (u : Fin j → K') (hsc : IsPerfectWithFullValueGroup p P₀) (hP0 : P₀ ≤ K') (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (haff : IsAffinoidGenerated K' C a)
    (f : C) (hf1 : ‖(f : P)‖ = 1) {s : ℕ} (z : Fin s → P) (hzC : ∀ i, z i ∈ C)
    (hz1 : ∀ i, ‖z i‖ ≤ 1)
    (hInd : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) →
      ‖∑ I, evalMonomial z I * c I ^ p‖ < 1 → ∀ I, ‖c I‖ < 1)
    (hSp : ∀ y ∈ C, ‖y‖ ≤ 1 → ∃ (e : ℕ) (c : (Fin s → Fin p) → P),
      (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) ∧ ‖(f : P) ^ (p * e) * y - ∑ I, evalMonomial z I * c I ^ p‖ < 1)
    (hf : (f : P) ≠ 0) : IsOrthonormalPBasisOfRing p (closureLocalization C f hf) z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  set A := closureLocalization C f hf
  have hCA : ∀ x ∈ C, x ∈ A := fun x hx => mem_closureLocalization_of_mem C f hf hx
  have hKC : ∀ x ∈ K', x ∈ C := fun x hx => haff.2.2.1 hx
  have hP0A : ∀ x ∈ P₀, x ∈ A := fun x hx => hCA x (hKC x (hP0 hx))
  have hfE : ∀ n : ℕ, ‖(f : P) ^ n‖ = 1 := fun n => by rw [norm_pow, hf1, one_pow]
  have hu1 : ∀ m, ‖(u m : P)‖ ≤ 1 := (hopb.2 0 (fun _ => ⟨0, hp⟩)).2
  have hgC : ∀ (I : Fin j → Fin p) (J : Fin r → Fin p),
      evalMonomial (fun m => (u m : P)) I * evalMonomial a J ∈ C ∧ ‖evalMonomial (fun m => (u m : P)) I * evalMonomial a J‖ ≤ 1 :=
    fun I J => ⟨C.mul_mem (C.prod_mem fun m _ => C.pow_mem (hKC _ (u m).2) _)
      (C.prod_mem fun ν _ => C.pow_mem (haff.1 ν).1 _), by
        rw [norm_mul]
        exact mul_le_one₀ (norm_evalMonomial_le_one _ hu1 I) (norm_nonneg _)
          (norm_evalMonomial_le_one a (fun ν => (haff.1 ν).2) J)⟩
  have hgen1 : ∀ g : (Fin j → Fin p) × (Fin r → Fin p), ∃ ρ : ℝ, ρ < 1 ∧ ∀ ε, ρ ≤ ε →
      IsPowerCombinationApprox p A z ε (evalMonomial (fun m => (u m : P)) g.1 * evalMonomial a g.2) := by
    rintro ⟨I, J⟩
    obtain ⟨e, c, hc, hlt⟩ := hSp _ (hgC I J).1 (hgC I J).2
    refine ⟨_, hlt, fun ε hρ => ⟨fun I' => c I' * ((f : P) ^ e)⁻¹, fun I' =>
      ⟨A.mul_mem (hCA _ (hc I').1) (inv_pow_mem_closureLocalization C f hf e), by
        rw [norm_mul, norm_inv, hfE, inv_one, mul_one]; exact (hc I').2⟩, ?_⟩⟩
    have : evalMonomial (fun m => (u m : P)) I * evalMonomial a J -
        ∑ I', evalMonomial z I' * (c I' * ((f : P) ^ e)⁻¹) ^ p =
        ((f : P) ^ (p * e) * (evalMonomial (fun m => (u m : P)) I * evalMonomial a J) - ∑ I', evalMonomial z I' * c I' ^ p) *
          (((f : P) ^ e)⁻¹) ^ p := by
      rw [sub_mul, Finset.sum_mul]
      congr 1
      · rw [inv_pow, ← pow_mul, mul_comm p e, mul_comm ((f : P) ^ (e * p)), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hf), mul_one]
      · refine Finset.sum_congr rfl fun I' _ => ?_; ring
    rw [this, norm_mul, norm_pow, norm_inv, hfE, inv_one, one_pow, mul_one]; exact hρ
  choose ρ hρ1 hρ using hgen1
  obtain ⟨g0, hg0⟩ := Finite.exists_max ρ
  set ε := max (1 / 2 : ℝ) (ρ g0) with hεdef
  have hε0 : 0 < ε := lt_max_of_lt_left (by norm_num)
  have hε1 : ε < 1 := max_lt (by norm_num) (hρ1 g0)
  obtain ⟨μ, hμP, hμ⟩ := hsc.2 (ε ^ ((p : ℝ)⁻¹)) (Real.rpow_nonneg hε0.le _)
  have hμp : ‖μ‖ ^ p = ε := by rw [hμ]; exact Real.rpow_inv_natCast_pow hε0.le hp.ne'
  have hμ0 : μ ≠ 0 := by
    intro h; rw [h, norm_zero, zero_pow hp.ne'] at hμp; linarith
  have hμ1 : ‖μ‖ < 1 := by
    by_contra h; push Not at h
    have := one_le_pow₀ (n := p) h; linarith
  have hgen : ∀ I J, IsPowerCombinationApprox p A z ε (evalMonomial (fun m => (u m : P)) I * evalMonomial a J) := fun I J =>
    hρ (I, J) ε ((hg0 (I, J)).trans (le_max_right _ _))
  have happC := isPowerCombinationApprox_of_mem K' C a haff u hopb A hCA z hε0 hgen
  have hstep := isPowerCombinationApprox_of_mem_closureLocalization C f hf1 hf z hε0 hε1.le happC
  refine ⟨fun i => ⟨hCA _ (hzC i), hz1 i⟩, fun y hy => ?_, fun c hc J => ?_⟩
  · refine exists_eq_sum_evalMonomial_mul_pow_of_approx A (isClosed_closureLocalization C f hf) z (fun i => hCA _ (hzC i)) μ hμ0 (hP0A _ hμP)
      (hP0A _ (P₀.inv_mem hμP)) hμ1 (fun y hy hy1 => by rw [hμp]; exact hstep y hy hy1) ?_ y hy
    intro ρ' hρ'
    obtain ⟨l, hlP, hl⟩ := hsc.2 ρ' hρ'.le
    exact ⟨l, hP0A _ hlP, hP0A _ (P₀.inv_mem hlP), hl⟩
  · refine norm_pow_le_norm_sum_evalMonomial_mul_pow C f hf1 z hz1 hInd hf (fun ρ' hρ' => ?_) c hc J
    obtain ⟨l, hlP, hl⟩ := hsc.2 ρ' hρ'.le
    exact ⟨l, hKC _ (hP0 hlP), hl⟩
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end LocalizationClosureOrthonormalPBasis

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBall (S : Subring P) : Subring S where
  carrier := {x | ‖(x : P)‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    show ‖(x : P) * (y : P)‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by show ‖(1 : P)‖ ≤ 1; simp
  add_mem' := by
    intro x y hx hy
    show ‖(x : P) + (y : P)‖ ≤ 1
    exact (norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by show ‖(0 : P)‖ ≤ 1; simp
  neg_mem' := by
    intro x hx
    show ‖-(x : P)‖ ≤ 1
    rw [norm_neg]; exact hx

def openUnitBallIdeal (S : Subring P) : Ideal (unitBall S) where
  carrier := {x | ‖((x : S) : P)‖ < 1}
  add_mem' := by
    intro x y hx hy
    show ‖((x : S) : P) + ((y : S) : P)‖ < 1
    exact (norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by show ‖(0 : P)‖ < 1; simp
  smul_mem' := by
    intro c x hx
    show ‖((c : S) : P) * ((x : S) : P)‖ < 1
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hx

lemma mem_openUnitBallIdeal_iff {S : Subring P} (x : unitBall S) : x ∈ openUnitBallIdeal S ↔ ‖((x : S) : P)‖ < 1 := Iff.rfl

lemma mk_eq_mk_iff_norm_sub_lt_one {S : Subring P} (x y : unitBall S) :
    Ideal.Quotient.mk (openUnitBallIdeal S) x = Ideal.Quotient.mk (openUnitBallIdeal S) y ↔ ‖((x : S) : P) - ((y : S) : P)‖ < 1 :=
  Ideal.Quotient.eq

lemma mk_eq_zero_iff_norm_lt_one {S : Subring P} (x : unitBall S) :
    Ideal.Quotient.mk (openUnitBallIdeal S) x = 0 ↔ ‖((x : S) : P)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

instance instIsPrimeOpenUnitBallIdeal (S : Subring P) : (openUnitBallIdeal S).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one, mem_openUnitBallIdeal_iff]
    show ¬ ‖(1 : P)‖ < 1
    simp
  mem_or_mem' := by
    intro x y hxy
    rw [mem_openUnitBallIdeal_iff, mem_openUnitBallIdeal_iff]
    rw [mem_openUnitBallIdeal_iff] at hxy
    change ‖((x : S) : P) * ((y : S) : P)‖ < 1 at hxy
    by_contra h
    push Not at h
    rw [norm_mul] at hxy
    nlinarith [h.1, h.2]

instance instIsMaximalOpenUnitBallIdeal (K' : Subfield P) : (openUnitBallIdeal K'.toSubring).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(instIsPrimeOpenUnitBallIdeal _).ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).mpr h, fun J x hLe hx hxJ => ?_⟩
  rw [mem_openUnitBallIdeal_iff] at hx
  have hx1 : ‖((x : K'.toSubring) : P)‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
  have hx0 : ((x : K'.toSubring) : P) ≠ 0 := by
    intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  let y : unitBall K'.toSubring := ⟨⟨((x : K'.toSubring) : P)⁻¹, K'.inv_mem (x : K'.toSubring).2⟩,
    show ‖((x : K'.toSubring) : P)⁻¹‖ ≤ 1 by rw [norm_inv, hx1, inv_one]⟩
  have : y * x = 1 := Subtype.ext (Subtype.ext (inv_mul_cancel₀ hx0))
  rw [← this]; exact J.mul_mem_left y hxJ
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
