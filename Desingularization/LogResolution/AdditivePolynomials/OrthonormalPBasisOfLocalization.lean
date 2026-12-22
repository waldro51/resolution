module

public import Desingularization.LogResolution.AdditivePolynomials.PowerCombinationApproximation
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section OpenUnitBallIdeal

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

end OpenUnitBallIdeal

section ResidueMap

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_natCast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] [CharP P p] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : P)‖ = 1 := by
  have hp := (Fact.out : p.Prime)
  have hx : (n : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h
  have h1 := ZMod.pow_card_sub_one_eq_one hx
  have h2 := congrArg (ZMod.castHom (dvd_refl p) P) h1
  rw [map_pow, map_natCast, map_one] at h2
  have h3 : ‖(n : P)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.two_le; omega)).mp h3

lemma coe_natCast_unitBall (S : Subring P) (n : ℕ) : (((n : unitBall S) : S) : P) = n := by
  induction n with
  | zero => rfl
  | succ n ih => push_cast; rfl

instance instCharPResidueField (K' : Subfield P) {p : ℕ} [Fact p.Prime] [CharP P p] :
    CharP (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) p := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (openUnitBallIdeal K'.toSubring)), mk_eq_zero_iff_norm_lt_one, coe_natCast_unitBall]
  constructor
  · intro h
    by_contra hn
    rw [norm_natCast_eq_one_of_not_dvd n hn] at h
    exact lt_irrefl _ h
  · intro h
    rw [(CharP.cast_eq_zero_iff P p n).mpr h, norm_zero]
    exact one_pos

def ballInclusion (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) :
    unitBall K'.toSubring →+* unitBall C where
  toFun x := ⟨⟨((x : K'.toSubring) : P), h (x : K'.toSubring).2⟩, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def residueMap (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) :
    (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) →+* (unitBall C ⧸ openUnitBallIdeal C) :=
  Ideal.quotientMap (openUnitBallIdeal C) (ballInclusion K' C h) (fun _ hx => hx)

lemma residueMap_mk (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) (x : unitBall K'.toSubring) :
    residueMap K' C h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ballInclusion K' C h x) :=
  Ideal.quotientMap_mk

theorem finiteType_of_isAffinoidGenerated [CompleteSpace P] (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P)
    (haff : IsAffinoidGenerated K' C a) :
    letI := (residueMap K' C haff.2.2.1).toAlgebra
    Algebra.FiniteType (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) := by
  classical
  letI := (residueMap K' C haff.2.2.1).toAlgebra
  let ahat : Fin r → unitBall C := fun ν => ⟨⟨a ν, (haff.1 ν).1⟩, (haff.1 ν).2⟩
  let abar : Fin r → unitBall C ⧸ openUnitBallIdeal C := fun ν => Ideal.Quotient.mk _ (ahat ν)
  refine ⟨⟨Finset.univ.image abar, ?_⟩⟩
  rw [eq_top_iff]
  rintro yb -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  obtain ⟨F, c, hc, hF⟩ := exists_norm_sub_sum_monomialEval_le K' C a haff _ (y : C).2 (1 / 2) (by norm_num)
  have hc1 : ∀ K, ‖c K‖ ≤ 1 := fun K => (hc K).2.trans y.2
  let ck : (Fin r →₀ ℕ) → unitBall K'.toSubring := fun K => ⟨⟨c K, (hc K).1⟩, hc1 K⟩
  let e : unitBall C := ∑ K ∈ F, ballInclusion K' C haff.2.2.1 (ck K) * ∏ ν, ahat ν ^ (K ν)
  have he : ((e : C) : P) = ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K := by
    simp only [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    push_cast
    rfl
  have hye : Ideal.Quotient.mk (openUnitBallIdeal C) y = Ideal.Quotient.mk (openUnitBallIdeal C) e :=
    (mk_eq_mk_iff_norm_sub_lt_one _ _).mpr (by rw [he]; exact hF.trans_lt (by norm_num))
  rw [hye, map_sum]
  refine Subalgebra.sum_mem _ fun K _ => ?_
  rw [map_mul, map_prod]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun ν _ => ?_)
  · have : Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C haff.2.2.1 (ck K)) =
        algebraMap (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C)
          (Ideal.Quotient.mk _ (ck K)) := (residueMap_mk _ _ _ _).symm
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  · rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [abar])) _
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end ResidueMap

section ResidueRingExpansion

section ResidueActionPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {C : Subring P}
  {D : ℕ → C → C}

def actionCoeffOnBall (hD : IsLiftedGaAction K' C D) (m : ℕ) (x : unitBall C) : unitBall C := ⟨D m x, (hD.le m x x.2).1⟩

lemma coe_actionCoeffOnBall (hD : IsLiftedGaAction K' C D) (m : ℕ) (x : unitBall C) : ((actionCoeffOnBall hD m x : C) : P) = (D m x : P) := rfl

lemma norm_sub_actionCoeffOnBall_lt_one (hD : IsLiftedGaAction K' C D) (m : ℕ) (x y : unitBall C) (h : ‖((x : C) : P) - ((y : C) : P)‖ < 1) :
    ‖((actionCoeffOnBall hD m x : C) : P) - ((actionCoeffOnBall hD m y : C) : P)‖ < 1 := by
  set w : C := (x : C) - (y : C) with hw
  have hw' : ‖(w : P)‖ < 1 := h
  have h1 := hD.add m w y hw'.le y.2
  have hwy : w + (y : C) = x := sub_add_cancel _ _
  rw [hwy] at h1
  have h2 := (hD.le m w hw'.le).2 hw'
  rw [coe_actionCoeffOnBall, coe_actionCoeffOnBall]
  have : (D m x : P) - (D m y : P) = ((D m x - D m w - D m y : C) : P) + (D m w : P) := by
    push_cast; ring
  rw [this]; exact (norm_add_le_max _ _).trans_lt (max_lt h1 h2)

noncomputable def ballRepresentative (yb : unitBall C ⧸ openUnitBallIdeal C) : unitBall C :=
  Classical.choose (Ideal.Quotient.mk_surjective yb)

lemma mk_ballRepresentative (yb : unitBall C ⧸ openUnitBallIdeal C) : Ideal.Quotient.mk (openUnitBallIdeal C) (ballRepresentative yb) = yb :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective yb)

noncomputable def residueActionCoeff (hD : IsLiftedGaAction K' C D) (m : ℕ) (yb : unitBall C ⧸ openUnitBallIdeal C) : unitBall C ⧸ openUnitBallIdeal C :=
  Ideal.Quotient.mk (openUnitBallIdeal C) (actionCoeffOnBall hD m (ballRepresentative yb))

lemma residueActionCoeff_mk (hD : IsLiftedGaAction K' C D) (m : ℕ) (x : unitBall C) :
    residueActionCoeff hD m (Ideal.Quotient.mk (openUnitBallIdeal C) x) = Ideal.Quotient.mk (openUnitBallIdeal C) (actionCoeffOnBall hD m x) :=
  (mk_eq_mk_iff_norm_sub_lt_one _ _).mpr (norm_sub_actionCoeffOnBall_lt_one hD m _ _ ((mk_eq_mk_iff_norm_sub_lt_one _ _).mp (mk_ballRepresentative _)))

lemma finite_support_residueActionCoeff (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) :
    (Function.support (fun m => residueActionCoeff hD m yb)).Finite := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  obtain ⟨M, hM⟩ := hD.fin x x.2
  refine (Set.finite_Iic M).subset fun m hm => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hm (by show residueActionCoeff hD m _ = 0; rw [residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one]; exact hM m h)

noncomputable def residueActionPolynomial (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) : Polynomial (unitBall C ⧸ openUnitBallIdeal C) :=
  ∑ m ∈ (finite_support_residueActionCoeff hD yb).toFinset, Polynomial.monomial m (residueActionCoeff hD m yb)

lemma coeff_residueActionPolynomial (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) (m : ℕ) :
    (residueActionPolynomial hD yb).coeff m = residueActionCoeff hD m yb := by
  classical
  rw [residueActionPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
    exact h.symm

lemma residueActionCoeff_zero (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) : residueActionCoeff hD 0 yb = yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  rw [residueActionCoeff_mk]; congr 1; exact Subtype.ext (hD.zero x)

lemma residueActionCoeff_ballInclusion (hD : IsLiftedGaAction K' C D) (h : K'.toSubring ≤ C) (c : unitBall K'.toSubring) (m : ℕ) :
    residueActionCoeff hD m (Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c)) =
      if m = 0 then Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c) else 0 := by
  split_ifs with hm
  · rw [hm, residueActionCoeff_zero]
  · rw [residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffOnBall]
    exact hD.base m _ (Nat.pos_of_ne_zero hm) (c : K'.toSubring).2 c.2

lemma residueActionPolynomial_ballInclusion (hD : IsLiftedGaAction K' C D) (h : K'.toSubring ≤ C) (c : unitBall K'.toSubring) :
    residueActionPolynomial hD (Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c)) =
      Polynomial.C (Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c)) := by
  ext m; rw [coeff_residueActionPolynomial, residueActionCoeff_ballInclusion hD h, Polynomial.coeff_C]

lemma residueActionPolynomial_one (hD : IsLiftedGaAction K' C D) (h : K'.toSubring ≤ C) : residueActionPolynomial hD 1 = 1 := by
  have := residueActionPolynomial_ballInclusion hD h 1
  rwa [map_one, map_one, Polynomial.C_1] at this

lemma residueActionPolynomial_zero (hD : IsLiftedGaAction K' C D) : residueActionPolynomial hD 0 = 0 := by
  ext m
  rw [coeff_residueActionPolynomial, Polynomial.coeff_zero]
  conv_lhs => rw [← map_zero (Ideal.Quotient.mk (openUnitBallIdeal C))]
  rw [residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffOnBall]
  exact (hD.le m 0 (by simp)).2 (by simp)

lemma residueActionPolynomial_add (hD : IsLiftedGaAction K' C D) (xb yb : unitBall C ⧸ openUnitBallIdeal C) :
    residueActionPolynomial hD (xb + yb) = residueActionPolynomial hD xb + residueActionPolynomial hD yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  ext m
  rw [Polynomial.coeff_add, coeff_residueActionPolynomial, coeff_residueActionPolynomial, coeff_residueActionPolynomial, ← map_add, residueActionCoeff_mk, residueActionCoeff_mk, residueActionCoeff_mk,
    ← map_add, mk_eq_mk_iff_norm_sub_lt_one]
  have h1 := hD.add m x y x.2 y.2
  have e : ((x + y : unitBall C) : C) = (x : C) + (y : C) := rfl
  rw [coe_actionCoeffOnBall, e]
  have : ((actionCoeffOnBall hD m x + actionCoeffOnBall hD m y : unitBall C) : C) = D m x + D m y := rfl
  rw [this]
  push_cast at h1 ⊢
  rwa [sub_add_eq_sub_sub]

lemma residueActionPolynomial_mul (hD : IsLiftedGaAction K' C D) (xb yb : unitBall C ⧸ openUnitBallIdeal C) :
    residueActionPolynomial hD (xb * yb) = residueActionPolynomial hD xb * residueActionPolynomial hD yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  ext m
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_residueActionPolynomial,
    ← map_mul, residueActionCoeff_mk]
  simp only [coeff_residueActionPolynomial, residueActionCoeff_mk]
  simp only [← map_mul, ← map_sum]
  rw [mk_eq_mk_iff_norm_sub_lt_one]
  have h1 := hD.mul m x y x.2 y.2
  have e : ((x * y : unitBall C) : C) = (x : C) * (y : C) := rfl
  rw [coe_actionCoeffOnBall, e]
  push_cast at h1 ⊢
  exact h1

lemma residueActionCoeff_residueActionCoeff (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) (l m : ℕ) :
    residueActionCoeff hD l (residueActionCoeff hD m yb) = ((l + m).choose l : unitBall C ⧸ openUnitBallIdeal C) * residueActionCoeff hD (l + m) yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  rw [residueActionCoeff_mk, residueActionCoeff_mk, residueActionCoeff_mk, ← map_natCast (Ideal.Quotient.mk (openUnitBallIdeal C)), ← map_mul, mk_eq_mk_iff_norm_sub_lt_one]
  have h1 := hD.iter l m x x.2
  rw [coe_actionCoeffOnBall]
  have : (((((l + m).choose l : unitBall C) * actionCoeffOnBall hD (l + m) x : unitBall C) : C) : P) =
      (((l + m).choose l : C) : P) * (D (l + m) x : P) := by
    push_cast; rfl
  rw [this]
  push_cast at h1 ⊢
  exact h1
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end ResidueActionPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma mk_sum_evalMonomial_mul_pow {S : Subring P} {s p : ℕ} (zz : Fin s → unitBall S) (cc : (Fin s → Fin p) → unitBall S) :
    ∑ I, (∏ i, (Ideal.Quotient.mk (openUnitBallIdeal S) (zz i)) ^ (I i : ℕ)) * (Ideal.Quotient.mk (openUnitBallIdeal S) (cc I)) ^ p =
      Ideal.Quotient.mk (openUnitBallIdeal S) (∑ I, (∏ i, zz i ^ (I i : ℕ)) * cc I ^ p) := by
  simp only [map_sum, map_mul, map_prod, map_pow]

lemma coe_sum_evalMonomial_mul_pow {S : Subring P} {s p : ℕ} (zz : Fin s → unitBall S) (cc : (Fin s → Fin p) → unitBall S) :
    (((∑ I, (∏ i, zz i ^ (I i : ℕ)) * cc I ^ p : unitBall S) : S) : P) =
      ∑ I, evalMonomial (fun i => ((zz i : S) : P)) I * ((cc I : S) : P) ^ p := by
  push_cast; rfl

noncomputable instance instFieldResidueRing (K' : Subfield P) : Field (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) :=
  Ideal.Quotient.field _

lemma exists_eq_sum_evalMonomial_mul_pow (K' : Subfield P) {p : ℕ} [Fact p.Prime] {j : ℕ} (u : Fin j → K') (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (hu1 : ∀ m, ‖(u m : P)‖ ≤ 1) (x : unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) :
    ∃ c : (Fin j → Fin p) → unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring,
      x = ∑ I, evalMonomial (fun m => Ideal.Quotient.mk (openUnitBallIdeal K'.toSubring)
        (⟨⟨(u m : P), (u m).2⟩, hu1 m⟩ : unitBall K'.toSubring)) I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := hopb.1 ⟨((x0 : K'.toSubring) : P), (x0 : K'.toSubring).2⟩
  have hb1 : ∀ I, ‖(b I : P)‖ ≤ 1 := fun I => by
    have h := (hopb.2 b I).1
    rw [← hb] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp (h.trans x0.2)
  let uh : Fin j → unitBall K'.toSubring := fun m => ⟨⟨(u m : P), (u m).2⟩, hu1 m⟩
  let bh : (Fin j → Fin p) → unitBall K'.toSubring := fun I => ⟨⟨(b I : P), (b I).2⟩, hb1 I⟩
  refine ⟨fun I => Ideal.Quotient.mk _ (bh I), ?_⟩
  have hx : x0 = ∑ I, (∏ m, uh m ^ (I m : ℕ)) * bh I ^ p := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_sum_evalMonomial_mul_pow]
    have := congrArg (fun x : K' => (x : P)) hb
    simpa [evalMonomial] using this
  rw [hx, ← mk_sum_evalMonomial_mul_pow]
  rfl
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end ResidueRingExpansion

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

theorem hasOrthonormalPBasisOfLocalization_of_hasPBasis {p : ℕ} [Fact p.Prime] (hGa : HasPBasisAfterInvertingInvariant.{u} p) : HasOrthonormalPBasisOfLocalization.{u} p := by
  intro P _ _ _ _ P₀ K' C r a j u D hsc hP0 hK hopb haff hD
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hKC : K'.toSubring ≤ C := haff.2.2.1
  letI : Algebra (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) :=
    (residueMap K' C hKC).toAlgebra
  have hFT : Algebra.FiniteType (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) :=
    finiteType_of_isAffinoidGenerated K' C a haff
  have hu1 : ∀ m, ‖(u m : P)‖ ≤ 1 := (hopb.2 0 (fun _ => ⟨0, hp⟩)).2
  let γ : (unitBall C ⧸ openUnitBallIdeal C) →ₐ[unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring] Polynomial (unitBall C ⧸ openUnitBallIdeal C) :=
    { toFun := residueActionPolynomial hD
      map_one' := residueActionPolynomial_one hD hKC
      map_mul' := residueActionPolynomial_mul hD
      map_zero' := residueActionPolynomial_zero hD
      map_add' := residueActionPolynomial_add hD
      commutes' := fun c => by
        obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [Polynomial.algebraMap_apply, RingHom.algebraMap_toAlgebra, residueMap_mk]
        exact residueActionPolynomial_ballInclusion hD hKC c0 }
  have hγ : ∀ g, γ g = residueActionPolynomial hD g := fun _ => rfl
  obtain ⟨fb, s, zb, hf0, hγf, hind, hspan⟩ := hGa _ _ j _ (exists_eq_sum_evalMonomial_mul_pow K' u hopb hu1) γ
    (fun g => by rw [hγ, coeff_residueActionPolynomial, residueActionCoeff_zero])
    (fun g l m => by rw [hγ, hγ, coeff_residueActionPolynomial, coeff_residueActionPolynomial, coeff_residueActionPolynomial, residueActionCoeff_residueActionCoeff])
  obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective fb
  choose z0 hz0 using fun i => Ideal.Quotient.mk_surjective (zb i)
  have hf1 : ‖((f0 : C) : P)‖ = 1 :=
    le_antisymm f0.2 (not_lt.mp fun h => hf0 ((mk_eq_zero_iff_norm_lt_one _).mpr h))
  have hf : ((f0 : C) : P) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf1
    exact zero_ne_one hf1
  refine ⟨f0, closureLocalization C f0 hf, s, fun i => ((z0 i : C) : P), hf1, fun m hm => ?_, coe_closureLocalization C f0 hf,
    fun i => (z0 i : C).2, ?_⟩
  · have h1 := congrArg (fun q => Polynomial.coeff q m) hγf
    simp only [hγ] at h1
    rw [coeff_residueActionPolynomial, Polynomial.coeff_C, if_neg hm.ne', residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffOnBall] at h1
    exact h1
  refine isOrthonormalPBasisOfRing_closureLocalization P₀ K' C a u hsc hP0 hopb haff f0 hf1 _ (fun i => (z0 i : C).2)
    (fun i => (z0 i).2) ?_ ?_ hf
  · intro c hc hlt
    let cc : (Fin s → Fin p) → unitBall C := fun I => ⟨⟨c I, (hc I).1⟩, (hc I).2⟩
    have h0 := hind (fun I => Ideal.Quotient.mk (openUnitBallIdeal C) (cc I)) (by
      simp only [← hz0]
      rw [mk_sum_evalMonomial_mul_pow, mk_eq_zero_iff_norm_lt_one, coe_sum_evalMonomial_mul_pow]
      exact hlt)
    intro I
    have h2 := congrFun h0 I
    rw [Pi.zero_apply, mk_eq_zero_iff_norm_lt_one] at h2
    exact h2
  · intro y hyC hy1
    obtain ⟨e, cb, he⟩ := hspan (Ideal.Quotient.mk (openUnitBallIdeal C) ⟨⟨y, hyC⟩, hy1⟩)
    choose c0 hc0 using fun I => Ideal.Quotient.mk_surjective (cb I)
    refine ⟨e, fun I => ((c0 I : C) : P), fun I => ⟨(c0 I : C).2, (c0 I).2⟩, ?_⟩
    simp only [← hz0, ← hc0] at he
    rw [mk_sum_evalMonomial_mul_pow, ← map_pow, ← map_mul, mk_eq_mk_iff_norm_sub_lt_one, coe_sum_evalMonomial_mul_pow] at he
    convert he using 2
    push_cast
    rfl

end Desingularization.LogResolution.AnalyticFrames
