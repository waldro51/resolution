module

public import Desingularization.LogResolution.AdditivePolynomials.DerivationKernel
public import Desingularization.LogResolution.AdditivePolynomials.PowerCombinationApproximation
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

section CoefficientwiseCoefficient

section BinomialPrimePower

namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Polynomial

theorem choose_mul_prime_pow_add_modEq_one (p : ℕ) [hp : Fact p.Prime] : ∀ (N a r : ℕ), r < p ^ N →
    (a * p ^ N + r).choose r ≡ 1 [MOD p]
  | 0, a, r, hr => by
    have : r = 0 := by simpa using hr
    subst this; simp [Nat.ModEq]
  | N + 1, a, r, hr => by
    have hp0 : 0 < p := hp.out.pos
    have e1 : (a * p ^ (N + 1) + r) % p = r % p := by
      rw [pow_succ, ← mul_assoc, add_comm, Nat.add_mul_mod_self_right]
    have e2 : (a * p ^ (N + 1) + r) / p = a * p ^ N + r / p := by
      rw [pow_succ, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ hp0, add_comm]
    have hr' : r / p < p ^ N := by
      rw [Nat.div_lt_iff_lt_mul hp0]; rwa [← pow_succ]
    have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a * p ^ (N + 1) + r) (k := r)
    rw [e1, e2, Nat.choose_self, one_mul] at this
    exact this.trans (choose_mul_prime_pow_add_modEq_one p N a (r / p) hr')

theorem cast_choose_mul_prime_pow_add_eq_one {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (N a r : ℕ)
    (hr : r < p ^ N) : (((a * p ^ N + r).choose r : ℕ) : R) = 1 := by
  have h := choose_mul_prime_pow_add_modEq_one p N a r hr
  rw [← Nat.cast_one, (CharP.natCast_eq_natCast R p)]
  exact h

section
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem sum_filter_range_choose_mul_X_pow_mul_neg_add_pow (N : ℕ) (b : R) (k : ℕ) :
    ∑ n ∈ (Finset.range (p ^ N)).filter (· ≤ k),
        C ((k.choose n : ℕ) : R) * X ^ (k - n) * (-(C b + X)) ^ n =
      X ^ (p ^ N * (k / p ^ N)) * C ((-b) ^ (k % p ^ N)) := by
  classical
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos N
  set β : R[X] := -(C b + X)
  set F : (R[X])[X] := (C (X : R[X]) + X) ^ k
  have hF1 : ∀ n, F.coeff n = if n ≤ k then ((k.choose n : ℕ) : R[X]) * X ^ (k - n) else 0 := by
    intro n
    have : F = ∑ m ∈ Finset.range (k + 1), C (((k.choose m : ℕ) : R[X]) * X ^ (k - m)) * X ^ m := by
      simp only [F]
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [C_mul, ← C_pow, map_natCast]; ring
    rw [this, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hn; simp at hn; omega
    · refine Finset.sum_eq_zero fun m hm => ?_
      simp at hm
      have : n ≠ m := by omega
      simp [this]
  set G : (R[X])[X] := (C (X : R[X]) + X) ^ (k % q)
  have hF2 : F = (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) * G := by
    simp only [F, G]
    conv_lhs => rw [← Nat.div_add_mod k q]
    rw [pow_add, pow_mul, add_pow_char_pow, C_pow]
  obtain ⟨H, hH⟩ : (X : (R[X])[X]) ^ q ∣ (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) - C ((X : R[X]) ^ q) ^ (k / q) := by
    have := sub_dvd_pow_sub_pow (C ((X : R[X]) ^ q) + X ^ q) (C ((X : R[X]) ^ q)) (k / q)
    rwa [add_sub_cancel_left] at this
  have hFc : ∀ n < q, F.coeff n = X ^ (q * (k / q)) * G.coeff n := by
    intro n hn
    have hA : (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) = X ^ q * H + C ((X : R[X]) ^ (q * (k / q))) := by
      rw [sub_eq_iff_eq_add.1 hH, ← C_pow, ← pow_mul]
    have : F = C ((X : R[X]) ^ (q * (k / q))) * G + X ^ q * (H * G) := by
      rw [hF2, hA]; ring
    rw [this, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hGdeg : G.natDegree < q := by
    have : G.natDegree ≤ k % q := by
      simp only [G]
      refine (natDegree_pow_le).trans ?_
      have : (C (X : R[X]) + X).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans ?_
        simp only [natDegree_C, zero_le, max_le_iff, true_and]; exact natDegree_X_le
      calc (k % q) * (C (X : R[X]) + X).natDegree ≤ (k % q) * 1 := Nat.mul_le_mul_left _ this
        _ = k % q := mul_one _
    exact lt_of_le_of_lt this (Nat.mod_lt _ hq0)
  have key : ∑ n ∈ Finset.range q, F.coeff n * β ^ n = X ^ (q * (k / q)) * G.eval β := by
    rw [Finset.sum_congr rfl fun n hn => by rw [hFc n (Finset.mem_range.1 hn)], eval_eq_sum_range' hGdeg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hGe : G.eval β = C ((-b) ^ (k % q)) := by
    simp only [G, eval_pow, eval_add, eval_C, eval_X, β, C_pow, C_neg]; ring
  rw [hGe] at key
  rw [← key, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hF1 n]
  split_ifs <;> simp

end
end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end BinomialPrimePower

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {σ : Type*} {R : Type*} [CommRing R]

noncomputable def coeffwiseCoeff (n : ℕ) : MvPolynomial σ (PowerSeries R) →+ MvPolynomial σ R where
  toFun Q := (AddMonoidAlgebra.map (PowerSeries.coeff n).toAddMonoidHom Q : MvPolynomial σ R)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[simp] lemma coeff_coeffwiseCoeff (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) (β : σ →₀ ℕ) :
    (coeffwiseCoeff n Q).coeff β = PowerSeries.coeff n (Q.coeff β) := coeff_addMonoidAlgebraMap _ _ _

lemma coeffwiseCoeff_mul_map_C (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) (G : MvPolynomial σ R) :
    coeffwiseCoeff n (Q * map PowerSeries.C G) = coeffwiseCoeff n Q * G := by
  classical
  ext β
  rw [coeff_coeffwiseCoeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, PowerSeries.coeff_mul_C, coeff_coeffwiseCoeff]

lemma coeffwiseCoeff_C (n : ℕ) (t : PowerSeries R) : coeffwiseCoeff n (C t : MvPolynomial σ (PowerSeries R)) = C (PowerSeries.coeff n t) := by
  classical
  ext β
  rw [coeff_coeffwiseCoeff, coeff_C, coeff_C]
  split_ifs <;> simp

lemma coeffwiseCoeff_C_mul_map_C (n : ℕ) (t : PowerSeries R) (G : MvPolynomial σ R) :
    coeffwiseCoeff n (C t * map PowerSeries.C G) = C (PowerSeries.coeff n t) * G := by
  rw [coeffwiseCoeff_mul_map_C, coeffwiseCoeff_C]

lemma coeffwiseCoeff_map_C (n : ℕ) (G : MvPolynomial σ R) :
    coeffwiseCoeff n (map PowerSeries.C G) = if n = 0 then G else 0 := by
  have := coeffwiseCoeff_C_mul_map_C (σ := σ) n 1 G
  rw [map_one, one_mul] at this
  rw [this, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma coeffwiseCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) :
    coeffwiseCoeff n (map (PowerSeries.map f) Q) = map f (coeffwiseCoeff n Q) := by
  ext β
  rw [coeff_coeffwiseCoeff, coeff_map, coeff_map, coeff_coeffwiseCoeff, PowerSeries.coeff_map]

lemma coeffwiseCoeff_mem_of_mem_map (I : Ideal (MvPolynomial σ R)) (n : ℕ) {Q : MvPolynomial σ (PowerSeries R)}
    (hQ : Q ∈ I.map (map PowerSeries.C)) : coeffwiseCoeff n Q ∈ I := by
  have key : ∀ a, coeffwiseCoeff n (a * Q) ∈ I := by
    refine Submodule.span_induction (p := fun x _ => ∀ a, coeffwiseCoeff n (a * x) ∈ I) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨G, hG, rfl⟩ a
      rw [coeffwiseCoeff_mul_map_C]; exact I.mul_mem_left _ hG
    · intro a; rw [mul_zero, map_zero]; exact I.zero_mem
    · intro x y _ _ hx hy a; rw [mul_add, map_add]; exact I.add_mem (hx a) (hy a)
    · intro b x _ hx a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using key 1

end

section
variable {σ : Type*} {κ : Type u} [Field κ]

lemma mem_span_of_coeffwiseCoeff_mem (V : Submodule κ (MvPolynomial σ κ)) (Q : MvPolynomial σ (PowerSeries κ))
    (hQ : ∀ n, coeffwiseCoeff n Q ∈ V) :
    Q ∈ Submodule.span (PowerSeries κ) (map PowerSeries.C '' (V : Set (MvPolynomial σ κ))) := by
  classical
  set S : Set (σ →₀ ℕ) := ↑Q.support
  set W : Submodule κ (MvPolynomial σ κ) := V ⊓ restrictSupport κ S
  have : FiniteDimensional κ (restrictSupport κ S) :=
    Module.Finite.of_basis (basisRestrictSupport κ S)
  have : FiniteDimensional κ W := Submodule.finiteDimensional_of_le inf_le_right
  have hW : ∀ n, coeffwiseCoeff n Q ∈ W := by
    intro n
    refine ⟨hQ n, ?_⟩
    show coeffwiseCoeff n Q ∈ restrictSupport κ S
    rw [mem_restrictSupport_iff]
    intro β hβ
    rw [Finset.mem_coe, mem_support_iff, coeff_coeffwiseCoeff] at hβ
    rw [Finset.mem_coe, mem_support_iff]
    intro h0; rw [h0, map_zero] at hβ; exact hβ rfl
  let b := Module.finBasis κ W
  let lam : ℕ → Fin (Module.finrank κ W) → κ := fun n i => b.repr ⟨coeffwiseCoeff n Q, hW n⟩ i
  let f : Fin (Module.finrank κ W) → PowerSeries κ := fun i => PowerSeries.mk fun n => lam n i
  have hQe : Q = ∑ i, f i • map PowerSeries.C ((b i : W) : MvPolynomial σ κ) := by
    ext β n
    have h1 := congrArg (fun w : W => ((w : MvPolynomial σ κ).coeff β)) (b.sum_repr ⟨coeffwiseCoeff n Q, hW n⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at h1
    rw [← coeff_coeffwiseCoeff, ← h1, coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.coeff_smul, coeff_map, smul_eq_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
  rw [hQe]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨_, (b i).2.1, rfl⟩

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end CoefficientwiseCoefficient

section CoefficientNormBounds

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {M : ℕ} {κ : Type u} [Field κ] {N a b : ℕ} {G H : MvPolynomial (Fin M) κ}

lemma weightLt_zero : WeightLt N a (0 : MvPolynomial (Fin M) κ) := ⟨by simp, by simp⟩

lemma weightLt_add (hG : WeightLt N a G) (hH : WeightLt N a H) : WeightLt N a (G + H) :=
  ⟨(totalDegree_add G H).trans (max_le hG.1 hH.1), fun α hα => by
    rcases Finset.mem_union.1 (support_add hα) with h | h
    exacts [hG.2 α h, hH.2 α h]⟩

lemma weightLt_neg (hG : WeightLt N a G) : WeightLt N a (-G) :=
  ⟨by rw [totalDegree_neg]; exact hG.1, fun α hα => hG.2 α (by rwa [support_neg] at hα)⟩

lemma weightLt_C_mul (c : κ) (hG : WeightLt N a G) : WeightLt N a (C c * G) := by
  rw [← smul_eq_C_mul]
  exact ⟨(totalDegree_smul_le c G).trans hG.1, fun α hα => hG.2 α (support_smul hα)⟩

lemma weightLt_mono (h : a ≤ b) (hG : WeightLt N a G) : WeightLt N b G :=
  ⟨hG.1, fun α hα => lt_of_lt_of_le (hG.2 α hα) h⟩

lemma weightLt_monomial {α : Fin M →₀ ℕ} (hd : α.degree ≤ N) (hw : monomialWeight N α < a) :
    WeightLt N a (monomial α (1 : κ)) := by
  classical
  refine ⟨?_, fun α' hα' => ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]; exact hd
  · rw [Finset.mem_singleton.1 (support_monomial_subset hα')]; exact hw

lemma weightLt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin M) κ) (h : ∀ i ∈ s, WeightLt N a (f i)) :
    WeightLt N a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weightLt_zero : WeightLt N a (0 : MvPolynomial (Fin M) κ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weightLt_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

lemma eq_zero_of_sum_C_mul_basis_mem {M : ℕ} {κ : Type u} [Field κ] {I : Ideal (MvPolynomial (Fin M) κ)}
    {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (F : WeightEchelonBasis I Cb) (c : Fin F.m → κ)
    (h : ∑ i, C (c i) * F.y i ∈ I) : c = 0 := by
  classical
  by_contra hc
  have hne : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact ⟨i, by simpa using hi⟩
  set i₀ := (Finset.univ.filter fun i => c i ≠ 0).max' hne
  have hi₀ : c i₀ ≠ 0 := by
    have := Finset.max'_mem _ hne; simpa using this
  have hgt : ∀ i, i₀ < i → c i = 0 := by
    intro i hi; by_contra h'
    exact absurd (Finset.le_max' _ i (by simpa using h')) (not_le.2 hi)
  set a := monomialWeight F.N (F.α i₀)
  set G : MvPolynomial (Fin M) κ := -((F.y i₀ - monomial (F.α i₀) 1) +
    ∑ i ∈ Finset.univ.filter (· < i₀), C (c i / c i₀) * F.y i)
  have hG : WeightLt F.N a G := by
    refine weightLt_neg (weightLt_add (F.lead i₀) (weightLt_sum _ _ fun i hi => weightLt_C_mul _ ?_))
    have hi : i < i₀ := by simpa using hi
    have hw : monomialWeight F.N (F.α i) < a := F.mono hi
    have : F.y i = monomial (F.α i) 1 + (F.y i - monomial (F.α i) 1) := by ring
    rw [this]
    exact weightLt_add (weightLt_monomial (F.deg i) hw) (weightLt_mono hw.le (F.lead i))
  have hterm : ∀ i, C (c i₀)⁻¹ * (C (c i) * F.y i) =
      (if i < i₀ then C (c i / c i₀) * F.y i else 0) + (if i = i₀ then F.y i₀ else 0) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | heq | hgt'
    · rw [if_pos hlt, if_neg hlt.ne, add_zero, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c i)]
    · subst heq
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi₀,
        map_one, one_mul]
    · rw [if_neg (not_lt.2 hgt'.le), if_neg hgt'.ne', hgt i hgt', map_zero, zero_mul, mul_zero, add_zero]
  have hmem : monomial (F.α i₀) 1 - G = C (c i₀)⁻¹ * ∑ i, C (c i) * F.y i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _), ← Finset.sum_filter]
    simp only [G]; ring
  exact F.min i₀ G hG (hmem ▸ I.mul_mem_left _ h)

lemma map_linearSubst {m : ℕ} {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    map f (linearSubst g G) = linearSubst (g.map f) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [linearSubst, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, hp, map_X]
    simp [linearSubst, map_sum]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (t : ι → P) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖t i‖ < c) :
    ‖∑ i ∈ s, t i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → P) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖t i‖ ≤ c) :
    ‖∑ i ∈ s, t i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

def CoeffsNormLtOne (f : PowerSeries P) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ < 1

def CoeffsNormLeOne (f : PowerSeries P) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1

lemma coeffsNormLtOne_add {f g : PowerSeries P} (hf : CoeffsNormLtOne f) (hg : CoeffsNormLtOne g) : CoeffsNormLtOne (f + g) := fun n => by
  rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hf n) (hg n))

lemma coeffsNormLtOne_mul_of_coeffsNormLeOne {f g : PowerSeries P} (hf : CoeffsNormLtOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLtOne (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun x _ => ?_
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ ≤ ‖PowerSeries.coeff x.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end CoefficientNormBounds

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [CommRing P] {p : ℕ} [Fact p.Prime] [CharP P p]

instance instCharPPowerSeries : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (R := P) (A := PowerSeries P)
    (fun a b h => PowerSeries.C_injective (by simpa using h)) p

lemma coeff_pow_char_pow_eq_zero (f : PowerSeries P) (N n : ℕ) (h0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (f ^ p ^ N) = 0 := by
  rw [PowerSeries.eq_X_mul_shift_add_const f, add_pow_char_pow, mul_pow, map_add,
    PowerSeries.coeff_X_pow_mul', if_neg (by omega), ← map_pow, PowerSeries.coeff_C, if_neg h0.ne',
    add_zero]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

noncomputable def hasseDerivative (n : ℕ) (y : U.AA) : U.AA := ⟨PowerSeries.coeff n (B.ψ y), (B.mem y n).1⟩

@[simp] lemma coe_hasseDerivative (n : ℕ) (y : U.AA) : (hasseDerivative B n y : P) = PowerSeries.coeff n (B.ψ y) := rfl

lemma coeff_flow_hasseDerivative (n l : ℕ) (y : U.AA) :
    PowerSeries.coeff l (B.ψ (hasseDerivative B n y)) = ((l + n).choose l : P) * PowerSeries.coeff (l + n) (B.ψ y) :=
  B.iter y l n

lemma norm_coeff_flow_le (n : ℕ) (y : U.AA) : ‖PowerSeries.coeff n (B.ψ y)‖ ≤ ‖(y : P)‖ := (B.mem y n).2

lemma norm_coeff_flow_sub_le (n : ℕ) (y z : U.AA) :
    ‖PowerSeries.coeff n (B.ψ y) - PowerSeries.coeff n (B.ψ z)‖ ≤ ‖(y : P) - z‖ := by
  have := norm_coeff_flow_le B n (y - z)
  rwa [map_sub, map_sub] at this

lemma coeff_flow_zero (n : ℕ) : PowerSeries.coeff n (B.ψ 0) = 0 := by rw [map_zero, map_zero]

def IsConstantUpTo (N : ℕ) (y : U.AA) : Prop := ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0

lemma mem_derivationKernel_iff (N : ℕ) (z : P) : z ∈ B.derivationKernel N ↔ ∃ h : z ∈ U.AA, IsConstantUpTo B N ⟨z, h⟩ := by
  constructor
  · rintro ⟨y, rfl, hy⟩; exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩; exact ⟨⟨z, h⟩, rfl, hy⟩

lemma isConstantUpTo_mul {N : ℕ} {y y' : U.AA} (hy : IsConstantUpTo B N y) (hy' : IsConstantUpTo B N y') : IsConstantUpTo B N (y * y') := by
  intro n h0 hn
  rw [map_mul, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = n := by simpa using hx
  by_cases h1 : x.1 = 0
  · rw [hy' x.2 (by omega) (by omega), mul_zero]
  · rw [hy x.1 (by omega) (by omega), zero_mul]

lemma isConstantUpTo_add {N : ℕ} {y y' : U.AA} (hy : IsConstantUpTo B N y) (hy' : IsConstantUpTo B N y') : IsConstantUpTo B N (y + y') := by
  intro n h0 hn; rw [map_add, map_add, hy n h0 hn, hy' n h0 hn, add_zero]

lemma isConstantUpTo_neg {N : ℕ} {y : U.AA} (hy : IsConstantUpTo B N y) : IsConstantUpTo B N (-y) := by
  intro n h0 hn; rw [map_neg, map_neg, hy n h0 hn, neg_zero]

lemma isConstantUpTo_one (N : ℕ) : IsConstantUpTo B N 1 := by
  intro n h0 _; rw [map_one, PowerSeries.coeff_one, if_neg h0.ne']

lemma isConstantUpTo_zero (N : ℕ) : IsConstantUpTo B N 0 := by
  intro n _ _; exact coeff_flow_zero B n

def constantsSubring (N : ℕ) : Subring P where
  carrier := B.derivationKernel N
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := (mem_derivationKernel_iff B N a).1 ha
    obtain ⟨hb, hb'⟩ := (mem_derivationKernel_iff B N b).1 hb
    exact (mem_derivationKernel_iff B N _).2 ⟨U.AA.mul_mem ha hb, isConstantUpTo_mul B ha' hb'⟩
  one_mem' := (mem_derivationKernel_iff B N 1).2 ⟨U.AA.one_mem, isConstantUpTo_one B N⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := (mem_derivationKernel_iff B N a).1 ha
    obtain ⟨hb, hb'⟩ := (mem_derivationKernel_iff B N b).1 hb
    exact (mem_derivationKernel_iff B N _).2 ⟨U.AA.add_mem ha hb, isConstantUpTo_add B ha' hb'⟩
  zero_mem' := (mem_derivationKernel_iff B N 0).2 ⟨U.AA.zero_mem, isConstantUpTo_zero B N⟩
  neg_mem' := by
    intro a ha
    obtain ⟨ha, ha'⟩ := (mem_derivationKernel_iff B N a).1 ha
    exact (mem_derivationKernel_iff B N _).2 ⟨U.AA.neg_mem ha, isConstantUpTo_neg B ha'⟩

lemma coe_constantsSubring (N : ℕ) : ((constantsSubring B N : Subring P) : Set P) = B.derivationKernel N := rfl

lemma coe_mem_constantsSubring_iff {N : ℕ} {y : U.AA} : (y : P) ∈ constantsSubring B N ↔ IsConstantUpTo B N y := by
  show (y : P) ∈ B.derivationKernel N ↔ _
  rw [mem_derivationKernel_iff]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

lemma constantsSubring_le_adjoinRangeClosure (N : ℕ) : constantsSubring B N ≤ U.AA := fun z hz => ((mem_derivationKernel_iff B N z).1 hz).1

lemma pow_mem_constantsSubring (N : ℕ) (y : U.AA) : (y : P) ^ p ^ N ∈ constantsSubring B N := by
  have : ((y ^ p ^ N : U.AA) : P) = (y : P) ^ p ^ N := by simp
  rw [← this, coe_mem_constantsSubring_iff]
  intro n h0 hn
  rw [map_pow]; exact coeff_pow_char_pow_eq_zero _ N n h0 hn

lemma map_mem_constantsSubring (N : ℕ) (g : K) : η g ∈ constantsSubring B N := by
  have : ((⟨η g, U.hL g⟩ : U.AA) : P) = η g := rfl
  rw [← this, coe_mem_constantsSubring_iff]
  intro n h0 _
  rw [B.flow_embedding, PowerSeries.coeff_C, if_neg h0.ne']

lemma coeff_flow_eq_zero_of_not_dvd {N : ℕ} {y : U.AA} (hy : IsConstantUpTo B N y) {n : ℕ} (hn : ¬ p ^ N ∣ n) :
    PowerSeries.coeff n (B.ψ y) = 0 := by
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  set r := n % p ^ N
  set a := n / p ^ N
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hrq : r < p ^ N := Nat.mod_lt _ hq
  have hdr : hasseDerivative B r y = 0 := Subtype.ext (by rw [coe_hasseDerivative, hy r hr0 hrq]; rfl)
  have h := coeff_flow_hasseDerivative B r (a * p ^ N) y
  rw [hdr, coeff_flow_zero] at h
  have hn' : a * p ^ N + r = n := by rw [mul_comm]; exact Nat.div_add_mod n (p ^ N)
  have hch : ((a * p ^ N + r).choose (a * p ^ N) : P) = 1 := by
    rw [Nat.choose_symm_add]; exact cast_choose_mul_prime_pow_add_eq_one p N a r hrq
  rw [hch, one_mul, hn'] at h
  exact h.symm

lemma isConstantUpTo_hasseDerivative {N : ℕ} {y : U.AA} (hy : IsConstantUpTo B N y) (n : ℕ) : IsConstantUpTo B N (hasseDerivative B n y) := by
  intro l h0 hl
  by_cases hdn : p ^ N ∣ n
  · rw [coeff_flow_hasseDerivative, coeff_flow_eq_zero_of_not_dvd B hy (n := l + n), mul_zero]
    intro h
    have := (Nat.dvd_add_right hdn).1 (by rwa [add_comm] at h)
    exact absurd (Nat.le_of_dvd h0 this) (by omega)
  · have hdr : hasseDerivative B n y = 0 := Subtype.ext (by rw [coe_hasseDerivative, coeff_flow_eq_zero_of_not_dvd B hy hdn]; rfl)
    rw [hdr]; exact coeff_flow_zero B l

lemma isClosed_constantsSubring (N : ℕ) : IsClosed ((constantsSubring B N : Subring P) : Set P) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hzA : z ∈ U.AA := by
    have := closure_mono (s := ((constantsSubring B N : Subring P) : Set P)) (t := (U.AA : Set P))
      (fun w hw => constantsSubring_le_adjoinRangeClosure B N hw) hz
    rwa [U.aff.2.1.closure_eq] at this
  refine (mem_derivationKernel_iff B N z).2 ⟨hzA, fun n h0 hn => ?_⟩
  by_contra hne
  have hpos : 0 < ‖PowerSeries.coeff n (B.ψ ⟨z, hzA⟩)‖ := norm_pos_iff.2 hne
  obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.1 hz _ hpos
  obtain ⟨hwA, hw'⟩ := (mem_derivationKernel_iff B N w).1 hw
  have h1 := norm_coeff_flow_sub_le B n ⟨z, hzA⟩ ⟨w, hwA⟩
  rw [hw' n h0 hn, sub_zero] at h1
  rw [dist_eq_norm] at hdw
  exact lt_irrefl _ (lt_of_le_of_lt h1 hdw)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
