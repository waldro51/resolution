module

public import Desingularization.LogResolution.AdditivePolynomials.CoefficientwiseCoefficient

@[expose] public section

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
