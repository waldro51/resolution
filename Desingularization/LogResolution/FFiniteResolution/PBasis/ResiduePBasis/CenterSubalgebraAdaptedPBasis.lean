module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
public import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.CenterSubringResiduePBasis
public import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentExtension
public import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResiduePBasis
public import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality

@[expose] public section

section ValueGroupModPBasis

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem exists_prod_zpow_eq_pMonomial_mul_pow {m : ℕ} (x : Fin m → K) (hx : ∀ i, x i ≠ 0) (n : Fin m → ℤ) :
    ∃ (b : Fin m → Fin p) (y : K), y ≠ 0 ∧ ∏ i, x i ^ n i = pMonomial p x b * y ^ p := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  let b : Fin m → Fin p := fun i => ⟨(n i % p).toNat, by
    have h1 := Int.emod_nonneg (n i) hp0.ne'
    have h2 := Int.emod_lt_of_pos (n i) hp0
    omega⟩
  refine ⟨b, ∏ i, x i ^ (n i / p), Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i), ?_⟩
  rw [pMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb : ((b i : ℕ) : ℤ) = n i % p := by
    simp only [b]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have : n i = ((b i : ℕ) : ℤ) + (n i / p) * (p : ℤ) := by
    rw [hb]; exact (Int.emod_add_ediv_mul _ _).symm
  conv_lhs => rw [this]
  rw [zpow_add₀ (hx i), zpow_mul]
  simp only [zpow_natCast]

theorem le_finrank_of_values_independent_mod_pow [CharP K p] (hf : Module.Finite (frobeniusFieldRange p K) K) {m : ℕ} (x : Fin m → K) (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ (a : Fin m → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0) :
    m ≤ Module.finrank (frobeniusFieldRange p K) K := by
  have h := isPIndependent_sum_elim_of_residue_of_value p v (Fin.elim0 : Fin 0 → K) x (fun i => i.elim0) ?_ hx0 hx
  · have := card_le_finrank_of_isPIndependent p hf h
    simpa using this
  · intro a _ ha I
    rw [Fintype.sum_unique] at ha
    have hI : (default : Fin 0 → Fin p) = I := Subsingleton.elim _ _
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul, map_pow] at ha
    have key : v (a I) ^ p < 1 := by convert ha using 4
    by_contra hc
    push Not at hc
    exact absurd key (not_lt.2 (one_le_pow₀ hc))

theorem exists_isValueGroupModPBasis_val_le_one [CharP K p] (hf : Module.Finite (frobeniusFieldRange p K) K) :
    ∃ (c : ℕ) (x : Fin c → K), Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x ∧ ∀ i, v (x i) ≤ 1 := by
  classical
  let VI : ℕ → Prop := fun m => ∃ x : Fin m → K, (∀ i, x i ≠ 0 ∧ v (x i) ≤ 1) ∧
    ∀ (a : Fin m → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0
  have hP0 : VI 0 := ⟨Fin.elim0, fun i => i.elim0, fun a _ _ => funext fun i => i.elim0⟩
  obtain ⟨m, hspec, hgr⟩ : ∃ m, VI m ∧ ∀ n, m < n → n ≤ Module.finrank (frobeniusFieldRange p K) K → ¬ VI n :=
    ⟨_, Nat.findGreatest_spec (Nat.zero_le _) hP0, fun n h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  obtain ⟨x, hx1, hx⟩ := hspec
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hx1 i).1
  have hvx : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (hx0 i)
  refine ⟨m, x, ⟨hx0, ?_, hx⟩, fun i => (hx1 i).2⟩
  intro g hg
  by_contra hns
  obtain ⟨g', hg'0, hg'1, hg'ns⟩ : ∃ g' : K, g' ≠ 0 ∧ v g' ≤ 1 ∧
      ¬ ∃ (a : Fin m → Fin p) (z : K), z ≠ 0 ∧ v g' = (∏ i, v (x i) ^ (a i : ℕ)) * v z ^ p := by
    by_cases hg1 : v g ≤ 1
    · exact ⟨g, hg, hg1, hns⟩
    · push Not at hg1
      have hA : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
      refine ⟨g * g⁻¹ ^ p, mul_ne_zero hg (pow_ne_zero _ (inv_ne_zero hg)), ?_, ?_⟩
      · rw [map_mul, map_pow, map_inv₀]
        have h1 : (v g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1.le
        have h2 : (v g)⁻¹ ^ p ≤ (v g)⁻¹ := pow_le_of_le_one zero_le h1 hp.out.ne_zero
        calc v g * (v g)⁻¹ ^ p ≤ v g * (v g)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ hA
      · rintro ⟨a, z, hz, h⟩
        apply hns
        refine ⟨a, z * g, mul_ne_zero hz hg, ?_⟩
        rw [map_mul, map_pow, map_inv₀] at h
        have : v g = v g * (v g)⁻¹ ^ p * v g ^ p := by
          rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hA), mul_one]
        rw [this, h, map_mul, mul_pow]
        ring
  have hA : v g' ≠ 0 := (Valuation.ne_zero_iff v).2 hg'0
  have hVI : VI (m + 1) := by
    refine ⟨Fin.cons g' x, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [hg'0, hg'1]
      · simpa using hx1 j
    intro a z h
    rw [Fin.prod_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    by_cases h0 : (a 0 : ℕ) = 0
    · rw [h0, pow_zero, one_mul] at h
      have ht := hx (fun j => a j.succ) z h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Fin.ext h0
      · exact congrFun ht j
    · exfalso
      apply hg'ns
      set k := (a 0 : ℕ) with hkdef
      have hk : 0 < k := Nat.pos_of_ne_zero h0
      have hkp : k < p := (a 0).isLt
      have hcop : Nat.Coprime k p :=
        Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt hk hkp))
      obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
      set q := k * k' / p
      have hkk : k * k' = 1 + p * q := by
        have h1 := Nat.div_add_mod (k * k') p
        rw [hk'] at h1
        show k * k' = 1 + p * (k * k' / p)
        linarith
      set Mx := ∏ j, v (x j) ^ (a j.succ : ℕ) with hMxdef
      have hMx : Mx ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hvx j)
      have hz : z ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_pow hp.out.ne_zero] at h
        exact mul_ne_zero (pow_ne_zero _ hA) hMx h
      obtain ⟨b, y, hy, hby⟩ := exists_prod_zpow_eq_pMonomial_mul_pow p x hx0 (fun j => -(((a j.succ : ℕ) * k' : ℕ) : ℤ))
      have hN : v (∏ j, x j ^ (-(((a j.succ : ℕ) * k' : ℕ) : ℤ))) = (Mx ^ k')⁻¹ := by
        rw [map_prod]
        simp only [zpow_neg, map_inv₀, zpow_natCast, map_pow]
        rw [Finset.prod_inv_distrib, hMxdef, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [pow_mul]
      have e1 : (∏ j, v (x j) ^ (b j : ℕ)) * v y ^ p = (Mx ^ k')⁻¹ := by
        rw [← hN, hby, map_mul, map_pow, pMonomial, map_prod]
        simp only [map_pow]
      have e2 : v g' ^ (k * k') * Mx ^ k' = v z ^ (p * k') := by
        rw [pow_mul, pow_mul, ← mul_pow, h]
      refine ⟨b, y * z ^ k' / g' ^ q, div_ne_zero (mul_ne_zero hy (pow_ne_zero _ hz)) (pow_ne_zero _ hg'0), ?_⟩
      have hAq : v g' ^ (p * q) ≠ 0 := pow_ne_zero _ hA
      have hMk : Mx ^ k' ≠ 0 := pow_ne_zero _ hMx
      calc v g' = (Mx ^ k')⁻¹ * (v g' ^ (k * k') * Mx ^ k') / v g' ^ (p * q) := by
            rw [hkk]; field_simp; ring
        _ = (Mx ^ k')⁻¹ * v z ^ (p * k') / v g' ^ (p * q) := by rw [e2]
        _ = (∏ j, v (x j) ^ (b j : ℕ)) * v y ^ p * v z ^ (p * k') / v g' ^ (p * q) := by rw [e1]
        _ = (∏ j, v (x j) ^ (b j : ℕ)) * v (y * z ^ k' / g' ^ q) ^ p := by
            simp only [map_div₀, map_mul, map_pow]
            rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k' p, mul_comm q p]
            simp only [mul_div_assoc, mul_assoc]
  obtain ⟨y, hy1, hy⟩ := hVI
  have hb := le_finrank_of_values_independent_mod_pow p v hf y (fun i => (hy1 i).1) hy
  exact hgr (m + 1) (Nat.lt_succ_self m) hb ⟨y, hy1, hy⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end ValueGroupModPBasis

section ValueGroupIndependence

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

theorem multiplicativelyIndependentValues_of_isValueGroupModPBasis (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] (v : Valuation K ℝ≥0) {c : ℕ}
    (x : Fin c → K) (h : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x) : Desingularization.MultiplicativelyIndependentValues v x := by
  obtain ⟨hx0, -, hind⟩ := h
  refine ⟨hx0, ?_⟩
  have hv0 : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (hx0 i)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  suffices H : ∀ N : ℕ, ∀ a : Fin c → ℤ, ∑ i, (a i).natAbs = N → ∏ i, v (x i) ^ a i = 1 → a = 0 by
    intro a ha
    exact H _ a rfl ha
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a hN ha
  by_cases hdiv : ∀ i, (p : ℤ) ∣ a i
  · choose b hb using hdiv
    have hprod : (∏ i, v (x i) ^ b i) ^ p = 1 := by
      rw [← ha, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hb i, ← zpow_natCast, ← zpow_mul, mul_comm]
    have h1 : ∏ i, v (x i) ^ b i = 1 :=
      (pow_eq_one_iff_of_nonneg (by positivity) hp.out.ne_zero).1 hprod
    by_cases hb0 : b = 0
    · funext i
      rw [hb i, hb0]
      simp
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hb0 (funext hc)
      have hlt : ∑ i, (b i).natAbs < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro i _
          rw [hb i, Int.natAbs_mul]
          exact Nat.le_mul_of_pos_left _ (by simp [hp.out.pos])
        · refine ⟨j, Finset.mem_univ _, ?_⟩
          rw [hb j, Int.natAbs_mul]
          have h3 : 0 < (b j).natAbs := Int.natAbs_pos.2 hj
          have hp2 : 1 < ((p : ℤ)).natAbs := by simp [hp.out.one_lt]
          nlinarith
      exact hb0 (ih _ hlt b rfl h1)
  · push Not at hdiv
    obtain ⟨j, hj⟩ := hdiv
    exfalso
    let r : Fin c → ℕ := fun i => (a i % p).toNat
    let q : Fin c → ℤ := fun i => a i / p
    have hr : ∀ i, (r i : ℤ) = a i % p := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)
    have hrlt : ∀ i, r i < p := by
      intro i
      have h1 := Int.emod_lt_of_pos (a i) (by exact_mod_cast hp.out.pos : (0:ℤ) < p)
      have h2 := hr i
      omega
    have hdec : ∀ i, a i = r i + q i * p := fun i => by
      rw [hr i]
      show a i = a i % p + a i / p * p
      exact (Int.emod_add_ediv_mul (a i) p).symm
    have e1 : ∀ i, v (x i) ^ a i = v (x i) ^ (r i : ℤ) * (v (x i) ^ q i) ^ p := by
      intro i
      rw [← zpow_natCast (v (x i) ^ q i), ← zpow_mul, ← zpow_add₀ (hv0 i), hdec i]
    have e2 : (∏ i, v (x i) ^ (r i : ℤ)) * (∏ i, v (x i) ^ q i) ^ p = 1 := by
      rw [← ha, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (e1 i).symm
    let z : K := ∏ i, x i ^ (-q i)
    have hz : v z = (∏ i, v (x i) ^ q i)⁻¹ := by
      simp only [z, zpow_neg, Finset.prod_inv_distrib, map_inv₀, map_prod, map_zpow₀]
    have key : (∏ i, v (x i) ^ ((⟨r i, hrlt i⟩ : Fin p) : ℕ)) = v z ^ p := by
      rw [hz, inv_pow, ← eq_inv_of_mul_eq_one_left e2]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    have := congrFun (hind _ z key) j
    have hrj : r j = 0 := by simpa [Fin.ext_iff] using this
    apply hj
    rw [hdec j, show (r j : ℤ) = 0 by simp [hrj], zero_add]
    exact Dvd.intro_left _ rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end ValueGroupIndependence

section NormalizedPBasis

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable (p : ℕ) [hp : Fact p.Prime]

theorem pMonomial_mul_pow {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t c : ι → R)
    (I : ι → Fin p) : pMonomial p (fun i => t i * c i ^ p) I = pMonomial p t I * (pMonomial p c I) ^ p := by
  simp only [pMonomial, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem isPBasis_mul_pow {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (c : ι → R)
    (hc : ∀ i, IsUnit (c i)) (ht : IsPBasis p t) : IsPBasis p (fun i => t i * c i ^ p) := by
  have hu : ∀ I, IsUnit (pMonomial p c I) := fun I =>
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => (hc i).pow _)
  intro f
  obtain ⟨a, ha, huniq⟩ := ht f
  refine ⟨fun I => a I * ((hu I).unit⁻¹ : Rˣ), ?_, fun b hb => ?_⟩
  · rw [ha]
    refine Finset.sum_congr rfl fun I _ => ?_
    have key := (hu I).mul_val_inv
    calc pMonomial p t I * a I ^ p = pMonomial p t I * a I ^ p * (pMonomial p c I * ((hu I).unit⁻¹ : Rˣ)) ^ p := by
          rw [key, one_pow, mul_one]
      _ = _ := by rw [pMonomial_mul_pow]; ring
  · have h1 : f = ∑ I, pMonomial p t I * (pMonomial p c I * b I) ^ p := by
      rw [hb]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [pMonomial_mul_pow]; ring
    have h2 := huniq (fun I => pMonomial p c I * b I) h1
    funext I
    have h3 : pMonomial p c I * b I = a I := congrFun h2 I
    have key := (hu I).mul_val_inv
    calc b I = b I * (pMonomial p c I * ((hu I).unit⁻¹ : Rˣ)) := by rw [key, mul_one]
      _ = (pMonomial p c I * b I) * ((hu I).unit⁻¹ : Rˣ) := by ring
      _ = _ := by rw [h3]

theorem exists_isPBasis_sum_elim_le_one {K : Type*} [Field K] (v : Valuation K ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t0 : ι → K) {M : ℕ} (t : Fin M → K) (h : IsPBasis p (Sum.elim t0 t)) :
    ∃ t' : Fin M → K, IsPBasis p (Sum.elim t0 t') ∧ ∀ j, v (t' j) ≤ 1 := by
  classical
  have hne : ∀ j, t j ≠ 0 := fun j => ne_zero_of_isPIndependent p (isPIndependent_of_isPBasis p h) (Sum.inr j)
  let c : ι ⊕ Fin M → K := Sum.elim (fun _ => 1) (fun j => if 1 < v (t j) then (t j)⁻¹ else 1)
  have hc : ∀ i, IsUnit (c i) := by
    rintro (i | j)
    · exact isUnit_one
    · simp only [c, Sum.elim_inr]
      split_ifs
      · exact (inv_ne_zero (hne j)).isUnit
      · exact isUnit_one
  have h1 := isPBasis_mul_pow p _ c hc h
  let t' : Fin M → K := fun j => t j * (if 1 < v (t j) then (t j)⁻¹ else 1) ^ p
  refine ⟨t', ?_, fun j => ?_⟩
  · convert h1 using 1
    funext i
    rcases i with i | j
    · simp [c]
    · simp [c, t']
  · simp only [t']
    split_ifs with hj
    · rw [map_mul, map_pow, map_inv₀]
      have hv0 : v (t j) ≠ 0 := (Valuation.ne_zero_iff v).2 (hne j)
      have hle : (v (t j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj.le
      calc v (t j) * (v (t j))⁻¹ ^ p ≤ v (t j) * (v (t j))⁻¹ :=
            mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hle hp.out.ne_zero) zero_le
        _ = 1 := mul_inv_cancel₀ hv0
    · rw [one_pow, mul_one]
      exact not_lt.1 hj

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end NormalizedPBasis

section PBasisPerturbation

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {K : Type*} [Field K] [CharP K p] (v : Valuation K ℝ≥0)

theorem exists_val_sub_lt_one_not_mem_span_pMonomial (N : ℕ) (hN : HasPDegree p K N) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)
    (ht : IsPIndependent p t) (hcard : Fintype.card ι < N) (s π : K) (hπ0 : π ≠ 0) (hπ : v π < 1) :
    ∃ s' : K, v (s' - s) < 1 ∧ s' ∉ Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p t)) := by
  classical
  let V := pMonomialSubfield p t
  have hV : ∀ x, x ∈ V ↔ x ∈ Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p t)) := fun x => Iff.rfl
  have hpow : ∀ x : K, x ^ p ∈ V := fun x => mem_span_pMonomial_of_mem_frobeniusFieldRange p t (pow_mem_frobeniusFieldRange p x)
  obtain ⟨y, hy⟩ : ∃ y : K, y ∉ V := by
    by_contra hall
    push Not at hall
    have hb : IsPBasis p t := isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 (hall f)) ht
    obtain ⟨u, hu⟩ := hN
    have h1 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hb
    have h2 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hu
    simp only [Fintype.card_fin] at h2
    have := Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2)
    omega
  have hy0 : y ≠ 0 := fun h => hy (h ▸ V.zero_mem)
  obtain ⟨y', hy', hvy'⟩ : ∃ y' : K, y' ∉ V ∧ v y' ≤ 1 := by
    by_cases h1 : 1 < v y
    · refine ⟨y⁻¹ ^ (p - 1), fun hm => hy ?_, ?_⟩
      · have e : y = y ^ p * y⁻¹ ^ (p - 1) := by
          obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
          rw [hq, Nat.add_sub_cancel, pow_succ, mul_comm (y ^ q) y, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hy0, one_pow, mul_one]
        rw [e]
        exact V.mul_mem (hpow y) hm
      · rw [map_pow, map_inv₀]
        exact pow_le_one₀ zero_le (inv_le_one_of_one_le₀ h1.le)
    · exact ⟨y, hy, not_lt.1 h1⟩
  by_cases hs : s ∈ V
  · refine ⟨s + π ^ p * y', ?_, fun hm => hy' ?_⟩
    · rw [add_sub_cancel_left, map_mul, map_pow]
      calc v π ^ p * v y' ≤ v π ^ p := mul_le_of_le_one_right zero_le hvy'
        _ < 1 := pow_lt_one₀ zero_le hπ hp.out.ne_zero
    · have h1 : π ^ p * y' ∈ V := by
        have := V.sub_mem hm hs
        rwa [add_sub_cancel_left] at this
      have h2 : (π ^ p)⁻¹ ∈ V := V.inv_mem (hpow π)
      have := V.mul_mem h2 h1
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ0), one_mul] at this
  · exact ⟨s, by simp, hs⟩

theorem exists_val_sub_lt_one_isPIndependent_sumElim (N : ℕ) (hN : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K N) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t0 : ι → K) (ht0 : IsPIndependent p t0) {d : ℕ} (s : Fin d → K) (hcard : Fintype.card ι + d ≤ N) (π : K)
    (hπ0 : π ≠ 0) (hπ : v π < 1) :
    ∃ s' : Fin d → K, (∀ j, v (s' j - s j) < 1) ∧ IsPIndependent p (Sum.elim t0 s') := by
  classical
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    have h := isPIndependent_comp_equiv (Equiv.sumEmpty ι (Fin 0)) ht0
    convert h using 1
    funext x
    rcases x with i | j
    · rfl
    · exact j.elim0
  | succ d ih =>
    obtain ⟨s'', hs'', hind⟩ := ih (Fin.tail s) (by omega)
    obtain ⟨f, hf, hfV⟩ := exists_val_sub_lt_one_not_mem_span_pMonomial p v N hN (Sum.elim t0 s'') hind
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (s 0) π hπ0 hπ
    refine ⟨Fin.cons f s'', fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hf
      · simpa [Fin.tail] using hs'' k
    · have h1 := isPIndependent_optionFamily_of_not_mem_span p hind hfV
      have h2 := isPIndependent_comp_equiv (sumFinSuccEquivOption ι _) h1
      have h3 : optionFamily f (Sum.elim t0 s'') ∘ sumFinSuccEquivOption ι _ = Sum.elim t0 (Fin.cons f s'') := by
        funext x
        rcases x with i | j
        · rfl
        · refine Fin.cases ?_ (fun j => ?_) j <;> simp [sumFinSuccEquivOption, optionFamily]
      rwa [h3] at h2

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end PBasisPerturbation

section UniformValuationBound

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

theorem exists_lt_one_forall_val_lt_one_le_of_fg {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (D : Subalgebra κ Ω)
    (hD : D.FG) (hD1 : ∀ x ∈ D, w x ≤ 1) :
    ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ x ∈ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.centerLocalizationSubring w D, w x < 1 → w x ≤ ρ₀ := by
  classical
  have : Algebra.FiniteType κ D := (Subalgebra.fg_iff_finiteType D).1 hD
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing κ D
  let P : Ideal D :=
    { carrier := {d | w (d : Ω) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at ha hb ⊢
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c d hd => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at hd ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hD1 _ c.2)) hd }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian P : P.FG)
  let ρ₀ : ℝ≥0 := s.sup (fun f => w (f : Ω))
  have hs1 : ∀ f ∈ s, w (f : Ω) < 1 := by
    intro f hf
    have hf' : f ∈ P := by rw [← hs]; exact Submodule.subset_span hf
    exact hf'
  have hspan : ∀ d ∈ Ideal.span (s : Set D), w (d : Ω) ≤ ρ₀ := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem f hf => exact Finset.le_sup (f := fun f : D => w (f : Ω)) hf
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Subalgebra.coe_add]
      exact le_trans (w.map_add _ _) (max_le ha hb)
    | smul c a _ ha =>
      simp only [smul_eq_mul, Subalgebra.coe_mul, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (hD1 _ c.2)) ha
  refine ⟨ρ₀, ?_, ?_⟩
  · exact (Finset.sup_lt_iff (by simp)).2 hs1
  · rintro x ⟨g, hg, h, hh, hw, rfl⟩ hx
    have hwx : w (g / h) = w g := by rw [map_div₀, hw, div_one]
    rw [hwx] at hx ⊢
    have hP : (⟨g, hg⟩ : D) ∈ P := hx
    rw [← hs] at hP
    exact hspan _ hP

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end UniformValuationBound

section ResiduePBasisOfPBasis

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem isResiduePBasis_of_isPBasis {K : Type*} [Field K] (v : Valuation K ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → v.valuationSubring) (h : IsPBasis p (fun i => residue v.valuationSubring (U i))) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p v (fun i => (U i : K)) := by
  have hI := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p h
  refine ⟨fun i => valuation_eq_one_of_residue_ne_zero v (ne_zero_of_isPIndependent p hI i), ?_, valuation_lt_one_of_sum_pMonomial_lt_one p v U hI⟩
  exact exists_valuation_sub_sum_pMonomial_lt_one_of_span p v U (fun f => by
    obtain ⟨c, hc, -⟩ := h f
    exact ⟨c, hc⟩)

theorem isPIndependent_of_isPIndependent_coe {F E : Type*} [Field F] [Field E] [Algebra F E] (k1 : IntermediateField F E)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → k1) (h : IsPIndependent p (fun i => (u i : E))) :
    IsPIndependent p u := by
  intro a ha I
  have hs := map_sum k1.val.toRingHom (fun I => pMonomial p u I * a I ^ p) Finset.univ
  simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at hs
  have hz : ∑ J, pMonomial p (fun i => (u i : E)) J * ((a J : E)) ^ p = 0 := by
    calc _ = k1.val.toRingHom (∑ J, pMonomial p u J * a J ^ p) := hs.symm
      _ = 0 := by rw [ha, map_zero]
  have h0 := h (fun J => (a J : E)) hz
  exact Subtype.ext (h0 I)

theorem isAlgebraic_of_subalgebra_le {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Subalgebra F E)
    (k1 : IntermediateField F E) (hS : ∀ x ∈ S, x ∈ k1) (y : E) (hy : IsAlgebraic S y) :
    IsAlgebraic k1 y := by
  obtain ⟨q, hq0, hq⟩ := hy
  let f : S →+* k1 :=
    { toFun := fun x => ⟨x, hS x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : k1 => (z : E)) hab
  refine ⟨q.map f, (Polynomial.map_ne_zero_iff hf).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hq
  have hcomp : (algebraMap k1 E).comp f = algebraMap S E := RingHom.ext fun _ => rfl
  rw [hcomp]
  exact hq

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end ResiduePBasisOfPBasis

section CenterSubalgebraAdaptedPBasis

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

def sumReorderEquiv (a c d M : ℕ) : ((Fin a ⊕ Fin c) ⊕ Fin d) ⊕ Fin M ≃ Fin a ⊕ (Fin 0 ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))) where
  toFun x := match x with
    | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl i
    | Sum.inl (Sum.inl (Sum.inr k)) => Sum.inr (Sum.inr (Sum.inl k))
    | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | Sum.inr l => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))
  invFun y := match y with
    | Sum.inl i => Sum.inl (Sum.inl (Sum.inl i))
    | Sum.inr (Sum.inl z) => z.elim0
    | Sum.inr (Sum.inr (Sum.inl k)) => Sum.inl (Sum.inl (Sum.inr k))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => Sum.inr l
  left_inv := by rintro (((i | k) | j) | l) <;> rfl
  right_inv := by
    rintro (i | z | k | j | l)
    · rfl
    · exact z.elim0
    · rfl
    · rfl
    · rfl

variable (p : ℕ) [hp : Fact p.Prime]

theorem existsCenterSubalgebraAdaptedPBasis : ExistsCenterSubalgebraAdaptedPBasis.{u} p := by
  intro hFF hPDegree Ω _ _ _ w _ κ L hκ hValFFinite _
  classical
  obtain ⟨hEss, hv, xnt, hxn0, hxn1⟩ := hValFFinite
  haveI : Algebra.EssFiniteType κ L := hEss
  have hκF : IsFrobeniusFinite p κ := hκ
  obtain ⟨e, he⟩ := (hFF κ hκF).1
  obtain ⟨dL, hdL⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat L
  have hL : HasPDegree p L (e + dL) := hPDegree κ L e dL he hdL
  have hfL : Module.Finite (frobeniusFieldRange p L) L := (isFrobeniusFinite_iff_moduleFinite p).1 (frobeniusFiniteOfHasPDegree p L (e + dL) hL)
  have hv' : ∀ c : κ, c ≠ 0 → (Desingularization.restrict w L) (algebraMap κ L c) = 1 := hv
  letI : Algebra κ (Desingularization.restrict w L).valuationSubring := (toValuationSubringOfTrivial (Desingularization.restrict w L) hv').toAlgebra
  haveI : IsScalarTower κ (Desingularization.restrict w L).valuationSubring L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := charP_residueField p (Desingularization.restrict w L)
  obtain ⟨a, U, hUpb, hUres⟩ := exists_isResiduePBasis p (Desingularization.restrict w L) hfL
  obtain ⟨c, x', hx'P, hx'1⟩ := exists_isValueGroupModPBasis_val_le_one p (Desingularization.restrict w L) hfL
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hv c hc
  obtain ⟨T0, hT0⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  obtain ⟨m, T, hT, hm⟩ : ∃ m, ∃ T : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) T ∧
      m = Desingularization.residueTrdeg κ (Desingularization.restrict w L) := ⟨_, T0, hT0, rfl⟩
  have hbdd := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hTriv L).2
  have hle : ∀ m' (W' : Fin m' → L), Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W' → m' ≤ m := fun m' W' hW' =>
    hm ▸ le_csSup hbdd ⟨W', hW'⟩
  have hT1 : ∀ i, (Desingularization.restrict w L) (T i) = 1 := fun i => by
    have := hT (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa using this
  let TO : Fin m → (Desingularization.restrict w L).valuationSubring := fun i => ⟨T i, (hT1 i).le⟩
  have hTalg : AlgebraicIndependent κ (fun i => residue (Desingularization.restrict w L).valuationSubring (TO i)) :=
    (algebraicIndependentResidues_iff (Desingularization.restrict w L) TO).1 hT
  have hmax : ∀ W' : Fin (m + 1) → (Desingularization.restrict w L).valuationSubring,
      ¬ AlgebraicIndependent κ (fun i => residue (Desingularization.restrict w L).valuationSubring (W' i)) := by
    intro W' hW'
    have := hle _ _ ((algebraicIndependentResidues_iff (Desingularization.restrict w L) W').2 hW')
    omega
  let ub : Fin a → ResidueField (Desingularization.restrict w L).valuationSubring := fun i => residue _ (U i)
  let Tb : Fin m → ResidueField (Desingularization.restrict w L).valuationSubring := fun i => residue _ (TO i)
  let k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring) :=
    IntermediateField.adjoin κ (Set.range ub ∪ Set.range Tb)
  have hub : ∀ i, ub i ∈ k1 := fun i => IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have hTb : ∀ i, Tb i ∈ k1 := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have htr : Algebra.trdeg κ k1 = m := trdeg_eq_of_maximal_algebraicIndependent (Desingularization.restrict w L) TO hTalg hmax k1 hTb
  haveI : Algebra.EssFiniteType κ k1 := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_def.2 ⟨_, (Set.finite_range ub).union (Set.finite_range Tb), rfl⟩)
  have hk1 : HasPDegree p k1 (e + m) := hPDegree κ k1 e m he htr
  have hfk1 : Module.Finite (frobeniusFieldRange p k1) k1 := (isFrobeniusFinite_iff_moduleFinite p).1 (frobeniusFiniteOfHasPDegree p k1 _ hk1)
  let uk : Fin a → k1 := fun i => ⟨ub i, hub i⟩
  have hukind : IsPIndependent p uk := isPIndependent_of_isPIndependent_coe p k1 uk (isPIndependent_of_isPBasis p hUpb)
  obtain ⟨d, sb, hsb⟩ := exists_isPBasis_sum_elim_of_isPIndependent p hfk1 uk hukind
  have had : a + d = e + m := by
    have h1 : HasPDegree p k1 (a + d) := ⟨_, isPBasis_comp_equiv_symm p finSumFinEquiv hsb⟩
    exact (hFF k1 (frobeniusFiniteOfHasPDegree p k1 _ hk1)).2 _ _ h1 hk1
  choose S0 hS0 using fun j => residue_surjective (R := (Desingularization.restrict w L).valuationSubring)
    ((sb j : k1) : ResidueField (Desingularization.restrict w L).valuationSubring)
  have hsbne : ∀ j, ((sb j : k1) : ResidueField (Desingularization.restrict w L).valuationSubring) ≠ 0 := fun j h0 =>
    ne_zero_of_isPIndependent p (isPIndependent_of_isPBasis p hsb) (Sum.inr j) (Subtype.ext h0)
  have hS01 : ∀ j, (Desingularization.restrict w L) (S0 j : L) = 1 := fun j =>
    valuation_eq_one_of_residue_ne_zero _ (by rw [hS0]; exact hsbne j)
  obtain ⟨π, hπ0, hπ⟩ : ∃ π : L, π ≠ 0 ∧ (Desingularization.restrict w L) π < 1 := by
    have hx0 : xnt ≠ 0 := fun h => hxn0 (by rw [h, map_zero])
    rcases lt_or_gt_of_ne hxn1 with h | h
    · exact ⟨xnt, hx0, h⟩
    · refine ⟨xnt⁻¹, inv_ne_zero hx0, ?_⟩
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  let sI : Fin a → L := fun i => (U i : L)
  have ht0 : IsPIndependent p (Sum.elim sI x') :=
    isPIndependent_sum_elim_of_residue_of_value p (Desingularization.restrict w L) sI x' hUres.1 (fun a h1 h2 => hUres.2.2 a h1 h2) hx'P.1 hx'P.2.2
  have hcm : c + m ≤ dL :=
    Desingularization.LogResolution.Henselization.AbhyankarIndependence.add_le_trdeg hdL (multiplicativelyIndependentValues_of_isValueGroupModPBasis p (Desingularization.restrict w L) x' hx'P) hT
  have hcard : Fintype.card (Fin a ⊕ Fin c) + d ≤ e + dL := by simp; omega
  obtain ⟨s', hs'c, hs'ind⟩ := exists_val_sub_lt_one_isPIndependent_sumElim p (Desingularization.restrict w L) (e + dL) hL (Sum.elim sI x') ht0
    (fun j => (S0 j : L)) hcard π hπ0 hπ
  have hs'1 : ∀ j, (Desingularization.restrict w L) (s' j) = 1 := by
    intro j
    have : s' j = (S0 j : L) + (s' j - S0 j) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hS01 j]; exact hs'c j), hS01 j]
  let s'O : Fin d → (Desingularization.restrict w L).valuationSubring := fun j => ⟨s' j, (hs'1 j).le⟩
  have hs'res : ∀ j, residue _ (s'O j) = ((sb j : k1) : ResidueField (Desingularization.restrict w L).valuationSubring) := by
    intro j
    rw [← hS0 j, ← sub_eq_zero, ← map_sub, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.residue_eq_zero_iff]
    exact hs'c j
  obtain ⟨M, t0'', ht0''⟩ := exists_isPBasis_sum_elim_of_isPIndependent p hfL (Sum.elim (Sum.elim sI x') s') hs'ind
  obtain ⟨t'', ht'', ht''1⟩ := exists_isPBasis_sum_elim_le_one p (Desingularization.restrict w L) _ t0'' ht0''
  let G : Set Ω := Set.range (fun i => ((U i : L) : Ω)) ∪ Set.range (fun i => ((T i : L) : Ω)) ∪
    Set.range (fun j => ((s' j : L) : Ω))
  let D : Subalgebra κ Ω := Algebra.adjoin κ G
  have hGfin : G.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let VA : Subalgebra κ Ω :=
    { unitBallSubring w L with
      algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, algebraMap_mem_valuationSubring (Desingularization.restrict w L) hv' c⟩ }
  have hGV : G ⊆ VA := by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨(U i : L).2, (U i).2⟩
    · exact ⟨(T i).2, (hT1 i).le⟩
    · exact ⟨(s' j).2, (hs'1 j).le⟩
  have hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1 := fun x hx => Algebra.adjoin_le hGV hx
  have hDfg : D.FG := ⟨hGfin.toFinset, by simp [D]⟩
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := exists_lt_one_forall_val_lt_one_le_of_fg w κ D hDfg (fun x hx => (hD x hx).2)
  have hin : ∀ x : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x ∈ k1 := centerResidueMap_mem_of_generators w L D hD k1 G rfl (by
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact hub i
    · exact hTb i
    · show residue _ (s'O j) ∈ k1
      rw [hs'res j]; exact (sb j).2)
  have hrange : Set.range ub ∪ Set.range Tb ⊆ Set.range (centerLocalizationToResidueField w L D hD) := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨((U i : L) : Ω), mem_centerSubring_of_mem w D (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
    · exact ⟨⟨((T i : L) : Ω), mem_centerSubring_of_mem w D (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  have hon : ∀ y ∈ k1, ∃ x : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x = y := fun y hy =>
    adjoin_le_centerResidueField w L D hD _ hrange hy
  let uD : Fin a ⊕ Fin d → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.centerLocalizationSubring w D := fun i => ⟨((Sum.elim sI s' i : L) : Ω), mem_centerSubring_of_mem w D (by
    rcases i with i | j
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))⟩
  have huD : (fun i => (⟨centerLocalizationToResidueField w L D hD (uD i), hin _⟩ : k1)) = Sum.elim uk sb := by
    funext i
    rcases i with i | j
    · rfl
    · apply Subtype.ext; exact hs'res j
  have h5 := centerSubring_residuePBasis_of_isPBasis p w L D hD k1 hin hon uD (by rw [huD]; exact hsb)
  have hIsPBasis : IsPBasis p (Sum.elim sI (Sum.elim (Fin.elim0 : Fin 0 → L) (Sum.elim x' (Sum.elim s' t'')))) := by
    have := isPBasis_comp_equiv_symm p (sumReorderEquiv a c d M) ht''
    convert this using 1
    funext i
    rcases i with i | z | k | j | l
    · rfl
    · exact z.elim0
    · rfl
    · rfl
    · rfl
  have hw1 : ∀ i, w ((Sum.elim sI (Sum.elim (Fin.elim0 : Fin 0 → L) (Sum.elim x' (Sum.elim s' t''))) i : L) : Ω) ≤ 1 := by
    rintro (i | z | k | j | l)
    · exact (U i).2
    · exact z.elim0
    · exact hx'1 k
    · exact (hs'1 j).le
    · exact ht''1 l
  have h8 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p (Desingularization.restrict w L) (Sum.elim sI (Fin.elim0 : Fin 0 → L)) := by
    have hpb : IsPBasis p (fun i => residue (Desingularization.restrict w L).valuationSubring
        (Sum.elim U (Fin.elim0 : Fin 0 → (Desingularization.restrict w L).valuationSubring) i)) := by
      have h := isPBasis_comp_equiv_symm p (Equiv.sumEmpty (Fin a) (Fin 0)).symm hUpb
      convert h using 1
      funext i
      rcases i with i | z
      · rfl
      · exact z.elim0
    have := isResiduePBasis_of_isPBasis p (Desingularization.restrict w L) _ hpb
    convert this using 1
    funext i
    rcases i with i | z
    · rfl
    · exact z.elim0
  have hW1 : ∀ P : MvPolynomial (Fin 0) Ω, (∀ mm, P.coeff mm ∈ centerLocalizationSubring w D) → (∃ mm, w (P.coeff mm) = 1) →
      w (MvPolynomial.eval (fun i => (((Fin.elim0 : Fin 0 → L) i : L) : Ω)) P) = 1 := by
    rintro P - ⟨mm, hmm⟩
    have hm0 : mm = 0 := Subsingleton.elim _ _
    subst hm0
    rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]
    simpa using hmm
  have halg0 := isAlgebraic_residueField_of_maximal (Desingularization.restrict w L) TO hTalg hmax
  have halg : ∀ y, IsAlgebraic k1 y := fun y =>
    isAlgebraic_of_subalgebra_le _ k1 (fun x hx => (Algebra.adjoin_le (S := k1.toSubalgebra)
      (by rintro _ ⟨i, rfl⟩; exact hTb i)) hx) y (halg0.isAlgebraic y)
  have hW2 := exists_mvPolynomial_valuation_lt_one_of_isAlgebraic w L D hD k1 hon halg (Fin.elim0 : Fin 0 → L)
  have hcount : a + (c + (d + M)) = e + dL := by
    have h1 : HasPDegree p L (Fintype.card (Fin a ⊕ (Fin 0 ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))))) :=
      ⟨_, isPBasis_comp_equiv_symm p (Fintype.equivFin _) hIsPBasis⟩
    have := (hFF L (frobeniusFiniteOfHasPDegree p L _ hL)).2 _ _ h1 hL
    simpa using this
  refine ⟨D, ρ₀, m, a, 0, c, d, M, sI, Fin.elim0, x', s', t'', hDfg, hD, hρ₀, hρ₀b, h5, hIsPBasis, hw1, h8,
    hx'P, hW1, hW2, ?_, ?_⟩
  · rw [hdL]
    norm_cast
    omega
  · rw [← hm]
    simp

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

end CenterSubalgebraAdaptedPBasis
