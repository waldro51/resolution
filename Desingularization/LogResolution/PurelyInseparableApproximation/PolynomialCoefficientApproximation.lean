module

public import Desingularization.LogResolution.PurelyInseparableApproximation.PBasisCoefficientSeries

@[expose] public section

section PBasisPowerSpan

universe u
namespace Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def pBasisPowerSpan {σ : Type} (p : ℕ) {F E : Type u} [Field F] [Field E] (ι : F →+* E) (x : σ → E) {j m : ℕ}
    (u : Fin j → F) (yt : Fin m → MvPolynomial σ F) : Set E :=
  {e | ∃ s : (Fin j → Fin p) → (Fin m → Fin p) → MvPolynomial σ F, e = ∑ I, ∑ L,
    ι (evalMonomial u I) * (∏ l, MvPolynomial.eval₂ ι x (yt l) ^ (L l : ℕ)) * MvPolynomial.eval₂ ι x (s I L) ^ p}

lemma pow_eq_pow_mod_mul_pow_div_pow {p : ℕ} {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    a ^ n = a ^ (n % p) * (a ^ (n / p)) ^ p := by
  rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]

lemma prod_pow_eq_prod_pow_mod_mul_prod_pow_div_pow {p : ℕ} {M : Type*} [CommMonoid M] {ι' : Type*} [Fintype ι'] (f : ι' → M)
    (n : ι' → ℕ) : ∏ i, f i ^ n i = (∏ i, f i ^ (n i % p)) * (∏ i, f i ^ (n i / p)) ^ p := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_eq_pow_mod_mul_pow_div_pow (f i) (n i)

section
variable {σ : Type} {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] {E : Type u} [Field E]
  [CharP E p] {ι : F →+* E} {x : σ → E} {j m : ℕ} {u : Fin j → F}
  {yt : Fin m → MvPolynomial σ F}

lemma zero_mem_pBasisPowerSpan : (0 : E) ∈ pBasisPowerSpan p ι x u yt :=
  ⟨fun _ _ => 0, by simp [zero_pow hp.out.ne_zero]⟩

lemma add_mem_pBasisPowerSpan {e e' : E} (he : e ∈ pBasisPowerSpan p ι x u yt) (he' : e' ∈ pBasisPowerSpan p ι x u yt) :
    e + e' ∈ pBasisPowerSpan p ι x u yt := by
  obtain ⟨s, rfl⟩ := he
  obtain ⟨s', rfl⟩ := he'
  refine ⟨fun I L => s I L + s' I L, ?_⟩
  simp only [MvPolynomial.eval₂_add, add_pow_char, mul_add, Finset.sum_add_distrib]

lemma sum_mem_pBasisPowerSpan {κ : Type*} (s : Finset κ) (f : κ → E) (h : ∀ i ∈ s, f i ∈ pBasisPowerSpan p ι x u yt) :
    ∑ i ∈ s, f i ∈ pBasisPowerSpan p ι x u yt := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_pBasisPowerSpan
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact add_mem_pBasisPowerSpan (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma prod_mul_pow_mem_pBasisPowerSpan (e : Fin j → ℕ) (L' : Fin m → ℕ) (q : MvPolynomial σ F) :
    ι (∏ i, u i ^ e i) * (∏ l, MvPolynomial.eval₂ ι x (yt l) ^ L' l) *
      MvPolynomial.eval₂ ι x q ^ p ∈ pBasisPowerSpan p ι x u yt := by
  classical
  let I0 : Fin j → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp.out.pos⟩
  let L0 : Fin m → Fin p := fun l => ⟨L' l % p, Nat.mod_lt _ hp.out.pos⟩
  let q' : MvPolynomial σ F := MvPolynomial.C (∏ i, u i ^ (e i / p)) * (∏ l, yt l ^ (L' l / p)) * q
  refine ⟨fun I L => if I = I0 ∧ L = L0 then q' else 0, ?_⟩
  rw [Finset.sum_eq_single I0, Finset.sum_eq_single L0]
  · simp only [and_self, if_true, q', MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow, mul_pow]
    rw [prod_pow_eq_prod_pow_mod_mul_prod_pow_div_pow (p := p) (fun i => u i) e, prod_pow_eq_prod_pow_mod_mul_prod_pow_div_pow (p := p) _ L']
    simp only [map_mul, map_pow, evalMonomial, I0, L0]
    ring
  · intro L _ hL
    simp [hL, zero_pow hp.out.ne_zero]
  · simp
  · intro I _ hI
    apply Finset.sum_eq_zero
    intro L _
    simp [hI, zero_pow hp.out.ne_zero]
  · simp

lemma mul_mem_pBasisPowerSpan {e e' : E} (he : e ∈ pBasisPowerSpan p ι x u yt) (he' : e' ∈ pBasisPowerSpan p ι x u yt) :
    e * e' ∈ pBasisPowerSpan p ι x u yt := by
  obtain ⟨s, rfl⟩ := he
  obtain ⟨s', rfl⟩ := he'
  rw [Finset.sum_mul]; apply sum_mem_pBasisPowerSpan; intro I _
  rw [Finset.sum_mul]; apply sum_mem_pBasisPowerSpan; intro L _
  rw [Finset.mul_sum]; apply sum_mem_pBasisPowerSpan; intro I' _
  rw [Finset.mul_sum]; apply sum_mem_pBasisPowerSpan; intro L' _
  have := prod_mul_pow_mem_pBasisPowerSpan (ι := ι) (x := x) (u := u) (yt := yt) (p := p)
    (fun i => (I i : ℕ) + I' i) (fun l => (L l : ℕ) + L' l) (s I L * s' I' L')
  convert this using 1
  simp only [evalMonomial, MvPolynomial.eval₂_mul, mul_pow, pow_add, Finset.prod_mul_distrib, map_mul]
  ring

lemma const_mem_pBasisPowerSpan (hu1 : ∀ c : F, ∃ α : (Fin j → Fin p) → F, c = ∑ I, evalMonomial u I * α I ^ p) (c : F) :
    ι c ∈ pBasisPowerSpan p ι x u yt := by
  obtain ⟨α, hα⟩ := hu1 c
  rw [hα, map_sum]
  apply sum_mem_pBasisPowerSpan
  intro I _
  have := prod_mul_pow_mem_pBasisPowerSpan (ι := ι) (x := x) (u := u) (yt := yt) (p := p)
    (fun i => (I i : ℕ)) (fun _ => 0) (MvPolynomial.C (α I))
  convert this using 1
  simp [evalMonomial]

lemma eval₂_mem_pBasisPowerSpan (hu1 : ∀ c : F, ∃ α : (Fin j → Fin p) → F, c = ∑ I, evalMonomial u I * α I ^ p)
    (hx : ∀ a, x a ∈ pBasisPowerSpan p ι x u yt) (Q : MvPolynomial σ F) :
    MvPolynomial.eval₂ ι x Q ∈ pBasisPowerSpan p ι x u yt := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact const_mem_pBasisPowerSpan hu1 c
  | add f g hf hg => rw [MvPolynomial.eval₂_add]; exact add_mem_pBasisPowerSpan hf hg
  | mul_X f n hf => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact mul_mem_pBasisPowerSpan hf (hx n)

theorem exists_eval₂_sub_sum_pBasis_pow_eq_zero (hu1 : ∀ c : F, ∃ α : (Fin j → Fin p) → F, c = ∑ I, evalMonomial u I * α I ^ p)
    (hx : ∀ a, x a ∈ pBasisPowerSpan p ι x u yt) (Q : MvPolynomial σ F) :
    ∃ s : (Fin j → Fin p) → (Fin m → Fin p) → MvPolynomial σ F, MvPolynomial.eval₂ ι x
      (Q - ∑ I, ∑ L, MvPolynomial.C (evalMonomial u I) * (∏ l, yt l ^ (L l : ℕ)) * s I L ^ p) = 0 := by
  obtain ⟨s, hs⟩ := eval₂_mem_pBasisPowerSpan hu1 hx Q
  refine ⟨s, ?_⟩
  rw [MvPolynomial.eval₂_sub, hs, sub_eq_zero]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow]

end

end Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

end PBasisPowerSpan

section RestrictedPowerExpansion

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

lemma sum_sum_sum_sum_comm {α β γ δ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β) (s' : Finset γ)
    (t' : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ s', ∑ d ∈ t', f a b c d =
      ∑ c ∈ s', ∑ d ∈ t', ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ s', ∑ d ∈ t', ∑ b ∈ t, f a b c d :=
          Finset.sum_congr rfl fun a _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)
    _ = ∑ c ∈ s', ∑ a ∈ s, ∑ d ∈ t', ∑ b ∈ t, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]
  {F : Type u} [NormedField F] [IsUltrametricDist F] {E : Type u} [Field E] [CharP E p]
  {ι : F →+* E} {x : σ → E} {j m : ℕ} {u : Fin j → F} {yt : Fin m → MvPolynomial σ F}

theorem exists_isRestricted_evalSeriesVia_eq_sum_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hx : ∀ a, x a ∈ pBasisPowerSpan p ι x u yt) {a : MvPowerSeries σ F}
    (ha : Desingularization.NonarchimedeanAnalysis.IsRestricted a) : ∃ t : (Fin j → Fin p) → (Fin m → Fin p) → MvPowerSeries σ F,
      (∀ I L, Desingularization.NonarchimedeanAnalysis.IsRestricted (t I L)) ∧
      ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [CharP R p]
        (φ : F →+* R) (w : σ → R), (∀ c, ‖φ c‖ ≤ ‖c‖) → ‖(1 : R)‖ ≤ 1 → (∀ a, ‖w a‖ ≤ 1) →
        (∀ G : MvPolynomial σ F, MvPolynomial.eval₂ ι x G = 0 → MvPolynomial.eval₂ φ w G = 0) →
        evalSeriesVia φ w a = ∑ I, ∑ L, φ (evalMonomial u I) * (∏ l, MvPolynomial.eval₂ φ w (yt l) ^ (L l : ℕ)) *
          evalSeriesVia φ w (t I L) ^ p := by
  classical
  let Q : (Fin j → Fin p) × (σ → Fin p) → MvPolynomial σ F := fun IJ =>
    MvPolynomial.C (evalMonomial u IJ.1) * ∏ a, MvPolynomial.X a ^ (IJ.2 a : ℕ)
  choose s hs using fun IJ => exists_eval₂_sub_sum_pBasis_pow_eq_zero (ι := ι) (x := x) (yt := yt) (fun c => hu.1 c) hx (Q IJ)
  let t : (Fin j → Fin p) → (Fin m → Fin p) → MvPowerSeries σ F := fun I' L =>
    ∑ I, ∑ J : σ → Fin p, ((s (I, J) I' L : MvPolynomial σ F) : MvPowerSeries σ F) * pBasisCoeffSeries hu a I J
  have hrt : ∀ I J I' L, Desingularization.NonarchimedeanAnalysis.IsRestricted (((s (I, J) I' L : MvPolynomial σ F) : MvPowerSeries σ F) *
      pBasisCoeffSeries hu a I J) := fun I J I' L => isRestricted_mul (isRestricted_coe _) (isRestricted_pBasisCoeffSeries hu ha I J)
  refine ⟨t, fun I' L => isRestricted_sum _ _ fun I _ => isRestricted_sum _ _ fun J _ => hrt I J I' L, ?_⟩
  intro R _ _ _ _ φ w hφ h1 hw hrel
  have key : ∀ I J, φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) = ∑ I', ∑ L, φ (evalMonomial u I') *
      (∏ l, MvPolynomial.eval₂ φ w (yt l) ^ (L l : ℕ)) * MvPolynomial.eval₂ φ w (s (I, J) I' L) ^ p := by
    intro I J
    have h := hrel _ (hs (I, J))
    rw [MvPolynomial.eval₂_sub, sub_eq_zero] at h
    simpa only [Q, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X] using h
  have hev : ∀ I' L, evalSeriesVia φ w (t I' L) = ∑ I, ∑ J : σ → Fin p,
      MvPolynomial.eval₂ φ w (s (I, J) I' L) * evalSeriesVia φ w (pBasisCoeffSeries hu a I J) := by
    intro I' L
    simp only [t]
    rw [evalSeriesVia_sum hφ h1 hw _ _ (fun I _ => isRestricted_sum _ _ fun J _ => hrt I J I' L)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [evalSeriesVia_sum hφ h1 hw _ _ (fun J _ => hrt I J I' L)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [evalSeriesVia_mul hφ h1 hw (isRestricted_coe _) (isRestricted_pBasisCoeffSeries hu ha I J), evalSeriesVia_coe]
  rw [evalSeriesVia_eq_sum_pBasisCoeffSeries_pow hφ h1 hw hu ha]
  simp only [key, hev, sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
  rw [sum_sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun L _ =>
    Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

end

end Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

end RestrictedPowerExpansion

section PolynomialCoefficientApproximation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

lemma exists_map_subtype_eq_of_coeff_mem {E : Type u} [Field E] (K' : Subfield E) {σ : Type} (P : MvPolynomial σ E)
    (h : ∀ I, P.coeff I ∈ K') : ∃ q : MvPolynomial σ K', MvPolynomial.map K'.subtype q = P := by
  have hmem : P ∈ Set.range (MvPolynomial.map K'.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact hmem

lemma exists_mvPolynomial_norm_coeff_sub_le {σ : Type} {F : Type u} [NormedField F] {f : MvPowerSeries σ F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MvPolynomial σ F, ∀ K, ‖coeff K f - coeff K (Q : MvPowerSeries σ F)‖ ≤ ε := by
  classical
  refine ⟨∑ K ∈ (hf ε hε).toFinset, MvPolynomial.monomial K (coeff K f), fun K => ?_⟩
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · simp [hε.le]
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at h
    rw [sub_zero]
    exact h.le

lemma eq_zero_of_le_mul_pow_of_le_mul {S K0 T ε : ℝ} {p : ℕ} (hp : 2 ≤ p) (hS0 : 0 ≤ S) (hK0 : 0 ≤ K0) (hT : 0 ≤ T)
    (hε : ε = 1 / (2 * (T + 1) ^ 2 * (K0 + 1))) (hSle : S ≤ T * ε) (hSLeK0MulPow : S ≤ K0 * S ^ p) :
    S = 0 := by
  by_contra hne
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hne)
  have hden : 0 < 2 * (T + 1) ^ 2 * (K0 + 1) := by positivity
  have hTε : T * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_iff₀ hden]
    nlinarith [sq_nonneg T]
  have hS1 : S ≤ 1 := by linarith
  have hpow : S ^ p ≤ S ^ 2 := pow_le_pow_of_le_one hS0 hS1 hp
  have h2 : S ≤ K0 * S ^ 2 := hSLeK0MulPow.trans (mul_le_mul_of_nonneg_left hpow hK0)
  have h3 : 1 ≤ K0 * S := by
    have h' : S * 1 ≤ S * (K0 * S) := by nlinarith
    exact le_of_mul_le_mul_left h' hSpos
  have h4 : K0 * S ≤ K0 * (T * ε) := mul_le_mul_of_nonneg_left hSle hK0
  have h5 : K0 * (T * ε) < 1 := by
    rw [hε, mul_one_div, mul_div_assoc', div_lt_one hden]
    nlinarith [sq_nonneg T, mul_nonneg hK0 hT]
  linarith

end Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

end PolynomialCoefficientApproximation
