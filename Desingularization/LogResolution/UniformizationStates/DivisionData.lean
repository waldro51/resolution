module

public import Desingularization.LogResolution.UniformizationStates.WeightedCoeffSize
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

section DominantIndex

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma isIndexZero_of_dominant_zero (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {g : K} (hg0 : g ≠ 0)
    (h : ∀ m, m ≠ 0 → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g 0) : IsIndexZero v θ ρ g :=
  ⟨hg0, fun m hm => by have := h m hm.ne'; rwa [weightedCoeffSize_index_zero hS, weightedCoeffSize_def] at this⟩

lemma exists_minimal_prime_pow_dominant_index {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) :
    ∃ (q a : ℕ) (W : K), q = p ^ a ∧ W ∈ A ∧ (∀ m, m ≠ q → weightedCoeffSize v θ ρ W m < weightedCoeffSize v θ ρ W q) ∧
      ∀ g ∈ A, ∀ j, 0 < j → j < q → ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j := by
  classical
  have hex : ∃ i, 0 < i ∧ ∃ g ∈ A, ∀ m, m ≠ i → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g i := by
    obtain ⟨g, hg, hg0, hn⟩ := hS.nontriv
    obtain ⟨i, hi, -⟩ := exists_dominant_weightedCoeffSize_eq_gaussNorm hS hg hg0
    refine ⟨i, Nat.pos_of_ne_zero fun h0 => hn ?_, g, hg, hi⟩
    subst h0; exact isIndexZero_of_dominant_zero hS hg0 hi
  obtain ⟨hq0, W, hW, hWi⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ A, ∀ j, 0 < j → j < Nat.find hex →
      ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j :=
    fun g hg j hj hjq hgj => Nat.find_min hex hjq ⟨hj, g, hg, hgj⟩
  obtain ⟨a, r, hr, hqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0.ne' p hp.out.ne_one
  refine ⟨Nat.find hex, a, W, ?_, hW, hWi, hmin⟩
  by_contra hne
  have hr1 : r ≠ 1 := fun h => hne (by rw [hqr, h, mul_one])
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; exact hr (dvd_zero p)
  have hpa : 0 < p ^ a := pow_pos hp.out.pos a
  have hlq : p ^ a < Nat.find hex := by
    rw [hqr]; exact lt_mul_of_one_lt_right hpa (by omega)
  have hC : v (((Nat.find hex).choose (p ^ a) : ℕ) : K) = 1 := by
    refine valuation_natCast_eq_one_of_ne_zero (p := p) ?_
    rw [Ne, CharP.cast_eq_zero_iff K p]
    intro hd
    have hmod := choose_prime_pow_mul_modEq (p := p) a r
    rw [← hqr] at hmod
    exact hr (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have hWq : 0 < weightedCoeffSize v θ ρ W (Nat.find hex) := lt_of_le_of_lt (by positivity) (hWi 0 hq0.ne)
  obtain ⟨hs1, -⟩ := dominant_weightedCoeffSize_familyCoeff hS hW hWi hWq hlq.le hC
  exact hmin _ (hS.stab W hW (p ^ a)) (Nat.find hex - p ^ a) (by omega) (by omega) hs1

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma exists_weightedCoeffNorm_sub_X_pow_le_of_dominant (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {q : ℕ} (hq : 0 < q) {W : K} (hW : W ∈ A)
    (hWi : ∀ m, m ≠ q → weightedCoeffSize v θ ρ W m < weightedCoeffSize v θ ρ W q) :
    ∃ α ∈ A, ∃ ϑ : ℝ≥0, ϑ < 1 ∧
      ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q := by
  have hρ := hS.pos
  have hWq : 0 < weightedCoeffSize v θ ρ W q := lt_of_le_of_lt (by positivity) (hWi 0 hq.ne)
  have hC1 : v (((q.choose q : ℕ)) : K) = 1 := by rw [Nat.choose_self, Nat.cast_one, v.map_one]
  obtain ⟨ha'i, ha'v⟩ := dominant_weightedCoeffSize_familyCoeff hS hW hWi hWq le_rfl hC1
  rw [Nat.sub_self] at ha'i ha'v
  have hv' : v (familyCoeff θ q W) * ρ ^ q = weightedCoeffSize v θ ρ W q := by rw [← weightedCoeffSize_index_zero hS]; exact ha'v
  have ha'0 : familyCoeff θ q W ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hv'; exact hWq.ne hv'
  have hid : IsIndexZero v θ ρ (familyCoeff θ q W) := isIndexZero_of_dominant_zero hS ha'0 ha'i
  have hαA := hS.unit _ (hS.stab W hW q) hid
  set α := (familyCoeff θ q W)⁻¹ with hαdef
  have hα0 : α ≠ 0 := inv_ne_zero ha'0
  have hvα : 0 < v α := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hα0
  have hva : v α * v (familyCoeff θ q W) = 1 := by rw [← map_mul, inv_mul_cancel₀ ha'0, map_one]
  have ha'pos : 0 < weightedCoeffSize v θ ρ (familyCoeff θ q W) 0 := by
    rw [weightedCoeffSize_index_zero hS, pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact ha'0
  obtain ⟨j, hj, -⟩ := exists_dominant_weightedCoeffSize_eq_gaussNorm hS hαA hα0
  have hjpos : 0 < weightedCoeffSize v θ ρ α j := by
    by_cases h : j = 0
    · rw [h, weightedCoeffSize_index_zero hS]; exact hvα
    · exact lt_of_le_of_lt (by positivity) (hj 0 (Ne.symm h))
  have hj0 : j = 0 := by
    by_contra hjne
    have h := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.valuation_coeff_mul_sub_dominant_lt hρ hjpos ha'pos hj ha'i j
    rw [if_pos (add_zero j).symm, ← map_mul, inv_mul_cancel₀ ha'0, map_one, PowerSeries.coeff_one,
      if_neg hjne, zero_sub, Valuation.map_neg, map_mul] at h
    have e : Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ α) j * Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ q W)) 0 = v (PowerSeries.coeff j (θ α)) *
        v (PowerSeries.coeff 0 (θ (familyCoeff θ q W))) * ρ ^ j := by
      simp only [Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm, pow_zero, mul_one]; ring
    rw [e] at h; exact lt_irrefl _ h
  subst hj0
  have hstr := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.valuation_coeff_mul_sub_dominant_lt hρ hWq hjpos hWi hj
  have hR : weightedCoeffSize v θ ρ W q * weightedCoeffSize v θ ρ α 0 = ρ ^ q := by
    rw [← hv', weightedCoeffSize_index_zero hS]
    calc v (familyCoeff θ q W) * ρ ^ q * v α = (v α * v (familyCoeff θ q W)) * ρ ^ q := by ring
      _ = ρ ^ q := by rw [hva, one_mul]
  have h0α : PowerSeries.coeff 0 (θ α) = α := hS.const α
  have h1 : PowerSeries.coeff q (θ W) * α = 1 := mul_inv_cancel₀ ha'0
  have hcoef : ∀ n, PowerSeries.coeff n (θ (W * α) - PowerSeries.X ^ q) =
      PowerSeries.coeff n (θ W * θ α) - (if n = q + 0 then PowerSeries.coeff q (θ W) *
        PowerSeries.coeff 0 (θ α) else 0) := by
    intro n
    rw [map_sub, PowerSeries.coeff_X_pow, add_zero, map_mul]
    split_ifs
    · rw [h0α, h1]
    · rfl
  have hlt : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n < ρ ^ q := fun n => by
    unfold Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm; rw [hcoef n, ← hR]; exact hstr n
  have hu : W * α ∈ A := A.mul_mem hW hαA
  have hT : Filter.Tendsto (fun n => Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n) Filter.atTop
      (nhds 0) := by
    refine (hS.conv _ hu).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop q] with n hn
    show v (PowerSeries.coeff n (θ (W * α))) * ρ ^ n = _
    unfold Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm; rw [map_sub, PowerSeries.coeff_X_pow, if_neg hn.ne', sub_zero]
  obtain ⟨β, hβ, hβb⟩ := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.exists_lt_forall_le_of_tendsto_zero (pow_pos hρ q) hlt hT
  refine ⟨α, hαA, β / ρ ^ q, (div_lt_one (pow_pos hρ q)).mpr hβ, fun n => ?_⟩
  rw [div_mul_cancel₀ _ (pow_pos hρ q).ne']; exact hβb n

end

end Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

end DominantIndex

section WeightedCoeffSizeReduction

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma weightedCoeffSize_sub_familyCoeff_mul_pow_le {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) {u : K} {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ u - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    {B δ : ℝ≥0} (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ)
    {h : K} (hh : h ∈ A) (hB : ∀ n, weightedCoeffSize v θ ρ h n ≤ B) (M : ℕ)
    (htop : ∀ n, q * (M + 1) ≤ n → weightedCoeffSize v θ ρ h n ≤ δ) :
    (∀ n, q * M ≤ n → weightedCoeffSize v θ ρ (h - familyCoeff θ (q * M) h * u ^ M) n ≤ δ) ∧
      (∀ n, n < q * M → weightedCoeffSize v θ ρ (familyCoeff θ (q * M) h * u ^ M) n ≤ ϑ * B) := by
  have hρ := hS.pos
  have hρM : 0 < ρ ^ (q * M) := pow_pos hρ _
  have hFb : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ u ^ M - PowerSeries.X ^ (q * M)) n ≤ ϑ * ρ ^ (q * M) :=
    Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_pow_sub_X_pow_le hρ hϑ (by ring) hE M
  have hgn : gaussNorm v θ ρ h ≤ B := gaussNorm_le hB
  have hcB : c * gaussNorm v θ ρ h ≤ c * B := mul_le_mul_of_nonneg_left hgn (by positivity)
  have hPb' : ∀ r, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ (q * M) h)) r * ρ ^ (q * M) ≤
      max (weightedCoeffSize v θ ρ h (r + q * M)) (c * B) := fun r =>
    (weightedCoeffSize_familyCoeff_mul_pow_le hS hh (q * M) r).trans (max_le_max le_rfl hcB)
  have hPb : ∀ r, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ (q * M) h)) r ≤ B / ρ ^ (q * M) := fun r => by
    rw [le_div_iff₀ hρM]
    refine (hPb' r).trans (max_le (hB _) ?_)
    calc c * B ≤ 1 * B := mul_le_mul_of_nonneg_right hS.lt.le (by positivity)
      _ = B := one_mul B
  have hPF : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ (q * M) h) * (θ u ^ M - PowerSeries.X ^ (q * M))) n ≤ ϑ * B :=
    fun n => by
      refine (Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_mul_le hρ hPb hFb n).trans (le_of_eq ?_)
      field_simp
  have hD : θ (familyCoeff θ (q * M) h * u ^ M) = PowerSeries.X ^ (q * M) * θ (familyCoeff θ (q * M) h) +
      θ (familyCoeff θ (q * M) h) * (θ u ^ M - PowerSeries.X ^ (q * M)) := by
    rw [map_mul, map_pow]; ring
  have hXP : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (PowerSeries.X ^ (q * M) * θ (familyCoeff θ (q * M) h)) n =
      if q * M ≤ n then Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ (q * M) h)) (n - q * M) * ρ ^ (q * M) else 0 := by
    intro n; unfold Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm; rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hn
    · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    · simp
  constructor
  · intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + q * M := ⟨n - q * M, by omega⟩
    have hsplit : θ (h - familyCoeff θ (q * M) h * u ^ M) =
        (θ h - PowerSeries.X ^ (q * M) * θ (familyCoeff θ (q * M) h)) -
          θ (familyCoeff θ (q * M) h) * (θ u ^ M - PowerSeries.X ^ (q * M)) := by
      rw [map_sub, hD]; ring
    show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (h - familyCoeff θ (q * M) h * u ^ M)) (r + q * M) ≤ δ
    rw [hsplit]
    refine (Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_sub_le _ _ _).trans (max_le ?_ ((hPF _).trans hϑδ))
    by_cases hr : r < q
    · have hC : (((r + q * M).choose (q * M) : ℕ) : K) = 1 := by
        rw [← Nat.cast_one, CharP.natCast_eq_natCast K p]
        have hr' : r < p ^ a := by rw [← hqa]; exact hr
        have := choose_prime_pow_mul_add_modEq_one (p := p) a M r hr'
        rw [hqa, add_comm]; exact this
      have he := hS.characterDegree h hh (q * M) r
      rw [hC, one_mul] at he
      unfold Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm
      rw [map_sub, PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
        ← neg_sub, Valuation.map_neg]
      exact (he.trans hcB).trans hcδ
    · have hle : q * (M + 1) ≤ r + q * M := by rw [mul_add, mul_one]; omega
      refine (Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_sub_le _ _ _).trans (max_le (htop _ hle) ?_)
      rw [hXP, if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact (hPb' r).trans (max_le (htop _ hle) hcδ)
  · intro n hn
    show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ (q * M) h * u ^ M)) n ≤ ϑ * B
    rw [hD]
    refine (Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_add_le _ _ _).trans (max_le ?_ (hPF n))
    rw [hXP, if_neg (by omega)]; positivity

end

end Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

end WeightedCoeffSizeReduction

section ReductionModProduct

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma exists_reduction_mod_mul_of_tail_le {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    {B δ : ℝ≥0} (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) (hδB : δ ≤ B) {g : K} :
    ∀ M, ∀ h ∈ A, (∃ x ∈ A, g - h = W * x) → (∀ n, weightedCoeffSize v θ ρ h n ≤ B) →
      (∀ n, q * (M + 1) ≤ n → weightedCoeffSize v θ ρ h n ≤ δ) → (∀ n, n < q → weightedCoeffSize v θ ρ (g - h) n ≤ ϑ * B) →
      ∃ h ∈ A, (∃ x ∈ A, g - h = W * x) ∧ (∀ n, weightedCoeffSize v θ ρ h n ≤ B) ∧
        (∀ n, q ≤ n → weightedCoeffSize v θ ρ h n ≤ δ) ∧ (∀ n, n < q → weightedCoeffSize v θ ρ (g - h) n ≤ ϑ * B) := by
  intro M
  induction M with
  | zero =>
    intro h hh hx hB htop hlow
    exact ⟨h, hh, hx, hB, fun n hn => htop n (by simpa using hn), hlow⟩
  | succ M ih =>
    intro h hh hx hB htop hlow
    obtain ⟨h1, h2⟩ := weightedCoeffSize_sub_familyCoeff_mul_pow_le hS hqa hϑ hE hcδ hϑδ hh hB (M + 1) htop
    have hDA : familyCoeff θ (q * (M + 1)) h * (W * α) ^ (M + 1) ∈ A :=
      A.mul_mem (hS.stab h hh _) (A.pow_mem (A.mul_mem hW hα) _)
    refine ih (h - familyCoeff θ (q * (M + 1)) h * (W * α) ^ (M + 1)) (A.sub_mem hh hDA) ?_ ?_ h1 ?_
    · obtain ⟨x, hxA, hxe⟩ := hx
      refine ⟨x + familyCoeff θ (q * (M + 1)) h * α * (W * α) ^ M, A.add_mem hxA
        (A.mul_mem (A.mul_mem (hS.stab h hh _) hα) (A.pow_mem (A.mul_mem hW hα) _)), ?_⟩
      linear_combination hxe
    · intro n
      by_cases hn : q * (M + 1) ≤ n
      · exact (h1 n hn).trans hδB
      · show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (h - familyCoeff θ (q * (M + 1)) h * (W * α) ^ (M + 1))) n ≤ B
        rw [map_sub]
        exact (Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_sub_le _ _ _).trans (max_le (hB n) ((h2 n (by omega)).trans (hϑδ.trans hδB)))
    · intro n hn
      have hq1 : q * 1 ≤ q * (M + 1) := Nat.mul_le_mul_left q (by omega)
      rw [mul_one] at hq1
      have hqn : n < q * (M + 1) := by omega
      show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (g - (h - familyCoeff θ (q * (M + 1)) h * (W * α) ^ (M + 1)))) n ≤ ϑ * B
      have e : g - (h - familyCoeff θ (q * (M + 1)) h * (W * α) ^ (M + 1)) =
          (g - h) + familyCoeff θ (q * (M + 1)) h * (W * α) ^ (M + 1) := by ring
      rw [e, map_add]
      exact (Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_add_le _ _ _).trans (max_le (hlow n hn) (h2 n hqn))

lemma exists_reduction_mod_mul {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) (hq : 0 < q) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    {B δ : ℝ≥0} (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) (hδB : δ ≤ B) (hδ : 0 < δ) {g : K}
    (hg : g ∈ A) (hB : ∀ n, weightedCoeffSize v θ ρ g n ≤ B) :
    ∃ h ∈ A, (∃ x ∈ A, g - h = W * x) ∧ (∀ n, weightedCoeffSize v θ ρ h n ≤ B) ∧
      (∀ n, q ≤ n → weightedCoeffSize v θ ρ h n ≤ δ) ∧ (∀ n, n < q → weightedCoeffSize v θ ρ (g - h) n ≤ ϑ * B) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((hS.conv g hg).eventually_lt_const hδ)
  refine exists_reduction_mod_mul_of_tail_le hS hqa hW hα hϑ hE hcδ hϑδ hδB N0 g hg ⟨0, A.zero_mem, by ring⟩ hB
    (fun n hn => (hN0 n ?_).le) (fun n _ => ?_)
  · have : 1 * (N0 + 1) ≤ q * (N0 + 1) := Nat.mul_le_mul_right (N0 + 1) hq
    rw [one_mul] at this
    omega
  · show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (g - g)) n ≤ ϑ * B
    rw [sub_self, map_zero, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_zero]
    positivity

end

end Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

end ReductionModProduct

section WeightedCoeffSizeAddSub

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma weightedCoeffSize_zero (n : ℕ) : weightedCoeffSize v θ ρ 0 n = 0 := by
  show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ 0) n = 0
  rw [map_zero, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_zero]

lemma gaussNorm_zero : gaussNorm v θ ρ (0 : K) = 0 :=
  le_antisymm (gaussNorm_le fun n => (weightedCoeffSize_zero n).le) (by positivity)

lemma weightedCoeffSize_sub_le (g h : K) (n : ℕ) : weightedCoeffSize v θ ρ (g - h) n ≤ max (weightedCoeffSize v θ ρ g n) (weightedCoeffSize v θ ρ h n) := by
  show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (g - h)) n ≤ _
  rw [map_sub]; exact Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_sub_le _ _ _

lemma weightedCoeffSize_add_le (g h : K) (n : ℕ) : weightedCoeffSize v θ ρ (g + h) n ≤ max (weightedCoeffSize v θ ρ g n) (weightedCoeffSize v θ ρ h n) := by
  show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (g + h)) n ≤ _
  rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_add_le _ _ _

lemma weightedCoeffSize_le_max_sub (g h : K) (n : ℕ) : weightedCoeffSize v θ ρ h n ≤ max (weightedCoeffSize v θ ρ g n) (weightedCoeffSize v θ ρ (g - h) n) := by
  have e : h = g - (g - h) := by ring
  conv_lhs => rw [e]
  exact weightedCoeffSize_sub_le _ _ _

lemma exists_mul_gaussNorm_sub_le_or_isIndexZero {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) (hq : 0 < q) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ1 : ϑ < 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    (hmin : ∀ g ∈ A, ∀ j, 0 < j → j < q → ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j)
    {g : K} (hg : g ∈ A) :
    ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
      (gaussNorm v θ ρ (g - W * x) ≤ max (max c ϑ) (1 / 2) * gaussNorm v θ ρ g ∨ IsIndexZero v θ ρ (g - W * x)) := by
  set c1 := max (max c ϑ) (1 / 2 : ℝ≥0) with hc1
  have hc1le : c1 ≤ 1 := max_le (max_le hS.lt.le hϑ1.le) (by norm_num)
  have hcc : c ≤ c1 := le_max_of_le_left (le_max_left _ _)
  have hϑc : ϑ ≤ c1 := le_max_of_le_left (le_max_right _ _)
  have hc1pos : 0 < c1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  by_cases hg0 : g = 0
  · refine ⟨0, A.zero_mem, ?_, Or.inl ?_⟩ <;> simp [hg0, gaussNorm_zero]
  have hB : ∀ n, weightedCoeffSize v θ ρ g n ≤ gaussNorm v θ ρ g := weightedCoeffSize_le_gaussNorm hS hg
  have hvg : 0 < v g := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hg0
  have hBpos : 0 < gaussNorm v θ ρ g := lt_of_lt_of_le (by rw [weightedCoeffSize_index_zero hS]; exact hvg) (hB 0)
  have hcB : c * gaussNorm v θ ρ g ≤ c1 * gaussNorm v θ ρ g := mul_le_mul_of_nonneg_right hcc (by positivity)
  have hϑB : ϑ * gaussNorm v θ ρ g ≤ c1 * gaussNorm v θ ρ g := mul_le_mul_of_nonneg_right hϑc (by positivity)
  have hc1B : c1 * gaussNorm v θ ρ g ≤ gaussNorm v θ ρ g := mul_le_of_le_one_left (by positivity) hc1le
  by_cases hcase : ∀ n, n < q → weightedCoeffSize v θ ρ g n ≤ c1 * gaussNorm v θ ρ g
  · obtain ⟨h, hh, ⟨x, hxA, hxe⟩, hhB, htop, hlow⟩ := exists_reduction_mod_mul hS hqa hq hW hα hϑ1.le hE hcB hϑB hc1B
      (mul_pos hc1pos hBpos) hg hB
    have hh' : g - W * x = h := by rw [← hxe]; ring
    refine ⟨x, hxA, ?_, Or.inl ?_⟩
    · rw [← hxe]
      exact gaussNorm_le fun n => (weightedCoeffSize_sub_le g h n).trans (max_le (hB n) (hhB n))
    · rw [hh']
      refine gaussNorm_le fun n => ?_
      by_cases hn : q ≤ n
      · exact htop n hn
      · exact (weightedCoeffSize_le_max_sub g h n).trans (max_le (hcase n (by omega)) ((hlow n (by omega)).trans hϑB))
  · push Not at hcase
    obtain ⟨n1, hn1q, hn1⟩ := hcase
    obtain ⟨n0, hn0mem, hn0max⟩ := (Finset.range q).exists_max_image (weightedCoeffSize v θ ρ g)
      ⟨0, Finset.mem_range.mpr hq⟩
    have hn0q : n0 < q := Finset.mem_range.mp hn0mem
    have hδ : c1 * gaussNorm v θ ρ g < weightedCoeffSize v θ ρ g n0 :=
      lt_of_lt_of_le hn1 (hn0max n1 (Finset.mem_range.mpr hn1q))
    obtain ⟨h, hh, ⟨x, hxA, hxe⟩, hhB, htop, hlow⟩ := exists_reduction_mod_mul hS hqa hq hW hα hϑ1.le hE
      (hcB.trans hδ.le) (hϑB.trans hδ.le) (hB n0) (lt_of_le_of_lt (by positivity) hδ) hg hB
    have hh' : g - W * x = h := by rw [← hxe]; ring
    refine ⟨x, hxA, ?_, Or.inr ?_⟩
    · rw [← hxe]
      exact gaussNorm_le fun n => (weightedCoeffSize_sub_le g h n).trans (max_le (hB n) (hhB n))
    rw [hh']
    have hall : ∀ n, weightedCoeffSize v θ ρ h n ≤ weightedCoeffSize v θ ρ g n0 := fun n => by
      by_cases hn : q ≤ n
      · exact htop n hn
      · exact (weightedCoeffSize_le_max_sub g h n).trans (max_le (hn0max n (Finset.mem_range.mpr (by omega)))
          ((hlow n (by omega)).trans (hϑB.trans hδ.le)))
    have hexact : weightedCoeffSize v θ ρ h n0 = weightedCoeffSize v θ ρ g n0 := by
      have hl := hlow n0 hn0q
      have hlt : v (PowerSeries.coeff n0 (θ (g - h))) < v (PowerSeries.coeff n0 (θ g)) :=
        lt_of_mul_lt_mul_right (lt_of_le_of_lt hl (hϑB.trans_lt hδ)) (by positivity)
      have e : PowerSeries.coeff n0 (θ h) =
          PowerSeries.coeff n0 (θ g) - PowerSeries.coeff n0 (θ (g - h)) := by
        rw [map_sub, map_sub]; ring
      show v (PowerSeries.coeff n0 (θ h)) * ρ ^ n0 = v (PowerSeries.coeff n0 (θ g)) * ρ ^ n0
      rw [e, v.map_sub_eq_of_lt_left hlt]
    have hpos0 : 0 < weightedCoeffSize v θ ρ h n0 := by
      rw [hexact]; exact lt_of_le_of_lt (by positivity) hδ
    have hh0 : h ≠ 0 := by
      intro h0; rw [h0, weightedCoeffSize_zero] at hpos0; exact lt_irrefl _ hpos0
    obtain ⟨j, hj, -⟩ := exists_dominant_weightedCoeffSize_eq_gaussNorm hS hh hh0
    have hjn : j = n0 := by
      by_contra hne
      have := hj n0 (Ne.symm hne)
      have h2 := hall j
      rw [← hexact] at h2
      exact lt_irrefl _ (lt_of_lt_of_le this h2)
    subst hjn
    have hj0 : j = 0 := by
      by_contra hne
      exact hmin h hh j (Nat.pos_of_ne_zero hne) hn0q hj
    subst hj0
    exact isIndexZero_of_dominant_zero hS hh0 hj

end

end Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

end WeightedCoeffSizeAddSub

section DivisionData

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

namespace WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma exists_gaussNorm_sub_mul_le_pow_or_isIndexZero {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) (hq : 0 < q) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ1 : ϑ < 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    (hmin : ∀ g ∈ A, ∀ j, 0 < j → j < q → ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j) :
    ∀ N : ℕ, ∀ g ∈ A, ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
      (gaussNorm v θ ρ (g - W * x) ≤ max (max c ϑ) (1 / 2) ^ N * gaussNorm v θ ρ g ∨ IsIndexZero v θ ρ (g - W * x)) := by
  intro N
  induction N with
  | zero =>
    intro g hg
    refine ⟨0, A.zero_mem, ?_, Or.inl ?_⟩ <;> simp [gaussNorm_zero]
  | succ N ih =>
    intro g hg
    obtain ⟨x, hxA, hx1, hx2⟩ := ih g hg
    rcases hx2 with hx2 | hx2
    · have hhA : g - W * x ∈ A := A.sub_mem hg (A.mul_mem hW hxA)
      have hgh : gaussNorm v θ ρ (g - W * x) ≤ gaussNorm v θ ρ g :=
        gaussNorm_le fun n => (weightedCoeffSize_sub_le _ _ n).trans
          (max_le (weightedCoeffSize_le_gaussNorm hS hg n) ((weightedCoeffSize_le_gaussNorm hS (A.mul_mem hW hxA) n).trans hx1))
      obtain ⟨y, hyA, hy1, hy2⟩ := exists_mul_gaussNorm_sub_le_or_isIndexZero hS hqa hq hW hα hϑ1 hE hmin hhA
      have e : g - W * (x + y) = (g - W * x) - W * y := by ring
      refine ⟨x + y, A.add_mem hxA hyA, ?_, ?_⟩
      · rw [mul_add]
        refine gaussNorm_le fun n => (weightedCoeffSize_add_le _ _ n).trans (max_le ?_ ?_)
        · exact (weightedCoeffSize_le_gaussNorm hS (A.mul_mem hW hxA) n).trans hx1
        · exact (weightedCoeffSize_le_gaussNorm hS (A.mul_mem hW hyA) n).trans (hy1.trans hgh)
      · rw [e]
        refine hy2.imp_left fun h => h.trans ?_
        calc max (max c ϑ) (1 / 2) * gaussNorm v θ ρ (g - W * x)
            ≤ max (max c ϑ) (1 / 2) * (max (max c ϑ) (1 / 2) ^ N * gaussNorm v θ ρ g) :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = max (max c ϑ) (1 / 2) ^ (N + 1) * gaussNorm v θ ρ g := by ring
    · exact ⟨x, hxA, hx1, Or.inr hx2⟩

end

end WeierstrassDivision

open Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision in
theorem existsDivisionData {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsDivisionData k := by
  intro K _ _ v θ ρ c A hS
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨q, a, W, hqa, hW, hWi, hmin⟩ := exists_minimal_prime_pow_dominant_index (p := p) hS
  have hq : 0 < q := by rw [hqa]; exact pow_pos (Fact.out : p.Prime).pos a
  obtain ⟨α, hα, ϑ, hϑ1, hE⟩ := exists_weightedCoeffNorm_sub_X_pow_le_of_dominant hS hq hW hWi
  refine ⟨W, hW, ⟨q, hq, hWi⟩, fun g hg ε hε => ?_⟩
  have hc1 : max (max c ϑ) (1 / 2 : ℝ≥0) < 1 := max_lt (max_lt hS.lt hϑ1) (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max (max c ϑ) (1 / 2 : ℝ≥0) ^ N * gaussNorm v θ ρ g ≤ ε := by
    by_cases h0 : gaussNorm v θ ρ g = 0
    · exact ⟨0, by rw [h0, mul_zero]; exact hε.le⟩
    · obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.mpr h0)) hc1
      exact ⟨N, ((lt_div_iff₀ (pos_iff_ne_zero.mpr h0)).mp hN).le⟩
  obtain ⟨x, hx, h1, h2⟩ := exists_gaussNorm_sub_mul_le_pow_or_isIndexZero hS hqa hq hW hα hϑ1 hE hmin N g hg
  exact ⟨x, hx, h1, h2.imp_left fun h => h.trans hN⟩

end Desingularization.LogResolution.AlgClosedValuedFields

end DivisionData
