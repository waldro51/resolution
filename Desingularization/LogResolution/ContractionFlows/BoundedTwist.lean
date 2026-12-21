module

public import Desingularization.LogResolution.ContractionFlows.OrthonormalPBasisMap
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

section DenseSubringOrthonormal

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [hp : Fact p.Prime]
  {σ : Type} [Fintype σ] [DecidableEq σ]

def evalMonomialField (w : σ → Q) (I : σ → Fin p) : Q := ∏ m, w m ^ (I m : ℕ)

lemma exists_ne_zero_mul_mem_of_eq_div (R : Subring Q) {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → Q)
    (h : ∀ i, ∃ r ∈ R, ∃ s ∈ R, a i = r / s) : ∃ t ∈ R, t ≠ 0 ∧ ∀ i, a i * t ∈ R := by
  classical
  choose r hr s hs has using h
  let s' : ι → Q := fun i => if s i = 0 then 1 else s i
  have hs'R : ∀ i, s' i ∈ R := fun i => by
    simp only [s']; split_ifs
    · exact R.one_mem
    · exact hs i
  have hs'0 : ∀ i, s' i ≠ 0 := fun i => by
    simp only [s']; split_ifs with h
    · exact one_ne_zero
    · exact h
  refine ⟨∏ i, s' i, Subring.prod_mem _ fun i _ => hs'R i, Finset.prod_ne_zero_iff.2 fun i _ => hs'0 i,
    fun i => ?_⟩
  by_cases h0 : s i = 0
  · rw [has i, h0, div_zero, zero_mul]; exact R.zero_mem
  · rw [← Finset.mul_prod_erase Finset.univ s' (Finset.mem_univ i), has i]
    have : s' i = s i := by simp [s', h0]
    rw [this, show r i / s i * (s i * ∏ x ∈ Finset.univ.erase i, s' x) = r i * ∏ x ∈ Finset.univ.erase i, s' x by
      field_simp]
    exact R.mul_mem (hr i) (Subring.prod_mem _ fun j _ => hs'R j)

variable [CharP Q p]

theorem isOrthonormalPBasis_of_dense_subring (R : Subring Q) (F : Subfield Q) [CompleteSpace Q] (hFc : IsClosed (F : Set Q))
    (hRF : ∀ r ∈ R, r ∈ F) (hFd : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ r ∈ R, ∃ s ∈ R, ‖x - r / s‖ < ε)
    (w : σ → F) (hw1 : ∀ m, ‖w m‖ ≤ 1)
    (hspan : ∀ r ∈ R, ∃ c : (σ → Fin p) → Q, (∀ I, c I ∈ R) ∧
      r = ∑ I, evalMonomialField (fun m => (w m : Q)) I * c I ^ p)
    (horth : ∀ c : (σ → Fin p) → Q, (∀ I, c I ∈ R) → ∀ J,
      ‖c J‖ ^ p ≤ ‖∑ I, evalMonomialField (fun m => (w m : Q)) I * c I ^ p‖) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  set W : σ → Q := fun m => (w m : Q) with hW
  let D : Set Q := {x | ∃ r ∈ R, ∃ s ∈ R, x = r / s}
  have hDF : ∀ x ∈ D, x ∈ F := by
    rintro x ⟨r, hr, s, hs, rfl⟩; exact F.div_mem (hRF r hr) (hRF s hs)
  have hp0 : 0 < p := hp.out.pos
  have fspan : ∀ x ∈ D, ∃ a : (σ → Fin p) → Q, (∀ I, a I ∈ D) ∧ x = ∑ I, evalMonomialField W I * a I ^ p := by
    rintro x ⟨r, hr, s, hs, rfl⟩
    obtain ⟨c, hcR, hc⟩ := hspan (r * s ^ (p - 1)) (R.mul_mem hr (R.pow_mem hs _))
    by_cases hs0 : s = 0
    · refine ⟨fun _ => 0, fun _ => ⟨0, R.zero_mem, 1, R.one_mem, by simp⟩, ?_⟩
      simp [hs0, zero_pow hp0.ne']
    refine ⟨fun I => c I / s, fun I => ⟨c I, hcR I, s, hs, rfl⟩, ?_⟩
    have e1 : r / s = r * s ^ (p - 1) / s ^ p := by
      have : s ^ p = s ^ (p - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hp0]
      rw [this]; field_simp
    rw [e1, hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [div_pow, mul_div_assoc]
  have forth : ∀ a : (σ → Fin p) → Q, (∀ I, a I ∈ D) → ∀ J, ‖a J‖ ^ p ≤ ‖∑ I, evalMonomialField W I * a I ^ p‖ := by
    intro a ha J
    obtain ⟨t, htR, ht0, hat⟩ := exists_ne_zero_mul_mem_of_eq_div R a (fun I => by
      obtain ⟨r, hr, s, hs, e⟩ := ha I; exact ⟨r, hr, s, hs, e⟩)
    have h1 := horth (fun I => a I * t) hat J
    have e2 : ∑ I, evalMonomialField W I * (a I * t) ^ p = t ^ p * ∑ I, evalMonomialField W I * a I ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_; rw [mul_pow]; ring
    rw [e2] at h1
    simp only [norm_mul, norm_pow, mul_pow] at h1
    rw [mul_comm (‖t‖ ^ p)] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (norm_pos_iff.2 ht0) p)
  have hFD : ∀ x ∈ F, x ∈ closure D := fun x hx => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨r, hr, s, hs, h⟩ := hFd x hx ε hε
    exact ⟨r / s, ⟨r, hr, s, hs, rfl⟩, by rw [dist_eq_norm]; exact h⟩
  have corth : ∀ a : (σ → Fin p) → Q, (∀ I, a I ∈ F) → ∀ J, ‖a J‖ ^ p ≤ ‖∑ I, evalMonomialField W I * a I ^ p‖ := by
    intro a ha J
    let G : ((σ → Fin p) → Q) → ℝ := fun b => ‖∑ I, evalMonomialField W I * b I ^ p‖ - ‖b J‖ ^ p
    have hG : Continuous G := by fun_prop
    have hcl : IsClosed {b | 0 ≤ G b} := isClosed_le continuous_const hG
    have hsub : Set.pi Set.univ (fun _ => D) ⊆ {b | 0 ≤ G b} := fun b hb => by
      simp only [Set.mem_setOf_eq, G, sub_nonneg]
      exact forth b (fun I => hb I (Set.mem_univ _)) J
    have hmem : a ∈ closure (Set.pi Set.univ (fun _ => D)) := by
      rw [closure_pi_set]; exact fun I _ => hFD _ (ha I)
    have := hcl.closure_subset_iff.2 hsub hmem
    simpa [G, sub_nonneg] using this
  have cspan : ∀ x ∈ F, ∃ a : (σ → Fin p) → Q, (∀ I, a I ∈ F) ∧ x = ∑ I, evalMonomialField W I * a I ^ p := by
    intro x hx
    obtain ⟨d, hdD, hdx⟩ := mem_closure_iff_seq_limit.1 (hFD x hx)
    choose a haD had using fun k => fspan (d k) (hdD k)
    have hcd : CauchySeq d := hdx.cauchySeq
    have hca : ∀ I, CauchySeq fun k => a k I := by
      intro I
      rw [Metric.cauchySeq_iff] at hcd ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcd (ε ^ p) (pow_pos hε p)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := corth (fun K => a m K - a n K) (fun K => F.sub_mem (hDF _ (haD m K)) (hDF _ (haD n K))) I
      have e3 : ∑ K, evalMonomialField W K * (a m K - a n K) ^ p = d m - d n := by
        rw [had m, had n, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [e3, ← dist_eq_norm, ← dist_eq_norm] at h1
      exact lt_of_pow_lt_pow_left₀ p hε.le (h1.trans_lt (hN m hm n hn))
    choose b hb using fun I => cauchySeq_tendsto_of_complete (hca I)
    refine ⟨b, fun I => hFc.mem_of_tendsto (hb I) (Filter.Eventually.of_forall fun k => hDF _ (haD k I)), ?_⟩
    have ht : Filter.Tendsto (fun k => ∑ I, evalMonomialField W I * a k I ^ p) Filter.atTop
        (nhds (∑ I, evalMonomialField W I * b I ^ p)) :=
      tendsto_finset_sum _ fun I _ => ((hb I).pow p).const_mul _
    have ht' : Filter.Tendsto d Filter.atTop (nhds (∑ I, evalMonomialField W I * b I ^ p)) := by
      refine ht.congr fun k => ?_; rw [had k]
    exact tendsto_nhds_unique hdx ht'
  refine ⟨fun x => ?_, fun a J => ⟨?_, hw1⟩⟩
  · obtain ⟨a, haF, ha⟩ := cspan x x.2
    refine ⟨fun I => ⟨a I, haF I⟩, Subtype.ext ?_⟩
    rw [ha]; simp [evalMonomialField, W]
  · have := corth (fun I => (a I : Q)) (fun I => (a I).2) J
    have e4 : ((∑ I, (∏ m, w m ^ (I m : ℕ)) * a I ^ p : F) : Q) = ∑ I, evalMonomialField W I * (a I : Q) ^ p := by
      simp [evalMonomialField, W]
    show ‖(a J : Q)‖ ^ p ≤ ‖((∑ I, (∏ m, w m ^ (I m : ℕ)) * a I ^ p : F) : Q)‖
    rw [e4]; exact this
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end DenseSubringOrthonormal

section MonomialSeriesExpansion

open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A]

lemma mvPowerSeries_coeff_eq_coeff (f : PowerSeries A) (I : Unit →₀ ℕ) : MvPowerSeries.coeff I f = coeff (I ()) f := by
  rw [coeff_def rfl]

lemma norm_coeff_le_supNorm {f : PowerSeries A} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) : ‖coeff n f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf (Finsupp.single () n)
  rw [mvPowerSeries_coeff_eq_coeff] at h
  simpa using h

lemma supNorm_le_of_norm_coeff_le {f : PowerSeries A} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖coeff n f‖ ≤ C) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC fun I => by rw [mvPowerSeries_coeff_eq_coeff]; exact h _

lemma hasBoundedCoeffs_of_norm_coeff_le {f : PowerSeries A} {C : ℝ} (h : ∀ n, ‖coeff n f‖ ≤ C) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨C, fun I => by rw [mvPowerSeries_coeff_eq_coeff]; exact h _⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP A p]

lemma coeff_pow_char (f : PowerSeries A) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then coeff (n / p) f ^ p else 0 := by
  have h1 : n < n + 1 := Nat.lt_succ_self n
  rw [← coeff_coe_trunc_of_lt h1, ← trunc_trunc_pow, coeff_coe_trunc_of_lt h1, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, ← Polynomial.map_frobenius_expand p, Polynomial.coeff_map,
    Polynomial.coeff_expand hp.out.pos]
  split_ifs with h
  · rw [frobenius_def, coeff_trunc, if_pos]
    exact lt_of_le_of_lt (Nat.div_le_self n p) h1
  · rw [frobenius_def, zero_pow hp.out.ne_zero]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def evalMonomial (z : σ → A) (I : σ → Fin p) : A := ∏ i, z i ^ (I i : ℕ)

noncomputable def monomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : PowerSeries A :=
  C (evalMonomial z fun i => I (Sum.inl i)) * X ^ (I (Sum.inr 0) : ℕ)

def extendIndex (I₁ : σ → Fin p) (e : Fin p) : σ ⊕ Fin 1 → Fin p := Sum.elim I₁ fun _ => e

lemma extendIndex_inl_inr (I : σ ⊕ Fin 1 → Fin p) : extendIndex (fun i => I (Sum.inl i)) (I (Sum.inr 0)) = I := by
  funext m
  rcases m with i | a
  · rfl
  · simp [extendIndex, Fin.fin_one_eq_zero a]

lemma sum_extendIndex {M : Type*} [AddCommMonoid M] (g : (σ ⊕ Fin 1 → Fin p) → M) :
    ∑ I, g I = ∑ I₁ : σ → Fin p, ∑ e : Fin p, g (extendIndex I₁ e) := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow σ (Fin 1) (Fin p) |>.trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin p)))) _ _
    fun I => (congrArg g (extendIndex_inl_inr I)).symm

lemma not_dvd_sub_of_ne_mod {n e : ℕ} (he : e < p) (hen : e ≤ n) (hne : e ≠ n % p) : ¬ p ∣ n - e := by
  rintro ⟨k, hk⟩
  apply hne
  have h : n = e + p * k := by omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

lemma coeff_sum_monomialSeries_mul_pow (z : σ → A) (c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A) (n : ℕ) :
    coeff n (∑ I, monomialSeries z I * c I ^ p) = ∑ I₁ : σ → Fin p,
      evalMonomial z I₁ * coeff (n / p) (c (extendIndex I₁ ⟨n % p, Nat.mod_lt _ hp.out.pos⟩)) ^ p := by
  rw [map_sum, sum_extendIndex]
  refine Finset.sum_congr rfl fun I₁ _ => ?_
  rw [Finset.sum_eq_single (⟨n % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)]
  · simp only [monomialSeries, extendIndex, Sum.elim_inl, Sum.elim_inr]
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.mod_le n p), coeff_pow_char, if_pos]
    · have h2 : n - n % p = p * (n / p) := by have := Nat.div_add_mod n p; omega
      rw [h2, Nat.mul_div_cancel_left _ hp.out.pos]
    · exact ⟨n / p, by have := Nat.div_add_mod n p; omega⟩
  · intro e _ hne
    simp only [monomialSeries, extendIndex, Sum.elim_inl, Sum.elim_inr]
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_pow_char, if_neg (not_dvd_sub_of_ne_mod e.2 hle (fun h => hne (Fin.ext h))), mul_zero]
    · rw [mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
end

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
  {σ : Type} [Fintype σ] [DecidableEq σ]

lemma hasBoundedCoeffs_monomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomialSeries z I) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) _)

lemma hasBoundedCoeffs_sum_monomialSeries_mul_pow (z : σ → A) (c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A) (hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ I, monomialSeries z I * c I ^ p) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_monomialSeries z I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hc I) p)

theorem supNorm_pow_le_supNorm_sum_monomialSeries (z : σ → A) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A)
    (hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I)) (J : σ ⊕ Fin 1 → Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c J) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ I, monomialSeries z I * c I ^ p) := by
  have hT := hasBoundedCoeffs_sum_monomialSeries_mul_pow z c hc
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hc J)]
  apply supNorm_le_of_norm_coeff_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  intro n
  rw [coeff_pow_char]
  split_ifs with hd
  · set N' := p * (n / p) + (J (Sum.inr 0) : ℕ) with hN'
    have hN1 : N' / p = n / p := by
      rw [hN', Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (J (Sum.inr 0)).2, add_zero]
    have hN2 : N' % p = J (Sum.inr 0) := by
      rw [hN', Nat.mul_add_mod, Nat.mod_eq_of_lt (J (Sum.inr 0)).2]
    have h1 := _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.norm_coeff_le_supNorm hT N'
    rw [coeff_sum_monomialSeries_mul_pow] at h1
    have h2 := (hz.2 (fun I₁ => coeff (N' / p) (c (extendIndex I₁ ⟨N' % p, Nat.mod_lt _ hp.out.pos⟩)))
      (fun i => J (Sum.inl i))).1
    have hfin : (⟨N' % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) = J (Sum.inr 0) := Fin.ext hN2
    simp only [evalMonomial] at h1
    rw [hfin, extendIndex_inl_inr, hN1] at h2
    rw [norm_pow]
    refine h2.trans ?_
    rw [hfin] at h1
    simpa [hN1] using h1
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]

theorem exists_eq_sum_monomialSeries_mul_pow (z : σ → A) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (h : PowerSeries A) (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    ∃ c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A, (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I)) ∧ h = ∑ I, monomialSeries z I * c I ^ p := by
  choose a ha using fun n => hz.1 (coeff n h)
  have hb : ∀ n I, ‖a n I‖ ≤ max 1 (Desingularization.NonarchimedeanAnalysis.supNorm h) := by
    intro n I
    by_cases h1 : ‖a n I‖ ≤ 1
    · exact le_max_of_le_left h1
    push_neg at h1
    have h2 := (hz.2 (a n) I).1
    rw [← ha n] at h2
    exact le_max_of_le_right ((le_self_pow₀ h1.le hp.out.ne_zero).trans (h2.trans (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.norm_coeff_le_supNorm hh n)))
  refine ⟨fun I => PowerSeries.mk fun m => a (p * m + (I (Sum.inr 0) : ℕ)) (fun i => I (Sum.inl i)),
    fun I => _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.hasBoundedCoeffs_of_norm_coeff_le fun m => by rw [coeff_mk]; exact hb _ _, ?_⟩
  ext n
  rw [coeff_sum_monomialSeries_mul_pow, ha n]
  refine Finset.sum_congr rfl fun I₁ _ => ?_
  simp only [coeff_mk, extendIndex, Sum.elim_inl, Sum.elim_inr, evalMonomial, Nat.div_add_mod]
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end MonomialSeriesExpansion

section SeriesTwist

open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries

section
variable {A : Type u} [CommRing A] (φ : A →+* PowerSeries A)

noncomputable def twist (f : PowerSeries A) : PowerSeries A :=
  mk fun n => ∑ i ∈ Finset.range (n + 1), coeff (n - i) (φ (coeff i f))

lemma coeff_twist (f : PowerSeries A) (n : ℕ) :
    coeff n (twist φ f) = ∑ i ∈ Finset.range (n + 1), coeff (n - i) (φ (coeff i f)) := by
  rw [twist, coeff_mk]

lemma coeff_twist_congr {f g : PowerSeries A} {n : ℕ} (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (twist φ f) = coeff n (twist φ g) := by
  rw [coeff_twist, coeff_twist]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

lemma twist_add (f g : PowerSeries A) : twist φ (f + g) = twist φ f + twist φ g := by
  ext n; simp only [coeff_twist, map_add, ← Finset.sum_add_distrib]

lemma coeff_twist_eq_coeff_eval₂_trunc {f : PowerSeries A} {n N : ℕ} (hn : n < N) :
    coeff n (twist φ f) = coeff n ((trunc N f).eval₂ φ X) := by
  rw [eval₂_trunc_eq_sum_range, map_sum, coeff_twist]
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := Finset.range_subset_range.2 hn
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_mul_X_pow', if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  · intro i _ hi
    rw [coeff_mul_X_pow', if_neg]
    simp only [Finset.mem_range, not_lt] at hi
    omega

lemma twist_coe (P : Polynomial A) : twist φ (P : PowerSeries A) = P.eval₂ φ X := by
  ext n
  rw [coeff_twist_eq_coeff_eval₂_trunc φ (Nat.lt_succ_self _ |>.trans_le (le_max_left (n + 1) (P.natDegree + 1))),
    trunc_coe_eq_self]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

lemma coeff_eval₂_eq_coeff_eval₂_trunc (P : Polynomial A) {n N : ℕ} (hn : n < N) :
    coeff n (P.eval₂ φ X) = coeff n ((trunc N (P : PowerSeries A)).eval₂ φ X) := by
  rw [← coeff_twist_eq_coeff_eval₂_trunc φ hn, twist_coe]

lemma twist_mul (f g : PowerSeries A) : twist φ (f * g) = twist φ f * twist φ g := by
  ext n
  have hN : n < n + 1 := Nat.lt_succ_self n
  rw [coeff_twist_eq_coeff_eval₂_trunc φ hN, ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← coeff_eval₂_eq_coeff_eval₂_trunc φ _ hN,
    Polynomial.eval₂_mul, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have h1 : x.1 < n + 1 := by omega
  have h2 : x.2 < n + 1 := by omega
  rw [coeff_twist_eq_coeff_eval₂_trunc φ h1, coeff_twist_eq_coeff_eval₂_trunc φ h2]

lemma twist_C_mul_X_pow (a : A) (e : ℕ) : twist φ (C a * X ^ e) = φ a * X ^ e := by
  ext n
  rw [coeff_twist, coeff_mul_X_pow']
  simp only [coeff_C_mul_X_pow]
  split_ifs with he
  · rw [Finset.sum_eq_single e]
    · simp
    · intro i _ hie; simp [hie]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le he)) h
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ e := by
      intro h; subst h; exact he (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    simp [this]

lemma twist_C (a : A) : twist φ (C a) = φ a := by simpa using twist_C_mul_X_pow φ a 0

noncomputable def twistRingHom : PowerSeries A →+* PowerSeries A where
  toFun := twist φ
  map_one' := by simpa using twist_C φ 1
  map_mul' := twist_mul φ
  map_zero' := by simpa using twist_C φ 0
  map_add' := twist_add φ

lemma twistRingHom_apply (f : PowerSeries A) : twistRingHom φ f = twist φ f := rfl

lemma twistRingHom_X : twistRingHom φ X = X := by
  have := twist_C_mul_X_pow φ 1 1
  rw [twistRingHom_apply]
  simpa using this

end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end SeriesTwist

section TwistRescaling

open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries

section
variable {A : Type u} [CommRing A] (ψ : A →+* PowerSeries A)

noncomputable def rescaleComp (s : A) : A →+* PowerSeries A := (rescale s).comp ψ

lemma coeff_rescaleComp (s a : A) (n : ℕ) : coeff n (rescaleComp ψ s a) = s ^ n * coeff n (ψ a) :=
  coeff_rescale _ _ _

variable (hconst : ∀ x, coeff 0 (ψ x) = x)
  (hiter : ∀ x l m, coeff l (ψ (coeff m (ψ x))) = ((l + m).choose l : A) * coeff (l + m) (ψ x))
include hconst hiter

lemma twist_rescaleComp_of_add_eq_zero {s t : A} (hs : ψ s = C s) (hst : s + t = 0) (a : A) :
    twist (rescaleComp ψ t) (rescaleComp ψ s a) = C a := by
  ext n
  rw [coeff_twist, coeff_C]
  have e1 : ∀ i ∈ Finset.range (n + 1), coeff (n - i) (rescaleComp ψ t (coeff i (rescaleComp ψ s a))) =
      coeff n (ψ a) * (s ^ i * t ^ (n - i) * (n.choose i : A)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [coeff_rescaleComp, coeff_rescaleComp, map_mul, map_pow, hs, ← map_pow, coeff_C_mul, hiter,
      Nat.sub_add_cancel hin, Nat.choose_symm hin]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← add_pow, hst]
  split_ifs with hn
  · subst hn; simp [hconst]
  · rw [zero_pow hn, mul_zero]

lemma twist_twist_of_add_eq_zero {s t : A} (hs : ψ s = C s) (hst : s + t = 0) (f : PowerSeries A) :
    twist (rescaleComp ψ t) (twist (rescaleComp ψ s) f) = f := by
  have hpoly : ∀ P : Polynomial A, twist (rescaleComp ψ t) (twist (rescaleComp ψ s) (P : PowerSeries A)) = P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [Polynomial.coe_add, ← twistRingHom_apply, ← twistRingHom_apply, map_add, map_add, twistRingHom_apply, twistRingHom_apply,
        twistRingHom_apply, twistRingHom_apply, hP, hQ]
    | monomial n a =>
      rw [Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, twist_C_mul_X_pow, ← twistRingHom_apply, map_mul, map_pow,
        twistRingHom_X, twistRingHom_apply, twist_rescaleComp_of_add_eq_zero ψ hconst hiter hs hst]
  ext n
  have h1 : ∀ i ≤ n, coeff i f = coeff i ((trunc (n + 1) f : Polynomial A) : PowerSeries A) :=
    fun i hi => (coeff_coe_trunc_of_lt (Nat.lt_succ_of_le hi)).symm
  rw [coeff_twist_congr _ (fun i hi => coeff_twist_congr _ (fun j hj => h1 j (hj.trans hi))), hpoly, ← h1 n le_rfl]
end

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A]

lemma hasBoundedCoeffs_twist_and_supNorm_le (φ : A →+* PowerSeries A) (hφ : ∀ a l, ‖coeff l (φ a)‖ ≤ ‖a‖) {f : PowerSeries A}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (twist φ f) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (twist φ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have h : ∀ n, ‖coeff n (twist φ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := fun n => by
    rw [coeff_twist]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      fun i _ => (hφ _ _).trans (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.norm_coeff_le_supNorm hf i)
  exact ⟨_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.hasBoundedCoeffs_of_norm_coeff_le h, supNorm_le_of_norm_coeff_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) h⟩

lemma norm_coeff_rescaleComp_le (ψ : A →+* PowerSeries A) (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖) {s : A} (hs1 : ‖s‖ ≤ 1)
    (a : A) (l : ℕ) : ‖coeff l (rescaleComp ψ s a)‖ ≤ ‖a‖ := by
  rw [coeff_rescaleComp, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs1)).trans (hle a l)
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end TwistRescaling

section BoundedPowerSeriesRingHom

open scoped NNReal
open MvPowerSeries (map map_C map_X)

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries (coeff C X)

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {N₀ N : Subfield Q} (Z : BoundedSeriesField N₀ N)
  {A : Type u} [NormedField A] [IsUltrametricDist A] (ι : A →+* N₀) (hι : ∀ x, ‖ι x‖ = ‖x‖)

noncomputable def boundedPowerSeriesRingHom : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A →+* Q where
  toFun f := Z.ζ ⟨map ι f.1, hasBoundedCoeffs_map ι hι f.2⟩
  map_one' := by
    have := Z.cst 1 ⟨map ι (1 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).1, hasBoundedCoeffs_map ι hι (1 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).2⟩ (by
      show map ι (1 : PowerSeries A) = _; rw [map_one]; rfl)
    simpa using this
  map_mul' f g := Z.mul _ _ _ (by show map ι (f.1 * g.1) = _; rw [map_mul])
  map_zero' := by
    have := Z.cst 0 ⟨map ι (0 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).1, hasBoundedCoeffs_map ι hι (0 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).2⟩ (by
      show map ι (0 : PowerSeries A) = _; rw [map_zero, map_zero])
    simpa using this
  map_add' f g := Z.add _ _ _ (by show map ι (f.1 + g.1) = _; rw [map_add])

lemma boundedPowerSeriesRingHom_apply (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : boundedPowerSeriesRingHom Z ι hι f = Z.ζ ⟨map ι f.1, hasBoundedCoeffs_map ι hι f.2⟩ := rfl

lemma norm_boundedPowerSeriesRingHom (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : ‖boundedPowerSeriesRingHom Z ι hι f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A) :=
  (Z.iso _).trans (supNorm_map ι hι _)

lemma boundedPowerSeriesRingHom_boundedConst (a : A) : boundedPowerSeriesRingHom Z ι hι (boundedConst A a) = ι a := Z.cst (ι a) _ (map_C ι a)

noncomputable def boundedX (A : Type u) [NormedField A] [IsUltrametricDist A] : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A := ⟨X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩

lemma boundedPowerSeriesRingHom_boundedX : boundedPowerSeriesRingHom Z ι hι (boundedX A) = Z.ζ ⟨X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩ := by
  rw [boundedPowerSeriesRingHom_apply]; congr 1; exact Subtype.ext (map_X ι ())

lemma boundedPowerSeriesRingHom_mem (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : boundedPowerSeriesRingHom Z ι hι f ∈ N := Z.mem _

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def boundedMonomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A :=
  boundedConst A (evalMonomial z fun i => I (Sum.inl i)) * boundedX A ^ (I (Sum.inr 0) : ℕ)

lemma coe_boundedMonomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : (boundedMonomialSeries z I : PowerSeries A) = monomialSeries z I := rfl

lemma supNorm_boundedX : Desingularization.NonarchimedeanAnalysis.supNorm ((boundedX A : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X _

variable [CharP A p]

theorem isOrthonormalPBasis_boundedPowerSeriesRingHom [CompleteSpace Q] [CharP Q p] (z : σ → A) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (θ : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A →+* _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) (hθ : ∀ f, Desingularization.NonarchimedeanAnalysis.supNorm (θ f : PowerSeries A) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A))
    (hθs : Function.Surjective θ) (F : Subfield Q) (hFc : IsClosed (F : Set Q))
    (hRF : ∀ f, boundedPowerSeriesRingHom Z ι hι f ∈ F)
    (hFd : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ f g, ‖x - boundedPowerSeriesRingHom Z ι hι f / boundedPowerSeriesRingHom Z ι hι g‖ < ε)
    (w : σ ⊕ Fin 1 → F) (hwl : ∀ i, (w (Sum.inl i) : Q) = boundedPowerSeriesRingHom Z ι hι (θ (boundedConst A (z i))))
    (hwr : ∀ a, (w (Sum.inr a) : Q) = boundedPowerSeriesRingHom Z ι hι (θ (boundedX A))) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  set ρ := boundedPowerSeriesRingHom Z ι hι
  have hmon : ∀ I : σ ⊕ Fin 1 → Fin p, evalMonomialField (fun m => (w m : Q)) I = ρ (θ (boundedMonomialSeries z I)) := by
    intro I
    rw [evalMonomialField, Fintype.prod_sum_type, Fin.prod_univ_one]
    simp only [hwl, hwr, boundedMonomialSeries, evalMonomial, map_mul, map_pow, map_prod]
  have hsub : ∀ f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A, ((f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).subtype f := fun _ => rfl
  apply isOrthonormalPBasis_of_dense_subring ρ.range F hFc (by rintro _ ⟨f, rfl⟩; exact hRF f)
    (fun x hx ε hε => by
      obtain ⟨f, g, h⟩ := hFd x hx ε hε
      exact ⟨ρ f, ⟨f, rfl⟩, ρ g, ⟨g, rfl⟩, h⟩) w
  · intro m
    rcases m with i | a
    · show ‖(w (Sum.inl i) : Q)‖ ≤ 1
      rw [hwl, norm_boundedPowerSeriesRingHom, hθ, boundedConst]
      show Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.C (z i) : MvPowerSeries Unit A) ≤ 1
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
      exact (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i
    · show ‖(w (Sum.inr a) : Q)‖ ≤ 1
      rw [hwr, norm_boundedPowerSeriesRingHom, hθ, supNorm_boundedX]
  · rintro _ ⟨f, rfl⟩
    obtain ⟨f0, rfl⟩ := hθs f
    obtain ⟨c, hc, hf0⟩ := exists_eq_sum_monomialSeries_mul_pow z hz f0.1 f0.2
    refine ⟨fun I => ρ (θ ⟨c I, by exact hc I⟩), fun I => ⟨_, rfl⟩, ?_⟩
    have e1 : f0 = ∑ I, boundedMonomialSeries z I * (⟨c I, by exact hc I⟩ : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) ^ p := by
      apply Subtype.ext
      show (f0 : PowerSeries A) = (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).subtype _
      rw [map_sum]
      simpa [map_mul, map_pow, coe_boundedMonomialSeries] using hf0
    rw [e1]
    simp only [map_sum, map_mul, map_pow, hmon]
  · intro c hc J
    choose g hg using hc
    choose g0 hg0 using fun I => hθs (g I)
    have e1 : ∑ I, evalMonomialField (fun m => (w m : Q)) I * c I ^ p = ρ (θ (∑ I, boundedMonomialSeries z I * g0 I ^ p)) := by
      simp only [map_sum, map_mul, map_pow, hmon, hg0, hg]
    rw [e1, norm_boundedPowerSeriesRingHom, hθ, ← hg J, norm_boundedPowerSeriesRingHom, ← hg0 J, hθ]
    have e2 : ((∑ I, boundedMonomialSeries z I * g0 I ^ p : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = ∑ I, monomialSeries z I * (g0 I : PowerSeries A) ^ p := by
      rw [hsub, map_sum]; simp [map_mul, map_pow, coe_boundedMonomialSeries]
    rw [e2]
    exact supNorm_pow_le_supNorm_sum_monomialSeries z hz (fun I => (g0 I : PowerSeries A)) (fun I => (g0 I).2) J
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end BoundedPowerSeriesRingHom

section BoundedTwist

open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries (coeff C X)

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A] (ψ : A →+* PowerSeries A)
  (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖)

noncomputable def boundedTwistRingHom (s : A) (hs1 : ‖s‖ ≤ 1) : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A →+* _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A :=
  ((twistRingHom (rescaleComp ψ s)).comp (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).subtype).codRestrict (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A)
    (fun f => (hasBoundedCoeffs_twist_and_supNorm_le (rescaleComp ψ s) (norm_coeff_rescaleComp_le ψ hle hs1) f.2).1)

lemma coe_boundedTwistRingHom (s : A) (hs1 : ‖s‖ ≤ 1) (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) :
    ((boundedTwistRingHom ψ hle s hs1 f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = twist (rescaleComp ψ s) f := rfl

lemma supNorm_boundedTwistRingHom_le (s : A) (hs1 : ‖s‖ ≤ 1) (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((boundedTwistRingHom ψ hle s hs1 f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A) :=
  (hasBoundedCoeffs_twist_and_supNorm_le (rescaleComp ψ s) (norm_coeff_rescaleComp_le ψ hle hs1) f.2).2

lemma boundedTwistRingHom_boundedConst (s : A) (hs1 : ‖s‖ ≤ 1) (a : A) :
    ((boundedTwistRingHom ψ hle s hs1 (boundedConst A a) : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = rescaleComp ψ s a := by
  rw [coe_boundedTwistRingHom]
  exact twist_C _ a

lemma boundedTwistRingHom_boundedX (s : A) (hs1 : ‖s‖ ≤ 1) : boundedTwistRingHom ψ hle s hs1 (boundedX A) = boundedX A :=
  Subtype.ext (twistRingHom_X (rescaleComp ψ s))

variable (hconst : ∀ x, coeff 0 (ψ x) = x)
  (hiter : ∀ x l m, coeff l (ψ (coeff m (ψ x))) = ((l + m).choose l : A) * coeff (l + m) (ψ x))
include hconst hiter

lemma boundedTwistRingHom_boundedTwistRingHom_of_add_eq_zero {s t : A} (hs1 : ‖s‖ ≤ 1) (ht1 : ‖t‖ ≤ 1) (hs : ψ s = C s) (hst : s + t = 0)
    (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : boundedTwistRingHom ψ hle t ht1 (boundedTwistRingHom ψ hle s hs1 f) = f :=
  Subtype.ext (twist_twist_of_add_eq_zero ψ hconst hiter hs hst f)

theorem supNorm_boundedTwistRingHom_neg_one_and_surjective :
    (∀ f, Desingularization.NonarchimedeanAnalysis.supNorm ((boundedTwistRingHom ψ hle (-1) (by simp) f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A)) ∧
    Function.Surjective (boundedTwistRingHom ψ hle (-1) (by simp)) := by
  have hm : ψ (-1) = C (-1) := by rw [map_neg, map_one, map_neg, map_one]
  have h1 : ψ 1 = C 1 := by rw [map_one, map_one]
  have inv1 : ∀ f, boundedTwistRingHom ψ hle 1 (by simp) (boundedTwistRingHom ψ hle (-1) (by simp) f) = f :=
    boundedTwistRingHom_boundedTwistRingHom_of_add_eq_zero ψ hle hconst hiter (by simp) (by simp) hm (by ring)
  have inv2 : ∀ f, boundedTwistRingHom ψ hle (-1) (by simp) (boundedTwistRingHom ψ hle 1 (by simp) f) = f :=
    boundedTwistRingHom_boundedTwistRingHom_of_add_eq_zero ψ hle hconst hiter (by simp) (by simp) h1 (by ring)
  refine ⟨fun f => le_antisymm (supNorm_boundedTwistRingHom_le ψ hle _ _ f) ?_, fun f => ⟨_, inv2 f⟩⟩
  conv_lhs => rw [← inv1 f]
  exact supNorm_boundedTwistRingHom_le ψ hle _ _ _
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {R : Type u} [CommRing R] (ρ : R →+* Q)

def topologicalClosureSubfieldRange : Subfield Q := (Subfield.closure (Set.range ρ)).topologicalClosure

lemma isClosed_topologicalClosureSubfieldRange : IsClosed (topologicalClosureSubfieldRange ρ : Set Q) := Subfield.isClosed_topologicalClosure _

lemma mem_topologicalClosureSubfieldRange (f : R) : ρ f ∈ topologicalClosureSubfieldRange ρ :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨f, rfl⟩)

lemma exists_norm_sub_div_lt_of_mem (x : Q) (hx : x ∈ topologicalClosureSubfieldRange ρ) (ε : ℝ) (hε : 0 < ε) : ∃ f g, ‖x - ρ f / ρ g‖ < ε := by
  have hx' : x ∈ closure (Subfield.closure (Set.range ρ) : Set Q) := hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ε hε
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  have hR : Subring.closure (Set.range ρ) = ρ.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hR] at ha hb
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  exact ⟨f, g, by rw [← dist_eq_norm]; exact hxy⟩

lemma topologicalClosureSubfieldRange_le (N : Subfield Q) (hN : IsClosed (N : Set Q)) (h : ∀ f, ρ f ∈ N) : topologicalClosureSubfieldRange ρ ≤ N := by
  intro x hx
  have hx' : x ∈ closure (Subfield.closure (Set.range ρ) : Set Q) := hx
  refine closure_minimal (fun y hy => ?_) hN hx'
  exact (Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact h f)) hy
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField

end BoundedTwist
