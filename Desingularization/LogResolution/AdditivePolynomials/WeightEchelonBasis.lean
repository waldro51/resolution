module

public import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence
public import Mathlib.Data.Finset.Finsupp

@[expose] public section

section MonomialWeight

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.MonomialWeight
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

theorem digits_eq_of_sum_mul_pow_eq (b : ℕ) : ∀ (M : ℕ) (d d' : Fin M → ℕ), (∀ l, d l < b) → (∀ l, d' l < b) →
    ∑ l, d l * b ^ (l : ℕ) = ∑ l, d' l * b ^ (l : ℕ) → d = d'
  | 0, d, d', _, _, _ => funext fun l => l.elim0
  | M + 1, d, d', hd, hd', h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e : ∀ f : Fin (M + 1) → ℕ, ∑ l : Fin M, f l.succ * (b ^ (l : ℕ) * b) =
        b * ∑ l : Fin M, f l.succ * b ^ (l : ℕ) := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, e] at h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0), Nat.mod_eq_of_lt (hd' 0)] using this
    have h1 : ∑ l : Fin M, d l.succ * b ^ (l : ℕ) = ∑ l : Fin M, d' l.succ * b ^ (l : ℕ) := by
      have := congrArg (· / b) h
      rwa [Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hd 0),
        Nat.div_eq_of_lt (hd' 0), zero_add, zero_add] at this
    have := digits_eq_of_sum_mul_pow_eq b M (fun l => d l.succ) (fun l => d' l.succ) (fun l => hd _)
      (fun l => hd' _) h1
    funext l
    exact Fin.cases h0 (fun l => congrFun this l) l

variable {M : ℕ}

theorem monomialWeight_eq_sum (N : ℕ) (α : Fin M →₀ ℕ) : monomialWeight N α = ∑ l, α l * (N + 1) ^ (l : ℕ) :=
  Finsupp.sum_fintype _ _ (by simp)

theorem eq_of_monomialWeight_eq {N : ℕ} {α β : Fin M →₀ ℕ} (hα : α.degree ≤ N) (hβ : β.degree ≤ N)
    (h : monomialWeight N α = monomialWeight N β) : α = β := by
  rw [monomialWeight_eq_sum, monomialWeight_eq_sum] at h
  have := digits_eq_of_sum_mul_pow_eq (N + 1) M α β
    (fun l => Nat.lt_succ_of_le ((Finsupp.le_degree l α).trans hα))
    (fun l => Nat.lt_succ_of_le ((Finsupp.le_degree l β).trans hβ)) h
  exact Finsupp.ext fun l => congrFun this l

theorem degree_le_totalDegree_of_mem_support {κ : Type u} [CommRing κ] {G : MvPolynomial (Fin M) κ} {β : Fin M →₀ ℕ}
    (h : β ∈ G.support) : β.degree ≤ G.totalDegree := le_totalDegree h

end Desingularization.LogResolution.AnalyticFrames.MonomialWeight

end MonomialWeight

section WeightFiltration

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.MonomialWeight
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {κ : Type u} [Field κ]

theorem weightLt_zero (N a : ℕ) : WeightLt N a (0 : MvPolynomial (Fin M) κ) := ⟨by simp, by simp⟩

theorem weightLt_neg {N a : ℕ} {H : MvPolynomial (Fin M) κ} (h : WeightLt N a H) : WeightLt N a (-H) :=
  ⟨by rw [totalDegree_neg]; exact h.1, fun γ hγ => h.2 γ (by simpa using hγ)⟩

theorem totalDegree_C_mul_le (c : κ) (G : MvPolynomial (Fin M) κ) :
    (C c * G).totalDegree ≤ G.totalDegree := by
  rw [← smul_eq_C_mul]
  exact totalDegree_smul_le c G

theorem weightLt_C_mul {N a : ℕ} (c : κ) {G : MvPolynomial (Fin M) κ} (h : WeightLt N a G) : WeightLt N a (C c * G) :=
  ⟨(totalDegree_C_mul_le c G).trans h.1, fun γ hγ => h.2 γ (by
    rw [mem_support_iff, coeff_C_mul] at hγ
    exact mem_support_iff.mpr (right_ne_zero_of_mul hγ))⟩

theorem weightLt_sub_C_coeff_mul (N a : ℕ) (G R : MvPolynomial (Fin M) κ) (β : Fin M →₀ ℕ) (hG : WeightLt N (a + 1) G)
    (hβ : monomialWeight N β = a) (hβd : β.degree ≤ N) (hR : WeightLt N a R) :
    WeightLt N a (G - C (G.coeff β) * (monomial β 1 + R)) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hG.1 ?_), ?_⟩
  · refine (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ hR.1))
    exact (totalDegree_monomial_le β 1).trans hβd
  · intro γ hγ
    rw [mem_support_iff, MvPolynomial.coeff_sub, coeff_C_mul, MvPolynomial.coeff_add, coeff_monomial] at hγ
    by_cases hγβ : β = γ
    · subst hγβ
      by_cases hRβ : R.coeff β = 0
      · simp [hRβ] at hγ
      · have := hR.2 β (mem_support_iff.mpr hRβ)
        omega
    · rw [if_neg hγβ, zero_add] at hγ
      by_cases hRγ : R.coeff γ = 0
      · rw [hRγ, mul_zero, sub_zero] at hγ
        have hs := mem_support_iff.mpr hγ
        have h1 := hG.2 γ hs
        have hd : γ.degree ≤ N := (degree_le_totalDegree_of_mem_support hs).trans hG.1
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact h
        · exact absurd (eq_of_monomialWeight_eq hβd hd (hβ.trans h.symm)) hγβ
      · exact hR.2 γ (mem_support_iff.mpr hRγ)

theorem C_mem (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (c : κ) : C c ∈ Cb := by
  simpa using Cb.algebraMap_mem c

theorem exists_sub_sum_mem_of_weightLt (N : ℕ) (I : Ideal (MvPolynomial (Fin M) κ))
    (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (hI : ∀ G ∈ I, G ∈ Cb) {m : ℕ}
    (α : Fin m → (Fin M →₀ ℕ)) (y : Fin m → MvPolynomial (Fin M) κ) (mem : ∀ i, y i ∈ Cb)
    (lead : ∀ i, WeightLt N (monomialWeight N (α i)) (y i - monomial (α i) 1))
    (piv : ∀ β : Fin M →₀ ℕ, β.degree ≤ N → (∃ G ∈ Cb, WeightLt N (monomialWeight N β) (G - monomial β 1)) →
      (∀ H, WeightLt N (monomialWeight N β) H → monomial β 1 - H ∉ I) → ∃ i, α i = β) :
    ∀ a, ∀ G ∈ Cb, WeightLt N a G → ∃ c : Fin m → κ, (∀ i, a ≤ monomialWeight N (α i) → c i = 0) ∧
      G - ∑ i, C (c i) * y i ∈ I := by
  intro a
  induction a with
  | zero =>
    intro G _ hG
    have : G = 0 := by
      ext γ
      by_contra h
      exact absurd (hG.2 γ (mem_support_iff.mpr (by simpa using h))) (Nat.not_lt_zero _)
    exact ⟨0, fun _ _ => rfl, by simp [this]⟩
  | succ a ih =>
    intro G hGC hG
    by_cases hex : ∃ β ∈ G.support, monomialWeight N β = a
    · obtain ⟨β, hβs, hβ⟩ := hex
      have hβd : β.degree ≤ N := (degree_le_totalDegree_of_mem_support hβs).trans hG.1
      have hc : G.coeff β ≠ 0 := mem_support_iff.mp hβs
      by_cases hp : ∀ H, WeightLt N (monomialWeight N β) H → monomial β 1 - H ∉ I
      · have hw : ∃ G' ∈ Cb, WeightLt N (monomialWeight N β) (G' - monomial β 1) := by
          refine ⟨C (G.coeff β)⁻¹ * G, Cb.mul_mem (C_mem Cb _) hGC, ?_⟩
          have := weightLt_sub_C_coeff_mul N a (C (G.coeff β)⁻¹ * G) 0 β (weightLt_C_mul _ hG) hβ hβd (weightLt_zero N a)
          rw [coeff_C_mul, inv_mul_cancel₀ hc, map_one, one_mul, add_zero] at this
          rwa [hβ]
        obtain ⟨i, rfl⟩ := piv β hβd hw hp
        have hR := lead i
        rw [hβ] at hR
        have hG' := weightLt_sub_C_coeff_mul N a G (y i - monomial (α i) 1) (α i) hG hβ hβd hR
        rw [add_sub_cancel] at hG'
        obtain ⟨c', hc'0, hc'I⟩ := ih _ (Cb.sub_mem hGC (Cb.mul_mem (C_mem Cb _) (mem i))) hG'
        refine ⟨(c' + Pi.single i (G.coeff (α i)) : Fin m → κ), ?_, ?_⟩
        · intro i' hi'
          have hne : i' ≠ i := by
            rintro rfl
            omega
          simp [hne, hc'0 i' (by omega)]
        · have hs : ∑ i', C (((c' + Pi.single i (G.coeff (α i))) : Fin m → κ) i') * y i' =
              ∑ i', C (c' i') * y i' + C (G.coeff (α i)) * y i := by
            simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb
              simp [Pi.single_apply, hb]
            · simp
          rw [hs]
          convert hc'I using 1
          ring
      · push Not at hp
        obtain ⟨H, hH, hHI⟩ := hp
        rw [hβ] at hH
        have hG' := weightLt_sub_C_coeff_mul N a G (-H) β hG hβ hβd (weightLt_neg hH)
        have hmem : G - C (G.coeff β) * (monomial β 1 + -H) ∈ Cb :=
          Cb.sub_mem hGC (Cb.mul_mem (C_mem Cb _) (hI _ (by rwa [← sub_eq_add_neg])))
        obtain ⟨c', hc'0, hc'I⟩ := ih _ hmem hG'
        refine ⟨c', fun i hi => hc'0 i (by omega), ?_⟩
        have : G - ∑ i, C (c' i) * y i = (G - C (G.coeff β) * (monomial β 1 + -H) -
            ∑ i, C (c' i) * y i) + C (G.coeff β) * (monomial β 1 - H) := by ring
        rw [this]
        exact add_mem hc'I (I.mul_mem_left _ hHI)
    · push Not at hex
      have hGa : WeightLt N a G := ⟨hG.1, fun γ hγ =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (hG.2 γ hγ)) (hex γ hγ)⟩
      obtain ⟨c', hc'0, hc'I⟩ := ih G hGC hGa
      exact ⟨c', fun i hi => hc'0 i (by omega), hc'I⟩

end Desingularization.LogResolution.AnalyticFrames.MonomialWeight

end WeightFiltration

section IntegralRelationSpan

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.MonomialWeight
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {κ : Type u} [Field κ]

theorem isIntegral_of_isIntegral_X (Cb : Subalgebra κ (MvPolynomial (Fin M) κ))
    (hint : ∀ a, IsIntegral Cb (X a : MvPolynomial (Fin M) κ)) :
    Algebra.IsIntegral Cb (MvPolynomial (Fin M) κ) := by
  constructor
  intro x
  induction x using MvPolynomial.induction_on with
  | C c =>
    have : (C c : MvPolynomial (Fin M) κ) = algebraMap Cb _ ⟨C c, C_mem Cb c⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  | add f g hf hg => exact hf.add hg
  | mul_X f a hf => exact hf.mul (hint a)

theorem exists_aeval_eq_of_isIntegral_X (Cb : Subalgebra κ (MvPolynomial (Fin M) κ))
    (hint : ∀ a, IsIntegral Cb (X a : MvPolynomial (Fin M) κ)) :
    ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin M) κ), (∀ k, g k ∈ Cb) ∧
      ∀ G ∈ Cb, ∃ Q : MvPolynomial (Fin n) κ, G = aeval g Q := by
  haveI := isIntegral_of_isIntegral_X Cb hint
  haveI : Algebra.FiniteType Cb (MvPolynomial (Fin M) κ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType κ Cb _
  haveI : Module.Finite Cb (MvPolynomial (Fin M) κ) := Algebra.IsIntegral.finite
  have hfg : (⊤ : Subalgebra κ Cb).FG :=
    fg_of_fg_of_fg κ Cb (MvPolynomial (Fin M) κ) (Algebra.FiniteType.out)
      (Module.finite_def.mp inferInstance) Subtype.val_injective
  haveI : Algebra.FiniteType κ Cb := ⟨hfg⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  refine ⟨n, fun k => (f (X k) : MvPolynomial (Fin M) κ), fun k => (f (X k)).2, fun G hG => ?_⟩
  obtain ⟨Q, hQ⟩ := hf ⟨G, hG⟩
  refine ⟨Q, ?_⟩
  have e1 : f = aeval fun k => f (X k) := MvPolynomial.algHom_ext fun k => by simp
  have := congrArg Subtype.val hQ
  simp only at this
  rw [← this]; conv_lhs => rw [e1]
  exact (AlgHom.congr_fun (comp_aeval (φ := Cb.val) (fun k => f (X k))) Q)

theorem aeval_sub_aeval_mem_of_sub_mem (I : Ideal (MvPolynomial (Fin M) κ)) {n : ℕ}
    (g g' : Fin n → MvPolynomial (Fin M) κ)
    (h : ∀ k, g k - g' k ∈ I) (Q : MvPolynomial (Fin n) κ) : aeval g Q - aeval g' Q ∈ I := by
  have e : ∀ f : Fin n → MvPolynomial (Fin M) κ, Ideal.Quotient.mkₐ κ I (aeval f Q) =
      aeval (fun k => Ideal.Quotient.mkₐ κ I (f k)) Q := fun f =>
    AlgHom.congr_fun (comp_aeval (φ := Ideal.Quotient.mkₐ κ I) f) Q
  have hgg : (fun k => Ideal.Quotient.mkₐ κ I (g k)) =
      fun k => Ideal.Quotient.mkₐ κ I (g' k) := by
    funext k; rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]; exact h k
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk κ, e, e, hgg]

theorem exists_relations_span_of_totalDegree_le (I : Ideal (MvPolynomial (Fin M) κ)) {m : ℕ}
    (y : Fin m → MvPolynomial (Fin M) κ) :
    ∃ N₂ : ℕ, ∀ Q : MvPolynomial (Fin m) κ, aeval y Q ∈ I →
      Q ∈ Ideal.span {Q' : MvPolynomial (Fin m) κ | Q'.totalDegree ≤ N₂ ∧ aeval y Q' ∈ I} := by
  let K : Ideal (MvPolynomial (Fin m) κ) := Ideal.comap (aeval y) I
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian K : K.FG)
  refine ⟨s.sup totalDegree, fun Q hQ => ?_⟩
  have hQK : Q ∈ K := Ideal.mem_comap.mpr hQ
  rw [← hs] at hQK
  refine Ideal.span_mono ?_ hQK
  intro q hq
  have : q ∈ K := hs ▸ Ideal.subset_span hq
  exact ⟨Finset.le_sup (f := totalDegree) hq, Ideal.mem_comap.mp this⟩

end Desingularization.LogResolution.AnalyticFrames.MonomialWeight

end IntegralRelationSpan

section WeightEchelonBasis

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.MonomialWeight

theorem existsWeightEchelonBasis : ExistsWeightEchelonBasis.{u} := by
  classical
  intro κ _ M I Cb hI hint N₀
  obtain ⟨n, g, hgC, hgen⟩ := exists_aeval_eq_of_isIntegral_X Cb hint
  set N := max N₀ (Finset.univ.sup fun k => (g k).totalDegree) with hN
  let Piv : (Fin M →₀ ℕ) → Prop := fun β => β.degree ≤ N ∧
    (∃ G ∈ Cb, WeightLt N (monomialWeight N β) (G - monomial β 1)) ∧ ∀ H, WeightLt N (monomialWeight N β) H → monomial β 1 - H ∉ I
  let S : Finset (Fin M →₀ ℕ) := (Finset.univ.finsupp fun _ => Finset.range (N + 1)).filter Piv
  have hS : ∀ β, β ∈ S ↔ Piv β := by
    intro β
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    rw [Finset.mem_finsupp_iff]
    exact ⟨Finset.subset_univ _, fun l _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finsupp.le_degree l β).trans h.1))⟩
  let W := S.image (monomialWeight N)
  let e := W.orderEmbOfFin rfl
  have hα : ∀ i, ∃ β ∈ S, monomialWeight N β = e i := fun i => Finset.mem_image.mp (W.orderEmbOfFin_mem rfl i)
  choose α hαS hαw using hα
  have hpiv : ∀ i, Piv (α i) := fun i => (hS _).mp (hαS i)
  choose y hyC hylead using fun i => (hpiv i).2.1
  obtain ⟨N₂, hrel⟩ := exists_relations_span_of_totalDegree_le I y
  have hpv : ∀ β : Fin M →₀ ℕ, β.degree ≤ N → (∃ G ∈ Cb, WeightLt N (monomialWeight N β) (G - monomial β 1)) →
      (∀ H, WeightLt N (monomialWeight N β) H → monomial β 1 - H ∉ I) → ∃ i, α i = β := by
    intro β hd hw hp
    have hβS : β ∈ S := (hS β).mpr ⟨hd, hw, hp⟩
    have hW : monomialWeight N β ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hβS
    obtain ⟨i, hi⟩ := hW
    exact ⟨i, eq_of_monomialWeight_eq (hpiv i).1 hd ((hαw i).trans hi)⟩
  have hspan := exists_sub_sum_mem_of_weightLt N I Cb hI α y hyC hylead hpv
  refine ⟨⟨N, W.card, α, y, fun i => (hpiv i).1, ?_, hyC, hylead, fun i G hG => (hpiv i).2.2 G hG,
    fun G hG a ha => hspan a G hG ha, ?_, N₂, hrel⟩, le_max_left _ _⟩
  · intro i j hij
    simp only [hαw]
    exact e.strictMono hij
  · intro G hG
    obtain ⟨Q, rfl⟩ := hgen G hG
    have hk : ∀ k, ∃ c : Fin W.card → κ, g k - ∑ i, C (c i) * y i ∈ I := by
      intro k
      have hwl : WeightLt N ((g k).support.sup (monomialWeight N) + 1) (g k) :=
        ⟨(Finset.le_sup (f := fun k => (g k).totalDegree) (Finset.mem_univ k)).trans (le_max_right _ _),
          fun γ hγ => Nat.lt_succ_of_le (Finset.le_sup (f := monomialWeight N) hγ)⟩
      obtain ⟨c, -, hc⟩ := hspan _ (g k) (hgC k) hwl
      exact ⟨c, hc⟩
    choose c hc using hk
    refine ⟨bind₁ (fun k => ∑ i, C (c k i) * X i) Q, ?_⟩
    rw [aeval_bind₁]
    refine aeval_sub_aeval_mem_of_sub_mem I g _ (fun k => ?_) Q
    convert hc k using 2
    simp [map_sum, aeval_X, aeval_C]

end Desingularization.LogResolution.AnalyticFrames

end WeightEchelonBasis
