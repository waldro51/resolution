module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
public import Mathlib.Algebra.MvPolynomial.Division
public import Desingularization.RegularLocalRing.RegularLocalRingIsDomain

@[expose] public section

section WeaklyRegularSequence

open IsLocalRing MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.WeaklyRegularSequence

variable {A : Type*} [CommRing A]

def IsWeaklyRegularSequence {n : ℕ} (x : Fin n → A) : Prop :=
  ∀ k : Fin n, ∀ y : A, x k * y ∈ Ideal.span (x '' {i | i < k}) →
    y ∈ Ideal.span (x '' {i | i < k})

theorem exists_isHomogeneous_mem_map_C_eval_eq {n : ℕ} (x : Fin n → A) (I : Ideal A) (ν : ℕ) (r : A)
    (hr : r ∈ I * Ideal.span (Set.range x) ^ ν) :
    ∃ G : MvPolynomial (Fin n) A, G.IsHomogeneous ν ∧ G ∈ Ideal.map C I ∧ eval x G = r := by
  induction ν generalizing r with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top] at hr
    exact ⟨C r, isHomogeneous_C _ _, Ideal.mem_map_of_mem _ hr, by simp⟩
  | succ ν ih =>
    rw [pow_succ, ← mul_assoc] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro y hy z hz
      obtain ⟨G, hG, hGI, rfl⟩ := ih y hy
      rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c, rfl⟩ := hz
      refine ⟨G * (∑ i, C (c i) * X i), ?_, Ideal.mul_mem_right _ _ hGI, by simp [Finset.mul_sum]⟩
      have h1 : (∑ i, C (c i) * X i : MvPolynomial (Fin n) A).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun i _ => by
          simpa using (isHomogeneous_C (Fin n) (c i)).mul (isHomogeneous_X A i)
      exact hG.mul h1
    · rintro y z ⟨F, hF, hFI, rfl⟩ ⟨G, hG, hGI, rfl⟩
      exact ⟨F + G, hF.add hG, add_mem hFI hGI, by simp⟩

theorem isWeaklyRegularSequence_comp_castSucc {n : ℕ} {x : Fin (n + 1) → A} (hx : IsWeaklyRegularSequence x) : IsWeaklyRegularSequence (x ∘ Fin.castSucc) := by
  intro k y hy
  have hset : (x ∘ Fin.castSucc) '' {i | i < k} = x '' {i | i < Fin.castSucc k} := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.2 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hne : i ≠ Fin.last n := ne_of_lt (lt_trans hi (Fin.castSucc_lt_last k))
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨j, Fin.castSucc_lt_castSucc_iff.1 hi, rfl⟩
  rw [hset] at hy ⊢
  exact hx (Fin.castSucc k) y hy

theorem image_lt_last_eq_range_castSucc {n : ℕ} (x : Fin (n + 1) → A) :
    x '' {i | i < Fin.last n} = Set.range (x ∘ Fin.castSucc) := by
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.castSucc j, Fin.castSucc_lt_last j, rfl⟩

theorem eval_mem_span_pow_of_isHomogeneous {n : ℕ} (x : Fin n → A) (ν : ℕ) (G : MvPolynomial (Fin n) A)
    (hG : G.IsHomogeneous ν) : eval x G ∈ Ideal.span (Set.range x) ^ ν := by
  have h := eval_mem_mul_span_pow_of_isHomogeneous x ⊤ ν G hG (fun _ => Submodule.mem_top)
  rwa [Ideal.top_mul] at h

theorem rename_castSucc_mem_map_C {n : ℕ} (J I : Ideal A) (hJI : J ≤ I) (p : MvPolynomial (Fin n) A)
    (hp : p ∈ Ideal.map (C : A →+* MvPolynomial (Fin n) A) J) :
    rename (Fin.castSucc : Fin n → Fin (n + 1)) p ∈
      Ideal.map (C : A →+* MvPolynomial (Fin (n + 1)) A) I := by
  have h1 := Ideal.mem_map_of_mem (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom hp
  rw [Ideal.map_map] at h1
  have h2 : (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom.comp
      (C : A →+* MvPolynomial (Fin n) A) = C := by
    ext a
    simp
  rw [h2] at h1
  exact Ideal.map_mono hJI h1

theorem mem_map_C_of_isHomogeneous_of_eval_mem_span_pow_succ : ∀ (n : ℕ) (x : Fin n → A), IsWeaklyRegularSequence x → ∀ (ν : ℕ) (F : MvPolynomial (Fin n) A),
    F.IsHomogeneous ν → eval x F ∈ Ideal.span (Set.range x) ^ (ν + 1) →
      F ∈ Ideal.map (C : A →+* MvPolynomial (Fin n) A) (Ideal.span (Set.range x))
  | 0, x, _, ν, F, _, hev => by
    have hx : Ideal.span (Set.range x) = ⊥ := by simp [Set.range_eq_empty]
    rw [hx] at hev ⊢
    rw [eq_C_of_isEmpty F] at hev ⊢
    have h0 : AddMonoidAlgebra.coeff F 0 = 0 := by simpa [pow_succ] using hev
    simp [h0]
  | n + 1, x, hx, ν, F, hF, hev => by
    classical
    set x' : Fin n → A := x ∘ Fin.castSucc with hx'
    set J := Ideal.span (Set.range x') with hJdef
    set I := Ideal.span (Set.range x) with hIdef
    set a := x (Fin.last n) with hadef
    have IH := mem_map_C_of_isHomogeneous_of_eval_mem_span_pow_succ n x' (isWeaklyRegularSequence_comp_castSucc hx)
    have hreg : ∀ y, a * y ∈ J → y ∈ J := by
      have h := hx (Fin.last n)
      rw [image_lt_last_eq_range_castSucc] at h
      exact h
    have hJI : J ≤ I := Ideal.span_mono (Set.range_comp_subset_range _ _)
    have haI : a ∈ I := Ideal.subset_span ⟨_, rfl⟩
    have colon : ∀ μ y, a * y ∈ J ^ μ → y ∈ J ^ μ := by
      intro μ
      induction μ with
      | zero => intro y _; simp
      | succ μ ih =>
        intro y hy
        have hyμ := ih y (Ideal.pow_le_pow_right (Nat.le_succ μ) hy)
        obtain ⟨P, hP, rfl⟩ := exists_isHomogeneous_eval_eq_of_mem_span_pow x' μ _ hyμ
        have h1 : eval x' (C a * P) ∈ J ^ (μ + 1) := by simpa using hy
        have h2 := IH μ (C a * P) (by simpa using (isHomogeneous_C _ a).mul hP) h1
        rw [mem_map_C_iff] at h2
        have hc : ∀ α, P.coeff α ∈ J := fun α => hreg _ (by simpa [coeff_C_mul] using h2 α)
        have h3 := eval_mem_mul_span_pow_of_isHomogeneous x' J μ P hP hc
        rwa [← pow_succ'] at h3
    induction ν using Nat.strong_induction_on generalizing F with
    | _ ν ihν =>
    rw [pow_succ'] at hev
    obtain ⟨G0, hG0, hG0I, hG0ev⟩ := exists_isHomogeneous_mem_map_C_eval_eq x I ν _ hev
    suffices h : F - G0 ∈ Ideal.map C I by simpa using add_mem h hG0I
    set F' := F - G0 with hF'def
    have hF' : F'.IsHomogeneous ν := hF.sub hG0
    have hF'0 : eval x F' = 0 := by simp [F', hG0ev]
    set s : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) 1 with hsdef
    set R := F'.modMonomial s with hRdef
    set H := F'.divMonomial s with hHdef
    have hsplit : R + X (Fin.last n) * H = F' := modMonomial_add_divMonomial_single F' _
    have hRcoeff : ∀ m, AddMonoidAlgebra.coeff R m ≠ 0 → ¬ s ≤ m ∧ AddMonoidAlgebra.coeff R m = AddMonoidAlgebra.coeff F' m := by
      intro m hm
      by_cases hle : s ≤ m
      · exact absurd (coeff_modMonomial_of_le _ hle) hm
      · exact ⟨hle, coeff_modMonomial_of_not_le _ hle⟩
    have hRv : (R.vars : Set (Fin (n + 1))) ⊆ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
      intro i hi
      rw [Finset.mem_coe, mem_vars_iff_mem_support] at hi
      obtain ⟨m, hm, him⟩ := hi
      have hle := (hRcoeff m (mem_support_iff.1 hm)).1
      have hne : i ≠ Fin.last n := by
        rintro rfl
        apply hle
        rw [hsdef, Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him)
      exact Fin.exists_castSucc_eq.mpr hne
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset_range R _ (Fin.castSucc_injective n) hRv
    have hRh : R.IsHomogeneous ν := fun m hm => by
      have h := hRcoeff m hm
      exact hF' (h.2 ▸ hm)
    have hR'h : R'.IsHomogeneous ν :=
      (IsHomogeneous.rename_isHomogeneous_iff (Fin.castSucc_injective n)).1 (hR' ▸ hRh)
    have hHdeg : ∀ m, AddMonoidAlgebra.coeff H m ≠ 0 → Finsupp.weight 1 m + 1 = ν := by
      intro m hm
      have h := hF' (show AddMonoidAlgebra.coeff F' (s + m) ≠ 0 from hm)
      rw [map_add] at h
      have hs1 : Finsupp.weight 1 s = 1 := by
        simp [hsdef, Finsupp.weight_apply, Finsupp.sum_single_index]
      omega
    have hevR : eval x R = eval x' R' := by rw [← hR', eval_rename]
    have hsum : eval x' R' + a * eval x H = 0 := by
      rw [← hF'0, ← hsplit, map_add, map_mul, eval_X, hevR]
    have hHJ : eval x H ∈ J ^ ν := by
      apply colon
      have h : a * eval x H = - eval x' R' := by linear_combination hsum
      rw [h]
      exact neg_mem (eval_mem_span_pow_of_isHomogeneous x' ν R' hR'h)
    have hH : H ∈ Ideal.map C I := by
      rcases ν with _ | μ
      · have h0 : H = 0 := by
          ext m
          by_contra hm
          have h := hHdeg m hm
          omega
        rw [h0]
        exact zero_mem _
      · have hHh : H.IsHomogeneous μ := fun m hm => by
          have h := hHdeg m hm
          omega
        exact ihν μ (Nat.lt_succ_self μ) H hHh
          (Ideal.pow_right_mono hJI _ hHJ)
    obtain ⟨Q, hQ, hQev⟩ := exists_isHomogeneous_eval_eq_of_mem_span_pow x' ν _ hHJ
    have h3 : eval x' (R' + C a * Q) ∈ J ^ (ν + 1) := by
      have h0 : eval x' (R' + C a * Q) = 0 := by
        rw [map_add, map_mul, eval_C, hQev]
        exact hsum
      rw [h0]
      exact zero_mem _
    have h4 := IH ν (R' + C a * Q) (hR'h.add (by simpa using (isHomogeneous_C _ a).mul hQ)) h3
    have h5 := rename_castSucc_mem_map_C J I hJI _ h4
    have hR : R ∈ Ideal.map C I := by
      have hCa : (C a : MvPolynomial (Fin (n + 1)) A) ∈ Ideal.map C I :=
        Ideal.mem_map_of_mem _ haI
      have hRe : R = rename Fin.castSucc (R' + C a * Q) - C a * rename Fin.castSucc Q := by
        rw [map_add, map_mul, rename_C, hR']
        ring
      rw [hRe]
      exact sub_mem h5 (Ideal.mul_mem_right _ _ hCa)
    rw [← hsplit]
    exact add_mem hR (Ideal.mul_mem_left _ _ hH)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.WeaklyRegularSequence

end WeaklyRegularSequence

section RegularSequenceOfRegularLocal

open IsLocalRing MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.WeaklyRegularSequence

section
variable {S : Type*} [CommRing S] [IsRegularLocalRing S] {d : ℕ} (u : Fin d → S)
  (hu : Ideal.span (Set.range u) = maximalIdeal S) (hdim : ringKrullDim S = d)
include hu

theorem span_image_le_maximalIdeal (s : Finset (Fin d)) : Ideal.span (u '' ↑s) ≤ maximalIdeal S := by
  rw [← hu]
  exact Ideal.span_mono (Set.image_subset_range _ _)

include hdim in
theorem isDomain_quotient_span_image_and_not_mem (s : Finset (Fin d)) :
    IsDomain (S ⧸ Ideal.span (u '' ↑s)) ∧ ∀ k ∉ s, u k ∉ Ideal.span (u '' ↑s) := by
  classical
  set K := Ideal.span (u '' ↑s) with hKdef
  have hKm := span_image_le_maximalIdeal u hu s
  have hne : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hKm
  have := Ideal.Quotient.nontrivial_iff.2 hne
  let _ : IsLocalRing (S ⧸ K) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hsK : K.spanFinrank ≤ s.card := by
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le (s.image u)
    rw [Finset.coe_image] at this
    exact this.trans Finset.card_image_le
  have hdimle : ringKrullDim S ≤ ringKrullDim (S ⧸ K) + K.spanFinrank :=
    ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank K
      (le_trans hKm (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge)
  have hsf : ∀ t : Finset (Fin d), (∀ i ∉ t, u i ∈ K) →
      (maximalIdeal (S ⧸ K)).spanFinrank ≤ t.card := by
    intro t ht
    have hm : maximalIdeal (S ⧸ K) =
        Ideal.span ((t.image (Ideal.Quotient.mk K ∘ u) : Finset _) : Set (S ⧸ K)) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective, ← hu,
        Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hi : i ∈ t
        · apply Ideal.subset_span
          rw [Finset.coe_image]
          exact ⟨i, hi, rfl⟩
        · rw [Ideal.Quotient.eq_zero_iff_mem.2 (ht i hi)]
          exact zero_mem _
      · apply Ideal.span_mono
        intro z hz
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Function.comp_apply] at hz
        obtain ⟨i, -, rfl⟩ := hz
        exact ⟨u i, ⟨i, rfl⟩, rfl⟩
    rw [hm]
    exact (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le _).trans
      Finset.card_image_le
  have hdT : ringKrullDim (S ⧸ K) ≤ (maximalIdeal (S ⧸ K)).spanFinrank :=
    ringKrullDim_le_spanFinrank_maximalIdeal (S ⧸ K)
  set sf := (maximalIdeal (S ⧸ K)).spanFinrank with hsfdef
  obtain ⟨m, hmT⟩ : ∃ m : ℕ, ringKrullDim (S ⧸ K) = ((m : ℕ) : WithBot ℕ∞) := by
    induction h : ringKrullDim (S ⧸ K) using WithBot.recBotCoe with
    | bot =>
      exfalso
      rw [h, hdim, WithBot.bot_add, le_bot_iff] at hdimle
      exact WithBot.natCast_ne_bot d hdimle
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        exfalso
        rw [h] at hdT
        have h2' : (⊤ : ℕ∞) ≤ (sf : ℕ∞) := by exact_mod_cast hdT
        simp at h2'
      | coe m => exact ⟨m, by norm_cast⟩
  rw [hmT, hdim] at hdimle
  rw [hmT] at hdT
  have h1 : d ≤ m + K.spanFinrank := by exact_mod_cast hdimle
  have h2 : m ≤ sf := by exact_mod_cast hdT
  have hcomp : sf ≤ d - s.card := by
    have := hsf sᶜ (fun i hi => Ideal.subset_span ⟨i, by simpa using hi, rfl⟩)
    rwa [Finset.card_compl, Fintype.card_fin] at this
  have hscard : s.card ≤ d := by simpa using Finset.card_le_univ s
  refine ⟨?_, ?_⟩
  · have : IsRegularLocalRing (S ⧸ K) := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _
      (by rw [hmT]; exact_mod_cast (by omega : sf ≤ m))
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (S ⧸ K)
  · intro k hk hkK
    have hkc : k ∈ sᶜ := Finset.mem_compl.2 hk
    have := hsf (sᶜ.erase k) (fun i hi => by
      by_cases hik : i = k
      · exact hik ▸ hkK
      · exact Ideal.subset_span ⟨i, by simpa [hik] using hi, rfl⟩)
    rw [Finset.card_erase_of_mem hkc, Finset.card_compl, Fintype.card_fin] at this
    have : 1 ≤ d - s.card := by
      have := Finset.card_pos.2 ⟨k, hkc⟩
      rw [Finset.card_compl, Fintype.card_fin] at this
      omega
    omega

include hdim in
theorem isWeaklyRegularSequence_of_isRegular : IsWeaklyRegularSequence u := by
  classical
  intro k y hy
  set s : Finset (Fin d) := Finset.univ.filter (· < k)
  have hs : u '' {i | i < k} = u '' ↑s := by
    congr 1
    ext i
    simp [s]
  rw [hs] at hy ⊢
  obtain ⟨hdom, hnot⟩ := isDomain_quotient_span_image_and_not_mem u hu hdim s
  have hk : k ∉ s := by simp [s]
  have h0 : Ideal.Quotient.mk (Ideal.span (u '' ↑s)) (u k) *
      Ideal.Quotient.mk (Ideal.span (u '' ↑s)) y = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hy
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 h) (hnot k hk)
  · exact Ideal.Quotient.eq_zero_iff_mem.1 h

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.WeaklyRegularSequence

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem regularLocalFormCoeffMemMaximalIdeal : RegularLocalFormCoeffMemMaximalIdeal.{u} := by
  intro S _ _ d u hu hdim j G hG hev α
  have hrs := WeaklyRegularSequence.isWeaklyRegularSequence_of_isRegular u hu hdim
  have h := WeaklyRegularSequence.mem_map_C_of_isHomogeneous_of_eval_mem_span_pow_succ d u hrs j G hG (by rw [hu]; exact hev)
  rw [mem_map_C_iff, hu] at h
  exact h α

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end RegularSequenceOfRegularLocal

section RegularLocalizationOfPBasisSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem regularLocalizationOfPBasisSubalgebra {p : ℕ} [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.RegularLocalizationOfPBasisSubalgebra.{u} p := regularLocalizationOfPBasisSubalgebra_of_regularLocalFormCoeff regularLocalFormCoeffMemMaximalIdeal

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

end RegularLocalizationOfPBasisSubalgebra
