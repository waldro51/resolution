module

public import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Data.Multiset.DershowitzManna

@[expose] public section

section LeadingPositionOrder

open MvPowerSeries

namespace Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

def ReplacesBySmaller {α : Type*} [LT α] (S' S : Finset α) : Prop :=
  ∃ a ∈ S, ∀ b ∈ S', (b ∈ S ∧ b ≠ a) ∨ b < a

lemma wellFounded_replacesBySmaller {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    WellFounded (ReplacesBySmaller (α := α)) := by
  classical
  refine Subrelation.wf ?_
    (InvImage.wf (fun S : Finset α => S.val) Multiset.wellFounded_isDershowitzMannaLT)
  intro S' S ⟨a, ha, h⟩
  have haS' : a ∉ S' := fun haS' => by
    rcases h a haS' with h1 | h1
    · exact h1.2 rfl
    · exact lt_irrefl _ h1
  refine ⟨S'.val.filter (· ∈ S), S'.val.filter (· ∉ S), S.val.filter (· ∉ S'), ?_, ?_, ?_, ?_⟩
  · intro hZ
    have : a ∈ S.val.filter (· ∉ S') := by
      rw [Multiset.mem_filter]; exact ⟨ha, haS'⟩
    rw [hZ] at this; simp at this
  · exact (Multiset.filter_add_not _ _).symm
  · show S.val = _
    conv_lhs => rw [← Multiset.filter_add_not (· ∈ S') S.val]
    congr 1
    apply (Multiset.Nodup.ext (Multiset.Nodup.filter _ S.nodup)
      (Multiset.Nodup.filter _ S'.nodup)).2
    intro b; simp only [Multiset.mem_filter, Finset.mem_val]; tauto
  · intro y hy
    rw [Multiset.mem_filter] at hy
    refine ⟨a, ?_, ?_⟩
    · rw [Multiset.mem_filter]; exact ⟨ha, haS'⟩
    · rcases h y hy.1 with h1 | h1
      · exact absurd h1.1 hy.2
      · exact h1

lemma norm_tsum_le_of_forall_norm_le {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] {f : ℕ → E}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) : ‖∑' n, f n‖ ≤ B := by
  by_cases hs : Summable f
  · refine le_of_tendsto' (hs.hasSum.tendsto_sum_nat.norm) fun S => ?_
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => hf i
  · rw [tsum_eq_zero_of_not_summable hs]; simpa using hB

abbrev PositionKey (r s : ℕ) := Lex ((MonomialOrder.degLex (σ := Fin r)).syn × Fin s)

noncomputable def positionKey {r s : ℕ} (π : Fin s × (Fin r →₀ ℕ)) : PositionKey r s :=
  toLex ((MonomialOrder.degLex (σ := Fin r)).toSyn π.2, π.1)

lemma positionKey_injective {r s : ℕ} : Function.Injective (positionKey (r := r) (s := s)) := by
  intro π π' h
  simp only [positionKey, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Prod.ext h.2 h.1

lemma positionKey_add_lt_iff {r s : ℕ} (i j : Fin s) (μ μ' ν : Fin r →₀ ℕ) :
    positionKey (i, μ + ν) < positionKey (j, μ' + ν) ↔ positionKey (i, μ) < positionKey (j, μ') := by
  simp only [positionKey, Prod.Lex.lt_iff, ofLex_toLex, map_add, add_lt_add_iff_right, add_left_inj]

end Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

end LeadingPositionOrder

section RestrictedSubmodule

open MvPowerSeries

namespace Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

variable {E : Type*} [NormedField E] {r s : ℕ}

def coeffAt (x : Fin s → MvPowerSeries (Fin r) E) (π : Fin s × (Fin r →₀ ℕ)) : E := coeff π.2 (x π.1)

def IsLeadingPosition (x : Fin s → MvPowerSeries (Fin r) E) (π : Fin s × (Fin r →₀ ℕ)) : Prop :=
  coeffAt x π ≠ 0 ∧ (∀ ρ, ‖coeffAt x ρ‖ ≤ ‖coeffAt x π‖) ∧ ∀ ρ, ‖coeffAt x ρ‖ = ‖coeffAt x π‖ → positionKey ρ ≤ positionKey π

def AllRestricted (x : Fin s → MvPowerSeries (Fin r) E) : Prop := ∀ i, IsRestricted (x i)

lemma finite_setOf_le_norm_coeffAt {x : Fin s → MvPowerSeries (Fin r) E} (hx : AllRestricted x) {δ : ℝ} (hδ : 0 < δ) :
    {ρ | δ ≤ ‖coeffAt x ρ‖}.Finite := by
  have : {ρ : Fin s × (Fin r →₀ ℕ) | δ ≤ ‖coeffAt x ρ‖} ⊆
      ⋃ i, (fun μ => (i, μ)) '' {μ | δ ≤ ‖coeff μ (x i)‖} := by
    intro ρ hρ; simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨ρ.1, ρ.2, hρ, rfl⟩
  exact (Set.finite_iUnion fun i => (hx i δ hδ).image _).subset this

lemma exists_isLeadingPosition {x : Fin s → MvPowerSeries (Fin r) E} (hx : AllRestricted x) {ρ0} (h0 : coeffAt x ρ0 ≠ 0) :
    ∃ π, IsLeadingPosition x π := by
  classical
  have hδ : 0 < ‖coeffAt x ρ0‖ := norm_pos_iff.2 h0
  set S := (finite_setOf_le_norm_coeffAt hx hδ).toFinset with hSdef
  have hS : S.Nonempty := ⟨ρ0, by simp [S]⟩
  obtain ⟨ρ1, hρ1, hmax⟩ := S.exists_max_image (fun ρ => ‖coeffAt x ρ‖) hS
  set T := S.filter (fun ρ => ‖coeffAt x ρ‖ = ‖coeffAt x ρ1‖) with hTdef
  have hT : T.Nonempty := ⟨ρ1, by simp [T, hρ1]⟩
  obtain ⟨π, hπ, hmaxk⟩ := T.exists_max_image positionKey hT
  simp only [T, Finset.mem_filter] at hπ
  have h1 : ‖coeffAt x ρ0‖ ≤ ‖coeffAt x ρ1‖ := by simpa [S] using hρ1
  have hle : ∀ ρ, ‖coeffAt x ρ‖ ≤ ‖coeffAt x π‖ := by
    intro ρ
    rw [hπ.2]
    by_cases hρ : ρ ∈ S
    · exact hmax ρ hρ
    · have : ‖coeffAt x ρ‖ < ‖coeffAt x ρ0‖ := by simpa [S] using hρ
      linarith
  refine ⟨π, ?_, hle, ?_⟩
  · rw [← norm_pos_iff]; have := hle ρ0; linarith
  · intro ρ hρ
    apply hmaxk
    have hρS : ρ ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; rw [hρ, hπ.2]; exact h1
    simp only [T, Finset.mem_filter]; exact ⟨hρS, hρ.trans hπ.2⟩

lemma isRestricted_C (a : E) : IsRestricted (C (σ := Fin r) a) := by
  intro ε hε
  refine (Set.finite_singleton (0 : Fin r →₀ ℕ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [if_neg h, norm_zero] at hI; linarith

lemma exists_le_of_finite_lt_one (V : Set ℝ) (hV : V.Finite) (h : ∀ v ∈ V, v < 1) :
    ∃ ε : ℝ, 1 / 2 ≤ ε ∧ ε < 1 ∧ ∀ v ∈ V, v ≤ ε := by
  rcases V.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1 / 2, le_rfl, by norm_num, by simp [h0]⟩
  · obtain ⟨a, ha, hmax⟩ := Set.exists_max_image V id hV hne
    exact ⟨max (1 / 2) a, le_max_left _ _, max_lt (by norm_num) (h a ha),
      fun v hv => (hmax v hv).trans (le_max_right _ _)⟩

structure IsRestrictedSubmodule (M : Set (Fin s → MvPowerSeries (Fin r) E)) : Prop where
  restr : ∀ x ∈ M, AllRestricted x
  add : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M
  smul : ∀ c : MvPowerSeries (Fin r) E, IsRestricted c → ∀ x ∈ M, c • x ∈ M

lemma exists_normalized_leading_basis {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M) :
    ∃ (B : Finset (Fin s × (Fin r →₀ ℕ)))
      (g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E) (ε : ℝ),
      1 / 2 ≤ ε ∧ ε < 1 ∧ (∀ β ∈ B, g β ∈ M) ∧ (∀ β ∈ B, coeffAt (g β) β = 1) ∧
      (∀ β ∈ B, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1) ∧ (∀ β ∈ B, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ ≤ ε) ∧
      ∀ x ∈ M, ∀ π, IsLeadingPosition x π → ∃ β ∈ B, ∃ ν, π = (β.1, β.2 + ν) := by
  classical
  let D : Fin s → Set (Fin r →₀ ℕ) := fun i => {μ | ∃ x ∈ M, IsLeadingPosition x (i, μ)}
  let Mn : Fin s → Set (Fin r →₀ ℕ) := fun i => {μ | Minimal (· ∈ D i) μ}
  have hMn : ∀ i, (Mn i).Finite := fun i =>
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  let Bs : Set (Fin s × (Fin r →₀ ℕ)) := ⋃ i, (fun μ => (i, μ)) '' Mn i
  have hBs : Bs.Finite := Set.finite_iUnion fun i => (hMn i).image _
  have hBD : ∀ β ∈ Bs, ∃ x ∈ M, IsLeadingPosition x β := by
    intro β hβ
    simp only [Bs, Set.mem_iUnion, Set.mem_image] at hβ
    obtain ⟨i, μ, hμ, rfl⟩ := hβ
    exact hμ.prop
  choose! G hGMem hGL using hBD
  let g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E :=
    fun β => (C (σ := Fin r) (coeffAt (G β) β)⁻¹) • G β
  have hcf : ∀ β ρ, coeffAt (g β) ρ = (coeffAt (G β) β)⁻¹ * coeffAt (G β) ρ := fun β ρ => by
    simp [g, coeffAt, coeff_C_mul]
  have hgM : ∀ β ∈ Bs, g β ∈ M := fun β hβ => hM.smul _ (isRestricted_C _) _ (hGMem β hβ)
  have hg1 : ∀ β ∈ Bs, coeffAt (g β) β = 1 := fun β hβ => by
    rw [hcf]; exact inv_mul_cancel₀ (hGL β hβ).1
  have hgle : ∀ β ∈ Bs, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1 := fun β hβ ρ => by
    have ha := norm_pos_iff.2 (hGL β hβ).1
    rw [hcf, norm_mul, norm_inv, inv_mul_le_iff₀ ha, mul_one]
    exact (hGL β hβ).2.1 ρ
  have hglt : ∀ β ∈ Bs, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ < 1 := fun β hβ ρ hρ => by
    have ha := norm_pos_iff.2 (hGL β hβ).1
    rw [hcf, norm_mul, norm_inv, inv_mul_lt_iff₀ ha, mul_one]
    refine lt_of_le_of_ne ((hGL β hβ).2.1 ρ) fun heq => ?_
    exact absurd ((hGL β hβ).2.2 ρ heq) (not_le.2 hρ)
  let V : Set ℝ := ⋃ β ∈ Bs, (fun ρ => ‖coeffAt (g β) ρ‖) ''
    {ρ | 1 / 2 ≤ ‖coeffAt (g β) ρ‖ ∧ ‖coeffAt (g β) ρ‖ < 1}
  have hV : V.Finite := by
    refine Set.Finite.biUnion hBs fun β hβ => Set.Finite.image _ ?_
    exact (finite_setOf_le_norm_coeffAt (hM.restr _ (hgM β hβ))
      (by norm_num : (0 : ℝ) < 1 / 2)).subset fun ρ h => h.1
  have hV1 : ∀ w ∈ V, w < 1 := by
    intro w hw
    simp only [V, Set.mem_iUnion, Set.mem_image] at hw
    obtain ⟨β, _, ρ, hρ, rfl⟩ := hw
    exact hρ.2
  obtain ⟨ε, hε1, hε2, hεV⟩ := exists_le_of_finite_lt_one V hV hV1
  refine ⟨hBs.toFinset, g, ε, hε1, hε2, fun β hβ => hgM β (by simpa using hβ),
    fun β hβ => hg1 β (by simpa using hβ), fun β hβ => hgle β (by simpa using hβ), ?_, ?_⟩
  · intro β hβ ρ hρ
    have hβ' : β ∈ Bs := by simpa using hβ
    by_cases h2 : 1 / 2 ≤ ‖coeffAt (g β) ρ‖
    · apply hεV
      simp only [V, Set.mem_iUnion, Set.mem_image]
      exact ⟨β, hβ', ρ, ⟨h2, hglt β hβ' ρ hρ⟩, rfl⟩
    · linarith
  · intro x hx π hπ
    have hD : π.2 ∈ D π.1 := ⟨x, hx, hπ⟩
    obtain ⟨b, hb, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (D π.1)).exists_le_minimal hD
    refine ⟨(π.1, b), ?_, π.2 - b, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Bs, Set.mem_iUnion, Set.mem_image]
      exact ⟨π.1, b, hmin, rfl⟩
    · ext
      · rfl
      · simp [add_tsub_cancel_of_le hb]

end Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

end RestrictedSubmodule

section RestrictedDivision

open MvPowerSeries

namespace Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {r s : ℕ}

noncomputable def keysNormGt (x : Fin s → MvPowerSeries (Fin r) E) (t : ℝ) : Finset (PositionKey r s) := by
  classical
  exact if h : {ρ | t < ‖coeffAt x ρ‖}.Finite then h.toFinset.image positionKey else ∅

lemma mem_keysNormGt_iff {x : Fin s → MvPowerSeries (Fin r) E} (hx : AllRestricted x) {t : ℝ} (ht : 0 < t)
    (k : PositionKey r s) : k ∈ keysNormGt x t ↔ ∃ ρ, t < ‖coeffAt x ρ‖ ∧ positionKey ρ = k := by
  have hfin : {ρ | t < ‖coeffAt x ρ‖}.Finite :=
    (finite_setOf_le_norm_coeffAt hx ht).subset fun ρ (h : t < ‖coeffAt x ρ‖) => show t ≤ _ from le_of_lt h
  simp [keysNormGt, hfin]

lemma norm_sub_le_max (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma coeffAt_sub (x y : Fin s → MvPowerSeries (Fin r) E) (ρ) : coeffAt (x - y) ρ = coeffAt x ρ - coeffAt y ρ := by
  simp [coeffAt]

lemma sub_mem {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M) {x y}
    (hx : x ∈ M) (hy : y ∈ M) : x - y ∈ M := by
  have : (C (σ := Fin r) (-1 : E)) • y = -y := by
    funext i; simp [Pi.smul_apply, smul_eq_mul, map_neg, map_one]
  rw [sub_eq_add_neg, ← this]
  exact hM.add _ hx _ (hM.smul _ (isRestricted_C _) _ hy)

lemma isRestricted_monomial (ν : Fin r →₀ ℕ) (a : E) : IsRestricted (monomial ν a) := by
  intro ε hε
  refine (Set.finite_singleton ν).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_monomial] at hI
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [if_neg h, norm_zero] at hI; linarith

lemma coeffAt_monomial_smul (ν : Fin r →₀ ℕ) (a : E) (y : Fin s → MvPowerSeries (Fin r) E) (ρ) :
    coeffAt (monomial ν a • y) ρ = if ν ≤ ρ.2 then a * coeffAt y (ρ.1, ρ.2 - ν) else 0 := by
  simp only [coeffAt, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul]

section
variable {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M)
  {B : Finset (Fin s × (Fin r →₀ ℕ))} {g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E}
  {ε : ℝ} (hε : 1 / 2 ≤ ε) (hgM : ∀ β ∈ B, g β ∈ M) (hg1 : ∀ β ∈ B, coeffAt (g β) β = 1)
  (hgle : ∀ β ∈ B, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1) (hgε : ∀ β ∈ B, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ ≤ ε)
  (hdiv : ∀ x ∈ M, ∀ π, IsLeadingPosition x π → ∃ β ∈ B, ∃ ν, π = (β.1, β.2 + ν))
include hM hε hgM hg1 hgle hgε hdiv

lemma exists_division_norm_le_mul (N : ℝ) (hN : 0 < N) (x : Fin s → MvPowerSeries (Fin r) E) (hx : x ∈ M)
    (hxN : ∀ ρ, ‖coeffAt x ρ‖ ≤ N) :
    ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E, (∀ β μ, ‖coeff μ (c β)‖ ≤ N) ∧
      (∀ β, {μ | coeff μ (c β) ≠ 0}.Finite) ∧ x - ∑ β ∈ B, c β • g β ∈ M ∧
      ∀ ρ, ‖coeffAt (x - ∑ β ∈ B, c β • g β) ρ‖ ≤ ε * N := by
  classical
  have hεN : 0 < ε * N := mul_pos (by linarith) hN
  suffices H : ∀ S : Finset (PositionKey r s), ∀ x ∈ M, keysNormGt x (ε * N) = S → (∀ ρ, ‖coeffAt x ρ‖ ≤ N) →
      ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E, (∀ β μ, ‖coeff μ (c β)‖ ≤ N) ∧
        (∀ β, {μ | coeff μ (c β) ≠ 0}.Finite) ∧ x - ∑ β ∈ B, c β • g β ∈ M ∧
        ∀ ρ, ‖coeffAt (x - ∑ β ∈ B, c β • g β) ρ‖ ≤ ε * N from H _ x hx rfl hxN
  intro S
  induction S using (wellFounded_replacesBySmaller (α := PositionKey r s)).induction with | h S ih => ?_
  intro x hx hS hxN
  by_cases hsmall : ∀ ρ, ‖coeffAt x ρ‖ ≤ ε * N
  · exact ⟨0, by simp [hN.le], by simp, by simpa using hx, by simpa using hsmall⟩
  push Not at hsmall
  obtain ⟨ρ0, hρ0⟩ := hsmall
  have hx0 : coeffAt x ρ0 ≠ 0 := fun h => by rw [h, norm_zero] at hρ0; linarith
  obtain ⟨π, hπ⟩ := exists_isLeadingPosition (hM.restr x hx) hx0
  obtain ⟨β, hβ, ν, hπβ⟩ := hdiv x hx π hπ
  set a := coeffAt x π with ha
  have haN : ‖a‖ ≤ N := hxN π
  have haε : ε * N < ‖a‖ := lt_of_lt_of_le hρ0 (hπ.2.1 ρ0)
  set m := monomial ν a with hm
  set x' := x - m • g β with hx'
  have hx'M : x' ∈ M := sub_mem hM hx (hM.smul _ (isRestricted_monomial ν a) _ (hgM β hβ))
  have hK1 : ∀ ρ, ‖coeffAt (m • g β) ρ‖ ≤ ‖a‖ := by
    intro ρ
    rw [hm, coeffAt_monomial_smul]
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hgle β hβ _)
    · simp
  have hK2 : ∀ ρ, positionKey π < positionKey ρ → ‖coeffAt (m • g β) ρ‖ ≤ ε * N := by
    intro ρ hρ
    rw [hm, coeffAt_monomial_smul]
    split_ifs with hν
    · have hρe : ρ = (ρ.1, (ρ.2 - ν) + ν) := by simp [tsub_add_cancel_of_le hν]
      rw [hπβ, hρe, positionKey_add_lt_iff] at hρ
      rw [norm_mul]
      calc ‖a‖ * ‖coeffAt (g β) (ρ.1, ρ.2 - ν)‖ ≤ N * ε :=
            mul_le_mul haN (hgε β hβ _ hρ) (norm_nonneg _) hN.le
        _ = ε * N := mul_comm _ _
    · simp [hεN.le]
  have hCoeffAtEqZero : coeffAt x' π = 0 := by
    rw [hx', coeffAt_sub, hm, coeffAt_monomial_smul]
    have hν : ν ≤ π.2 := by rw [hπβ]; exact le_add_self
    rw [if_pos hν]
    have : (π.1, π.2 - ν) = β := by rw [hπβ]; simp
    rw [this, hg1 β hβ, mul_one, ha, sub_self]
  have hx'N : ∀ ρ, ‖coeffAt x' ρ‖ ≤ N := fun ρ => by
    rw [hx', coeffAt_sub]
    exact (norm_sub_le_max _ _).trans (max_le (hxN ρ) ((hK1 ρ).trans haN))
  have hdesc : ReplacesBySmaller (keysNormGt x' (ε * N)) S := by
    rw [← hS]
    refine ⟨positionKey π, (mem_keysNormGt_iff (hM.restr x hx) hεN _).2 ⟨π, haε, rfl⟩, ?_⟩
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := (mem_keysNormGt_iff (hM.restr x' hx'M) hεN _).1 hk
    rcases lt_trichotomy (positionKey ρ) (positionKey π) with h | h | h
    · exact Or.inr h
    · exfalso; rw [positionKey_injective h, hCoeffAtEqZero, norm_zero] at hρ; linarith
    · left
      refine ⟨(mem_keysNormGt_iff (hM.restr x hx) hεN _).2 ⟨ρ, ?_, rfl⟩, ne_of_gt h⟩
      by_contra hle
      push Not at hle
      have : ‖coeffAt x' ρ‖ ≤ ε * N := by
        rw [hx', coeffAt_sub]
        exact (norm_sub_le_max _ _).trans (max_le hle (hK2 ρ h))
      linarith
  obtain ⟨c', hc'N, hc'fin, hc'M, hc'ε⟩ := ih _ hdesc x' hx'M rfl hx'N
  let c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E := fun γ => c' γ + if γ = β then m else 0
  have hsum : ∑ γ ∈ B, c γ • g γ = ∑ γ ∈ B, c' γ • g γ + m • g β := by
    simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      if_pos hβ]
  have heq : x - ∑ γ ∈ B, c γ • g γ = x' - ∑ γ ∈ B, c' γ • g γ := by
    rw [hsum, hx']; abel
  refine ⟨c, ?_, ?_, by rw [heq]; exact hc'M, by rw [heq]; exact hc'ε⟩
  · intro γ μ
    simp only [c, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc'N γ μ) ?_)
    split_ifs
    · rw [hm, coeff_monomial]; split_ifs
      · exact haN
      · simp [hN.le]
    · simp [hN.le]
  · intro γ
    refine ((hc'fin γ).union (Set.finite_singleton ν)).subset fun μ hμ => ?_
    simp only [Set.mem_ofPred_eq, c, map_add] at hμ
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at hno
    apply hμ
    rw [hno.1, zero_add]
    split_ifs
    · rw [hm, coeff_monomial, if_neg hno.2]
    · simp

end

end Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

end RestrictedDivision

section RestrictedSumRepresentation

open MvPowerSeries

namespace Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

variable {E : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {r s : ℕ}

lemma coeff_sum_smul_apply (B : Finset (Fin s × (Fin r →₀ ℕ)))
    (c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E)
    (g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E) (i : Fin s) (μ : Fin r →₀ ℕ) :
    coeff μ ((∑ β ∈ B, c β • g β) i) =
      ∑ β ∈ B, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal μ, coeff q.1 (c β) * coeff q.2 (g β i) := by
  classical
  simp [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, coeff_mul]

section
variable {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M)
  {B : Finset (Fin s × (Fin r →₀ ℕ))} {g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E}
  {ε : ℝ} (hε : 1 / 2 ≤ ε) (hε1 : ε < 1) (hgM : ∀ β ∈ B, g β ∈ M) (hg1 : ∀ β ∈ B, coeffAt (g β) β = 1)
  (hgle : ∀ β ∈ B, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1) (hgε : ∀ β ∈ B, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ ≤ ε)
  (hdiv : ∀ x ∈ M, ∀ π, IsLeadingPosition x π → ∃ β ∈ B, ∃ ν, π = (β.1, β.2 + ν))
include hM hε hε1 hgM hg1 hgle hgε hdiv

lemma exists_restricted_sum_smul_eq_of_norm_coeffAt_le (N : ℝ) (hN : 0 < N) (x : Fin s → MvPowerSeries (Fin r) E) (hx : x ∈ M)
    (hxN : ∀ ρ, ‖coeffAt x ρ‖ ≤ N) :
    ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E, (∀ β, IsRestricted (c β)) ∧
      (∀ β μ, ‖coeff μ (c β)‖ ≤ N) ∧ x = ∑ β ∈ B, c β • g β := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  have step : ∀ (n : ℕ) (y : Fin s → MvPowerSeries (Fin r) E),
      ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E,
      (y ∈ M ∧ ∀ ρ, ‖coeffAt y ρ‖ ≤ N * ε ^ n) → ((∀ β μ, ‖coeff μ (c β)‖ ≤ N * ε ^ n) ∧
        (∀ β, {μ | coeff μ (c β) ≠ 0}.Finite) ∧ y - ∑ β ∈ B, c β • g β ∈ M ∧
        ∀ ρ, ‖coeffAt (y - ∑ β ∈ B, c β • g β) ρ‖ ≤ N * ε ^ (n + 1)) := by
    intro n y
    by_cases h : y ∈ M ∧ ∀ ρ, ‖coeffAt y ρ‖ ≤ N * ε ^ n
    · have hpos : 0 < N * ε ^ n := mul_pos hN (pow_pos (by linarith) n)
      obtain ⟨c, h1, h2, h3, h4⟩ :=
        exists_division_norm_le_mul hM hε hgM hg1 hgle hgε hdiv (N * ε ^ n) hpos y h.1 h.2
      refine ⟨c, fun _ => ⟨h1, h2, h3, fun ρ => (h4 ρ).trans (le_of_eq (by ring))⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose C hC using step
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → Fin s → MvPowerSeries (Fin r) E, seq 0 = x ∧
      ∀ n, seq (n + 1) = seq n - ∑ β ∈ B, C n (seq n) β • g β :=
    ⟨fun n => Nat.rec x (fun n y => y - ∑ β ∈ B, C n y β • g β) n, rfl, fun n => rfl⟩
  have hinv : ∀ n, seq n ∈ M ∧ ∀ ρ, ‖coeffAt (seq n) ρ‖ ≤ N * ε ^ n := by
    intro n
    induction n with
    | zero => rw [hseq0]; exact ⟨hx, fun ρ => by simpa using hxN ρ⟩
    | succ n ih => rw [hseqS]; exact ⟨(hC n _ ih).2.2.1, (hC n _ ih).2.2.2⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ → Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E,
      ∀ n, d n = C n (seq n) := ⟨_, fun n => rfl⟩
  have hd : ∀ n, _ := fun n => hd_def n ▸ hC n (seq n) (hinv n)
  have hgeo : Summable (fun n : ℕ => N * ε ^ n) :=
    (summable_geometric_of_lt_one hε0 hε1).mul_left N
  have hsumm : ∀ β μ, Summable (fun n => coeff μ (d n β)) := fun β μ =>
    Summable.of_norm_bounded hgeo fun n => (hd n).1 β μ
  let c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E := fun β μ => ∑' n, coeff μ (d n β)
  have hc : ∀ β μ, coeff μ (c β) = ∑' n, coeff μ (d n β) := fun β μ => rfl
  have hpow : ∀ n, N * ε ^ n ≤ N := fun n =>
    mul_le_of_le_one_right hN.le (pow_le_one₀ hε0 hε1.le)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro β δ hδ
    obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (div_pos hδ hN) hε1
    have hn0' : N * ε ^ n0 < δ := by rwa [lt_div_iff₀ hN, mul_comm] at hn0
    refine (Set.Finite.biUnion (Set.finite_Iio n0) fun n _ => (hd n).2.1 β).subset ?_
    intro μ hμ
    simp only [Set.mem_ofPred_eq] at hμ
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq, not_exists, not_not] at hno
    have : ‖coeff μ (c β)‖ ≤ N * ε ^ n0 := by
      rw [hc]
      refine norm_tsum_le_of_forall_norm_le (by positivity) fun n => ?_
      by_cases hn : n < n0
      · show ‖coeff μ (d n β)‖ ≤ _
        rw [hno n hn, norm_zero]; positivity
      · exact ((hd n).1 β μ).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1.le (not_lt.1 hn)) hN.le)
    linarith
  · intro β μ
    rw [hc]
    exact norm_tsum_le_of_forall_norm_le hN.le fun n => ((hd n).1 β μ).trans (hpow n)
  · funext i
    ext μ
    rw [coeff_sum_smul_apply]
    set A := Finset.HasAntidiagonal.antidiagonal μ with hA
    have hF : ∀ β (q : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)),
        Summable (fun n => coeff q.1 (d n β) * coeff q.2 (g β i)) :=
      fun β q => (hsumm β q.1).mul_right _
    obtain ⟨t, ht⟩ : ∃ t : ℕ → E, ∀ n, t n = ∑ β ∈ B, ∑ q ∈ A,
        coeff q.1 (d n β) * coeff q.2 (g β i) := ⟨_, fun n => rfl⟩
    have ht' : ∀ n, t n = coeffAt (∑ β ∈ B, d n β • g β) (i, μ) := fun n => by
      rw [ht]; exact (coeff_sum_smul_apply _ _ _ _ _).symm
    have htS : Summable t := by
      have : t = fun n => ∑ β ∈ B, ∑ q ∈ A, coeff q.1 (d n β) * coeff q.2 (g β i) := funext ht
      rw [this]
      exact summable_sum fun β _ => summable_sum fun q _ => hF β q
    have hpart : ∀ K, ∑ n ∈ Finset.range K, t n = coeff μ (x i) - coeffAt (seq K) (i, μ) := by
      intro K
      induction K with
      | zero => simp [coeffAt, hseq0]
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, hseqS, coeffAt_sub, ht', hd_def]
        ring
    have hlim : Filter.Tendsto (fun K => ∑ n ∈ Finset.range K, t n) Filter.atTop
        (nhds (coeff μ (x i))) := by
      simp only [hpart]
      have h0 : Filter.Tendsto (fun K => coeffAt (seq K) (i, μ)) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun K => (hinv K).2 (i, μ)) ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).const_mul N
      simpa using (tendsto_const_nhds (x := coeff μ (x i))).sub h0
    have hS := (htS.hasSum_iff_tendsto_nat.2 hlim).tsum_eq
    have e1 : (∑' n, ∑ β ∈ B, ∑ q ∈ A, coeff q.1 (d n β) * coeff q.2 (g β i)) =
        ∑ β ∈ B, ∑' n, ∑ q ∈ A, coeff q.1 (d n β) * coeff q.2 (g β i) :=
      Summable.tsum_finsetSum fun β _ => summable_sum fun q _ => hF β q
    have e2 : ∀ β, (∑' n, ∑ q ∈ A, coeff q.1 (d n β) * coeff q.2 (g β i)) =
        ∑ q ∈ A, ∑' n, coeff q.1 (d n β) * coeff q.2 (g β i) :=
      fun β => Summable.tsum_finsetSum fun q _ => hF β q
    have htt : (fun n => t n) = fun n => ∑ β ∈ B, ∑ q ∈ A, coeff q.1 (d n β) * coeff q.2 (g β i) :=
      funext ht
    rw [← hS, htt, e1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [e2]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [tsum_mul_right, hc]

end

end Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

end RestrictedSumRepresentation
