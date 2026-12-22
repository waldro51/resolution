module

public import Desingularization.LogResolution.AbhyankarInequality.IntegralSeparableSup

@[expose] public section

section DerivativeOneRoots

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.SeparableClosureField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem one_le_multiset_prod (s : Multiset ℝ≥0) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul (h a (by simp)) (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem exists_pow_valuation_eq_of_not_dvd {D E : IntermediateField k Ω} [IsAlgClosed D] (hDE : D ≤ E)
    (h4 : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ D, w (a - c) < w a) (p : ℕ) :
    ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a := by
  intro n hn a ha
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  by_cases ha0 : a = 0
  · exact ⟨0, E.zero_mem, by rw [ha0, map_zero, zero_pow hn0]⟩
  obtain ⟨c, hc, hac⟩ := h4 a ha ha0
  have hwc : w c = w a := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : D) (Nat.pos_of_ne_zero hn0)
  have hb' : (b : Ω) ^ n = c := by have := congrArg Subtype.val hb; simpa using this
  exact ⟨b, hDE b.2, by rw [← map_pow, hb', hwc]⟩

theorem exists_mem_sub_lt_one_of_derivative_eq_one {D E : IntermediateField k Ω} [IsAlgClosed D] (hDE : D ≤ E)
    (h4 : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ D, w (a - c) < w a) :
    ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1 := by
  intro G hG hc θ hθ _
  classical
  have hθ1 : w θ ≤ 1 := valuation_root_le_one_of_monic hG (fun i => (hc i).2) hθ
  have happ : ∀ i, ∃ c : D, ((c : Ω) = G.coeff i ∨ G.coeff i ∉ D) ∧ w (G.coeff i - c) < 1 := by
    intro i
    by_cases hi : G.coeff i ∈ D
    · exact ⟨⟨_, hi⟩, Or.inl rfl, by simp⟩
    · have h0 : G.coeff i ≠ 0 := fun h => hi (h ▸ D.zero_mem)
      obtain ⟨c, hcD, hlt⟩ := h4 _ (hc i).1 h0
      exact ⟨⟨c, hcD⟩, Or.inr hi, lt_of_lt_of_le hlt (hc i).2⟩
  choose c hc1 hc2 using happ
  have hval : ∀ j, G.coeff j ∈ D → (c j : Ω) = G.coeff j :=
    fun j hj => (hc1 j).resolve_right (not_not.2 hj)
  let q : Polynomial D := ∑ i ∈ G.support, monomial i (c i)
  have hq : ∀ j, q.coeff j = c j := by
    intro j
    have hs : q.coeff j = if j ∈ G.support then c j else 0 := by
      simp only [q, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq']
    rw [hs]
    split_ifs with hj
    · rfl
    · have h0 : G.coeff j = 0 := by simpa [mem_support_iff] using hj
      exact Subtype.ext (by simp [hval j (h0 ▸ D.zero_mem), h0])
  set n := G.natDegree with hn
  have hcn : c n = 1 := by
    have h1 : G.coeff n = 1 := hG.coeff_natDegree
    exact Subtype.ext (by simp [hval n (h1 ▸ D.one_mem), h1])
  have hcz : ∀ j, n < j → c j = 0 := by
    intro j hj
    have h0 : G.coeff j = 0 := coeff_eq_zero_of_natDegree_lt hj
    exact Subtype.ext (by simp [hval j (h0 ▸ D.zero_mem), h0])
  have hqdeg : q.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun j hj => by rw [hq, hcz j hj])
    (by rw [hq, hcn]; exact one_ne_zero)
  have hlc : q.leadingCoeff = 1 := by rw [leadingCoeff, hqdeg, hq, hcn]
  have hfac : q = (q.roots.map fun a => X - Polynomial.C a).prod := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q) IsAlgClosed.card_roots_eq_natDegree
    rw [hlc, map_one, one_mul] at this
    exact this.symm
  have heval : (q.map (algebraMap D Ω)).eval θ = (q.roots.map fun a : D => θ - (a : Ω)).prod := by
    conv_lhs => rw [hfac]
    simp [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map]
  have hsmall : w ((q.map (algebraMap D Ω)).eval θ) < 1 := by
    have hD : (q.map (algebraMap D Ω)).eval θ = (q.map (algebraMap D Ω) - G).eval θ := by
      rw [eval_sub, hθ, sub_zero]
    have hdeg : (q.map (algebraMap D Ω) - G).natDegree < n + 1 := by
      have h1 : (q.map (algebraMap D Ω)).natDegree ≤ n := by rw [natDegree_map]; exact hqdeg.le
      exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le h1 le_rfl))
    rw [hD, eval_eq_sum_range' hdeg]
    apply Valuation.map_sum_lt w one_ne_zero
    intro i _
    rw [map_mul, map_pow, coeff_sub, coeff_map, hq]
    calc w (algebraMap D Ω (c i) - G.coeff i) * w θ ^ i
          ≤ w (algebraMap D Ω (c i) - G.coeff i) * 1 := by
          gcongr; exact pow_le_one₀ (by positivity) hθ1
      _ < 1 := by rw [mul_one, Valuation.map_sub_swap]; exact hc2 i
  rw [heval] at hsmall
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  apply absurd hsmall (not_lt.2 _)
  rw [map_multiset_prod]
  apply one_le_multiset_prod
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 ha
  exact hno _ (hDE b.2)

end Desingularization.LogResolution.Henselization.SeparableClosureField

end DerivativeOneRoots

section TypeFourExistence

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.SeparableClosureField
open Desingularization.LogResolution.LocalMonomialization Module

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {p : ℕ}

theorem exists_lt_isTypeFour_of_ne (hHIso : HenselizationHasIsometricConjugates k Ω w) (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hT4 : TypeFourPointProperties k Ω w)
    (hArtinSchreierSubextension : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p) (hAS : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p)
    {D E M : IntermediateField k Ω} [IsAlgClosed D] {T : Ω} (hT : IsTypeFour w D T)
    (hE : (E : Set Ω) = Desingularization.henselization w (D ⊔ k⟮T⟯)) (hEM : E ≤ M) (hsep : ∀ a ∈ M, IsSeparable E a)
    (hne : E ≠ M) :
    ∃ (E' : IntermediateField k Ω) (T' : Ω), E < E' ∧ E' ≤ M ∧ IsTypeFour w D T' ∧
      (E' : Set Ω) = Desingularization.henselization w (D ⊔ k⟮T'⟯) := by
  have hIsoE : HasIsometricConjugates w E := hHIso (D ⊔ k⟮T⟯) E hE
  have hDE : D ≤ E := fun x hx => by
    have hx' : x ∈ (E : Set Ω) := by
      rw [hE]; exact HenselizationField.self_subset_henselization w _ ((le_sup_left : D ≤ D ⊔ k⟮T⟯) hx)
    exact hx'
  have h4 : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ D, w (a - c) < w a := fun a ha ha0 =>
    (hT4 D T inferInstance hT).2.2.2 a (by rw [← hE]; exact ha) ha0
  obtain ⟨y, hyM, hyE, hyp⟩ := hArtinSchreierSubextension E M hIsoE hEM hsep hne (exists_pow_valuation_eq_of_not_dvd hDE h4 p) (exists_mem_sub_lt_one_of_derivative_eq_one hDE h4)
  obtain ⟨y', hy'eq, hy'pos, hy'na⟩ := hAS D E T y inferInstance hE hT.1 hT.2 hyE hyp
  have hyle : k⟮y⟯ ≤ M := adjoin_simple_le_iff.2 hyM
  have hint : ∀ a ∈ E ⊔ k⟮y⟯, IsIntegral E a :=
    isIntegral_sup (L := k⟮y⟯) (fun a ha => (hsep a (hyle ha)).isIntegral)
  have hIsoE' : HasIsometricConjugates w (E ⊔ k⟮y⟯) := (hIsoUp E hIsoE).2 _ le_sup_left hint
  have hh : Desingularization.henselization w (E ⊔ k⟮y⟯) = ((E ⊔ k⟮y⟯ : IntermediateField k Ω) : Set Ω) :=
    (hIsoUp _ hIsoE').1
  have hy' : y ∈ E ⊔ k⟮y⟯ := (le_sup_right : k⟮y⟯ ≤ E ⊔ k⟮y⟯) (mem_adjoin_simple_self k y)
  refine ⟨E ⊔ k⟮y⟯, y', lt_of_le_of_ne le_sup_left (fun h => hyE (h ▸ hy')), sup_le hEM hyle,
    ⟨hy'pos, hy'na⟩, ?_⟩
  rw [hy'eq, hh]

theorem finiteDimensional_of_le {F : IntermediateField k Ω} {E M : IntermediateField F Ω} (h : E ≤ M)
    [FiniteDimensional F M] : FiniteDimensional F E :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem exists_isTypeFour_of_finrank_sub_le (hHIso : HenselizationHasIsometricConjugates k Ω w) (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hT4 : TypeFourPointProperties k Ω w)
    (hArtinSchreierSubextension : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p) (hAS : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p)
    {D F M : IntermediateField k Ω} [IsAlgClosed D] (hBaseLe : F ≤ M)
    [FiniteDimensional F (extendScalars hBaseLe)] (hsepM : ∀ a ∈ M, IsSeparable F a) :
    ∀ n : ℕ, ∀ (E : IntermediateField k Ω) (hFE : F ≤ E), E ≤ M →
      finrank F (extendScalars hBaseLe) - finrank F (extendScalars hFE) ≤ n →
      (∃ T, IsTypeFour w D T ∧ (E : Set Ω) = Desingularization.henselization w (D ⊔ k⟮T⟯)) →
      ∃ T₁, IsTypeFour w D T₁ ∧ (M : Set Ω) = Desingularization.henselization w (D ⊔ k⟮T₁⟯) := by
  have key : ∀ (E : IntermediateField k Ω) (hFE : F ≤ E), E ≤ M →
      (∃ T, IsTypeFour w D T ∧ (E : Set Ω) = Desingularization.henselization w (D ⊔ k⟮T⟯)) → E ≠ M →
      ∃ (E' : IntermediateField k Ω) (hFE' : F ≤ E'), E' ≤ M ∧
        finrank F (extendScalars hFE) < finrank F (extendScalars hFE') ∧
        finrank F (extendScalars hFE') ≤ finrank F (extendScalars hBaseLe) ∧
        ∃ T, IsTypeFour w D T ∧ (E' : Set Ω) = Desingularization.henselization w (D ⊔ k⟮T⟯) := by
    rintro E hFE hEM ⟨T, hT, hE⟩ hne
    obtain ⟨E', T', hlt, hE'M, hT', hE'⟩ := exists_lt_isTypeFour_of_ne hHIso hIsoUp hT4 hArtinSchreierSubextension hAS hT hE hEM
      (fun a ha => isSeparable_of_le hFE (hsepM a ha)) hne
    have hFE' : F ≤ E' := hFE.trans hlt.le
    have hle' : extendScalars hFE' ≤ extendScalars hBaseLe :=
      (extendScalars_le_extendScalars_iff _ _).2 hE'M
    haveI : FiniteDimensional F (extendScalars hFE') := finiteDimensional_of_le hle'
    have hle : extendScalars hFE ≤ extendScalars hFE' :=
      (extendScalars_le_extendScalars_iff _ _).2 hlt.le
    refine ⟨E', hFE', hE'M, ?_, finrank_le_of_le_right hle', T', hT', hE'⟩
    refine lt_of_le_of_ne (finrank_le_of_le_right hle) (fun heq => hlt.ne ?_)
    have hq := eq_of_le_of_finrank_le hle heq.ge
    have h2 := congrArg (fun X : IntermediateField F Ω => (X : Set Ω)) hq
    exact SetLike.coe_injective h2
  intro n
  induction n with
  | zero =>
    intro E hFE hEM hn hT
    by_cases hne : E = M
    · subst hne; exact hT
    · obtain ⟨E', hFE', _, h1, h2, _⟩ := key E hFE hEM hT hne
      omega
  | succ n ih =>
    intro E hFE hEM hn hT
    by_cases hne : E = M
    · subst hne; exact hT
    · obtain ⟨E', hFE', hE'M, h1, h2, hT'⟩ := key E hFE hEM hT hne
      exact ih E' hFE' hE'M (by omega) hT'

end Desingularization.LogResolution.Henselization.SeparableClosureField

end TypeFourExistence

section TypeFourSeparableExtension

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Module

theorem separableExtensionTypeFourHenselization {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (_hw : IsTrivialOn k Ω w)
    (hHIso : HenselizationHasIsometricConjugates k Ω w) (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hT4Facts : TypeFourPointProperties k Ω w)
    (hPGrp : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p) (hASStep : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p) : SeparableExtensionTypeFourHenselization k Ω w := by
  intro C F T s hC hT hF hs
  haveI := hC
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField k Ω,
      M = (adjoin F (s : Set Ω)).restrictScalars k := ⟨_, rfl⟩
  have hMeq : M = F ⊔ adjoin k (s : Set Ω) := by
    rw [hM, restrictScalars_adjoin, adjoin_union, adjoin_self]
  have hBaseLe : F ≤ M := fun x hx => by
    rw [hM]
    exact (adjoin F (s : Set Ω)).algebraMap_mem (⟨x, hx⟩ : F)
  have hext : extendScalars hBaseLe = adjoin F (s : Set Ω) := by
    ext x
    rw [mem_extendScalars, hM]
    exact Iff.rfl
  haveI : FiniteDimensional F (extendScalars hBaseLe) := by
    rw [hext]
    exact finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  have hsepM : ∀ a ∈ M, IsSeparable F a := by
    rw [hMeq]
    exact SeparableClosureField.isSeparable_sup_adjoin hs
  obtain ⟨T₁, hT₁, hM₁⟩ :=
    SeparableClosureField.exists_isTypeFour_of_finrank_sub_le hHIso hIsoUp hT4Facts hPGrp hASStep (D := C) hBaseLe hsepM
      _ F le_rfl hBaseLe le_rfl ⟨T, hT, hF⟩
  exact ⟨T₁, hT₁, by rw [← hMeq]; exact hM₁⟩

end Desingularization.LogResolution.Henselization

end TypeFourSeparableExtension
