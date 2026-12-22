module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.LogResolution.TorusFamilies.LogRegularComap
public import Desingularization.LogResolution.TorusFamilies.WeightZeroRatio
public import Desingularization.LogResolution.TorusFamilies.NormalizationAdjoinComap
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeAdjoinTranscendental
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
public import Desingularization.LogResolution.TorusFamilies.TorificationLatticeSplitting
public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts

@[expose] public section

section CharacterAdjunction

open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

theorem gradedLocalChart_of_localizationAxioms (k : Type u) [Field k] (hb : LocalizationAxioms k) : GradedLocalChart k := by
  intro K K' _ _ _ _ i μ E M c ht _ hM hE hinv hu
  have hμ : μ ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hc := LaurentEvaluation.ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨H, hH, hHE⟩ := LaurentEvaluation.exists_finset_weighted_adjoin_eq i μ hμ hinv hE.1
  choose η d hh using fun t : H => (hH t.1 t.2).2
  have hE' : Algebra.adjoin k (Set.range (fun t : H => (t : K'))) = E := by
    have : Set.range (fun t : H => (t : K')) = (H : Set K') := by ext x; simp
    rw [this, hHE]
  refine ⟨⟨LaurentEvaluation.fg_comap i μ hμ ht hh hE' hM hu, LaurentEvaluation.exists_mem_comap_eq_div_of_isAffineChart i μ ht hE hinv hM hu, fun x hx => ?_⟩,
    fun l => LaurentEvaluation.exists_finite_spanIn_weight_eq hb i μ hμ ht hinv hh hE' hM hu l,
    fun R' hR => LaurentEvaluation.comap_mem_spec_comap hb i μ ht hinv hM hu hR, fun C => LaurentEvaluation.comap_normalization_adjoin_eq_normalization i μ hμ ht hM hc C⟩
  show i x ∈ E
  apply hE.2.2
  let ψ : E.comap i →ₐ[k] E := (i.comp (E.comap i).val).codRestrict E (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

theorem finrank_exponentLattice (r c : ℕ) : @Module.finrank ℤ (ExponentLattice r c) _ _ (AddCommGroup.toIntModule _) = r + c + 1 := by
  have e : (AddCommGroup.toIntModule (ExponentLattice r c)) = Prod.instModule := Subsingleton.elim _ _
  rw [e, Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Module.finrank_self]
  ring

theorem finrank_ker_of_apply_eq_one {r c : ℕ} (wt : ExponentLattice r c →+ ℤ) (m₁ : ExponentLattice r c) (h1 : wt m₁ = 1) :
    @Module.finrank ℤ wt.ker _ _ (AddCommGroup.toIntModule _) = r + c := by
  have hsurj : Function.Surjective wt.toIntLinearMap := fun n => ⟨n • m₁, by
    show wt (n • m₁) = n
    rw [map_zsmul, h1, smul_eq_mul, mul_one]⟩
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker wt.toIntLinearMap)
  have e1 : Module.finrank ℤ (ExponentLattice r c ⧸ LinearMap.ker wt.toIntLinearMap) = 1 := by
    rw [(wt.toIntLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
  let a : (LinearMap.ker wt.toIntLinearMap) ≃+ wt.ker :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have e3 : Module.finrank ℤ (LinearMap.ker wt.toIntLinearMap) =
      @Module.finrank ℤ wt.ker _ _ (AddCommGroup.toIntModule _) := a.toIntLinearEquiv.finrank_eq
  have e2 := finrank_exponentLattice r c
  have e4 : (AddCommGroup.toIntModule (ExponentLattice r c)) = Prod.instModule := Subsingleton.elim _ _
  rw [e4] at e2
  omega

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ringExpChar_eq_of_charP (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [CharP L p] : ringExpChar L = p := by
  have : ExpChar L p := ExpChar.prime Fact.out
  exact ringExpChar.eq L p

theorem isGeneratedOverPthPowers_adjoinCharacters (i : K →ₐ[k] K') {Λ₀ Λ : Type} (χ₀ : Λ₀ → K) (Q₀ : Set Λ₀) (χ : Λ → K') (Q : Set Λ) {d : ℕ}
    (W : Fin d → K) (A₀ : Subalgebra k K) (he : ringExpChar K = ringExpChar K')
    (hU : IsGeneratedOverPthPowers (χ₀ '' Q₀ ∪ Set.range W) A₀) (hχ : ∀ x ∈ Q₀, ∃ y ∈ Q, i (χ₀ x) = χ y) :
    IsGeneratedOverPthPowers (χ '' Q ∪ Set.range (fun l => i (W l))) (adjoinCharacters i A₀ χ Q) := by
  set T := Subring.closure ({x | ∃ a ∈ adjoinCharacters i A₀ χ Q, x = a ^ ringExpChar K'} ∪
    (χ '' Q ∪ Set.range (fun l => i (W l)))) with hT
  have hA : ∀ a ∈ A₀, i a ∈ T := by
    intro a ha
    have h1 := hU ha
    have h2 : Subring.closure ({x | ∃ a ∈ A₀, x = a ^ ringExpChar K} ∪ (χ₀ '' Q₀ ∪ Set.range W)) ≤
        T.comap i.toRingHom := by
      rw [Subring.closure_le]
      rintro x (⟨b, hb, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨l, rfl⟩)
      · show i.toRingHom (b ^ ringExpChar K) ∈ T
        apply Subring.subset_closure
        refine Or.inl ⟨i b, map_mem_adjoinCharacters i χ Q hb, ?_⟩
        rw [map_pow, he]; rfl
      · show i (χ₀ y) ∈ T
        obtain ⟨z, hz, e⟩ := hχ y hy
        rw [e]; exact Subring.subset_closure (Or.inr (Or.inl ⟨z, hz, rfl⟩))
      · exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
    exact h2 h1
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hA a ha
    · exact Subring.subset_closure (Or.inr (Or.inl ⟨z, hz, rfl⟩))
  | algebraMap r =>
    have : algebraMap k K' r = i (algebraMap k K r) := (i.commutes r).symm
    rw [this]; exact hA _ (A₀.algebraMap_mem r)
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | mul y z _ _ hy hz => exact T.mul_mem hy hz

theorem monoidSubalgebra_le_adjoinCharacters (i : K →ₐ[k] K') {Λ₀ Λ : Type} (χ₀ : Λ₀ → K) (Q₀ : Set Λ₀) (χ : Λ → K') (Q : Set Λ) {d : ℕ}
    (W : Fin d → K) (A₀ : Subalgebra k K) (h₀ : monoidSubalgebra k χ₀ Q₀ W ≤ A₀) :
    monoidSubalgebra k χ Q (fun l => i (W l)) ≤ adjoinCharacters i A₀ χ Q := by
  apply Algebra.adjoin_le
  rintro _ (⟨x, hx, rfl⟩ | ⟨l, rfl⟩)
  · exact character_mem_adjoinCharacters i A₀ χ hx
  · exact map_mem_adjoinCharacters i χ Q (h₀ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)))

theorem isCharacter_of_isCharacter_map (i : K →ₐ[k] K') {Λ₀ Λ : Type} [AddCommGroup Λ₀] [AddCommGroup Λ] (χ₀ : Λ₀ → K)
    (χ : Λ → K') (e : Λ₀ →+ Λ) (hχ : ∀ x, i (χ₀ x) = χ (e x)) {d : ℕ}
    (W : Fin d → K) (hc : IsCharacter k χ (fun l => i (W l))) : IsCharacter k χ₀ W := by
  have hi : Function.Injective i := i.toRingHom.injective
  exact ⟨hi (by rw [hχ, map_zero, hc.1, map_one]), fun x y => hi (by rw [hχ, map_add, hc.2, map_mul, hχ, hχ])⟩

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
variable (D : HomogeneousLogCoordinates i μ M g R')

theorem character_zero : D.χ 0 = 1 := D.char.1
theorem character_add : ∀ x y, D.χ (x + y) = D.χ x * D.χ y := D.char.2
theorem character_ne_zero (x : ExponentLattice D.r D.c) : D.χ x ≠ 0 := Desingularization.LogResolution.Torification.TorificationPreservesGood.character_ne_zero (character_zero D) (character_add D) x

theorem character_mem_spanIn {R'' : Subalgebra k K'} (h : R' ≤ R'') {l : ℤ} {S : Set (ExponentLattice D.r D.c)}
    (hS : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c)
    (hw : D.wt m = l) : D.χ m ∈ Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  obtain ⟨s, hs, hms⟩ := hS m hm hw
  have e : D.χ m = D.χ (m - s) * D.χ s := by rw [← character_add D, sub_add_cancel]
  rw [e]
  exact Submodule.smul_mem _ (⟨D.χ (m - s), h (D.mem _ hms)⟩ : R'') (Submodule.subset_span ⟨s, hs, rfl⟩)

theorem spanIn_weightIdeal_eq {R'' : Subalgebra k K'} (h : R' ≤ R'') (l : ℕ) {S : Set (ExponentLattice D.r D.c)}
    (hS1 : ∀ s ∈ S, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) :
    Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ l R') = Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  apply subset_antisymm
  · apply spanIn_subset_spanIn le_rfl
    show Desingularization.LogRegularModels.spanIn R' _ ⊆ _
    apply spanIn_subset_spanIn h
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span l _ hf ⟨g', by rw [zpow_natCast]⟩
    refine spanIn_subset_spanIn (fun x hx => ?_) ?_ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact h hy
    · rintro _ ⟨x, hx, hw, rfl⟩; exact character_mem_spanIn D h hS2 hx hw
  · refine spanIn_subset_spanIn le_rfl ?_
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    apply Submodule.subset_span
    obtain ⟨g', e⟩ := D.hwt s
    refine ⟨D.mem s (hS1 s hs).1, g', ?_⟩
    rw [e, (hS1 s hs).2, zpow_natCast]

theorem exists_spanIn_character_eq_singleton (hB : LocalizationAxioms k) {R'' : Subalgebra k K'} (hL : IsLocalSubring R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (S : ℤ → Set (ExponentLattice D.r D.c))
    (hS1 : ∀ l, ∀ s ∈ S l, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ l, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S l, m - s ∈ extendedMonoid D.Q D.c) (l : Fin M) :
    ∃ s ∈ S (l : ℕ), Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {D.χ s} := by
  obtain ⟨a, ha, e⟩ := exists_span_weightIdeal_eq_singleton hB hL h hj0 hj l
  have e2 : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {a} := by
    rw [← spanIn_weightIdeal_eq D h l (hS1 _) (hS2 _)]
    unfold Desingularization.LogRegularModels.spanIn; rw [e]
  obtain ⟨t, ⟨s, hs, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
  exact ⟨s, hs, e3⟩

theorem character_sub_mem {R'' : Subalgebra k K'} (h : R' ≤ R'') {S : Set (ExponentLattice D.r D.c)} {l : ℤ}
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {s₀ : ExponentLattice D.r D.c}
    (e : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) = Desingularization.LogRegularModels.spanIn R'' {D.χ s₀}) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c) (hw : D.wt m = l) :
    D.χ (m - s₀) ∈ R'' := by
  have := character_mem_spanIn D h hS2 hm hw
  rw [e, mem_spanIn_singleton] at this
  obtain ⟨r, hr, e'⟩ := this
  rw [character_sub (character_zero D) (character_add D), e', mul_div_cancel_right₀ _ (character_ne_zero D _)]
  exact hr

theorem character_mem_of_mem_torificChartMonoid (hB : LocalizationAxioms k) {N R'' : Subalgebra k K'} (hN : ∀ x, IsIntegral N x → x ∈ N) (hR : R'' ∈ Desingularization.LogRegularModels.spec N)
    (h : R' ≤ R'') (gl : Fin M → ExponentLattice D.r D.c)
    (hg : ∀ l : Fin M, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = (l : ℕ) → D.χ (m - gl l) ∈ R'')
    {x : ExponentLattice D.r D.c} (hx : x ∈ torificChartMonoid D.Q D.wt gl) : D.χ x ∈ R'' := by
  obtain ⟨n, hn, hx⟩ := hx
  have : D.χ (n • x) ∈ R'' := character_mem_of_mem_closure (character_zero D) (character_add D) (by
    rintro t (ht | ⟨l, m, hm, hw, rfl⟩)
    · exact h (D.mem t ht)
    · exact hg l m hm hw) hx
  rw [character_nsmul (character_zero D) (character_add D)] at this
  exact mem_of_pow_mem_of_mem_spec hB hN hR hn this

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

end CharacterAdjunction

section PDegreeOfTranscendental

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

private theorem isPBasis_comp_of_bijective (p : ℕ) [Fact p.Prime] {R E : Type u} [CommRing R] [CharP R p] [Field E] [CharP E p]
    {n : ℕ} (t : Fin n → R) (h : IsPBasis p t) (φ : R →+* E) (hinj : Function.Injective φ)
    (hsurj : Function.Surjective φ) : IsPBasis p (φ ∘ t) :=
  Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_of_injective_of_div_surjective p t h φ hinj fun z => by
    obtain ⟨a, rfl⟩ := hsurj z
    refine ⟨a, 1, ?_, ?_⟩
    · rw [map_one]
      exact one_ne_zero
    · rw [map_one, div_one]

theorem hasPDegree_succ_of_transcendental {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (p : ℕ)
    [Fact p.Prime] [CharP K p] [CharP K' p] (i : K →ₐ[k] K') (μ : K') (htr : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {n : ℕ} (h : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.HasPDegree p K n) :
    Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.HasPDegree p K' (n + 1) := by
  obtain ⟨t, ht⟩ := h
  let e : K ≃ₐ[k] i.fieldRange := AlgEquiv.ofInjectiveField i
  have : CharP i.fieldRange p :=
    charP_of_injective_ringHom (f := e.toRingEquiv.toRingHom) e.injective p
  have hL : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p i.fieldRange n :=
    ⟨_, isPBasis_comp_of_bijective p t ht e.toRingEquiv.toRingHom e.injective e.surjective⟩
  have hE := Desingularization.LogResolution.PBasisDegree.PDegree.hasPDegree_adjoin_transcendental p μ htr n hL
  have htop' : ∀ z : K', z ∈ IntermediateField.adjoin i.fieldRange ({μ} : Set K') := by
    intro z
    have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤
        (IntermediateField.adjoin i.fieldRange ({μ} : Set K')).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨x, rfl⟩ | hx)
      · show i x ∈ IntermediateField.adjoin i.fieldRange ({μ} : Set K')
        have hx' : i x = algebraMap i.fieldRange K' ⟨i x, x, rfl⟩ := rfl
        rw [hx']
        exact IntermediateField.algebraMap_mem _ _
      · rw [Set.mem_singleton_iff.1 hx]
        exact IntermediateField.mem_adjoin_simple_self i.fieldRange μ
    exact hle (htop ▸ IntermediateField.mem_top)
  obtain ⟨s, hs⟩ := hE
  have : CharP (IntermediateField.adjoin i.fieldRange ({μ} : Set K')) p :=
    charP_of_injective_algebraMap
      (algebraMap i.fieldRange (IntermediateField.adjoin i.fieldRange ({μ} : Set K'))).injective p
  exact ⟨_, isPBasis_comp_of_bijective p s hs (IntermediateField.adjoin i.fieldRange ({μ} : Set K')).val.toRingHom
    Subtype.val_injective fun z => ⟨⟨z, htop' z⟩, rfl⟩⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

end PDegreeOfTranscendental

section TorificChartLogRegular

open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem hasPDegree_finrank_add_numResidue (p : ℕ) [Fact p.Prime] [CharP K p] [CharP K' p] (htr : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (D : HomogeneousLogCoordinates i μ M g R') :
    HasPDegree (ringExpChar K') K' (@Module.finrank ℤ (ExponentLattice D.r D.c) _ _ (AddCommGroup.toIntModule _) + D.d) := by
  have h0 : HasPDegree p K (D.r + D.c + D.d) := by rw [← ringExpChar_eq_of_charP p K]; exact D.dim
  have h1 := hasPDegree_succ_of_transcendental p i μ htr htop h0
  rw [ringExpChar_eq_of_charP p K', finrank_exponentLattice]
  have e : D.r + D.c + 1 + D.d = D.r + D.c + D.d + 1 := by ring
  rw [e]
  exact h1

theorem exists_torificChart_isLogRegularFFinite (p : ℕ) [Fact p.Prime] [CharP K p] [CharP K' p] (hB : LocalizationAxioms k) (hMG : SplitMonoidChartGood k) (hTC : TorificationLatticeSplitting)
    (hM : 0 < M) (htr : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hgR : i g ∈ R') (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (hsp₀ : R'.comap i ∈ Desingularization.LogRegularModels.spec A₀) (hPM₀ : monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.W ≤ A₀)
    (hU₀ : IsGeneratedOverPthPowers (χ₀ '' {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} ∪ Set.range D.W) A₀)
    (hR'B : R' ∈ Desingularization.LogRegularModels.spec (adjoinCharacters i A₀ D.χ (extendedMonoid D.Q D.c))) {R'' : Subalgebra k K'} (hR'' : R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} (torificIdeal i μ M)) :
    ∃ gl : Fin M → ExponentLattice D.r D.c, (∀ l : Fin M, gl l ∈ extendedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ)) ∧
      Desingularization.LogRegularModels.IsAffineChart (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl)) ∧ R'' ∈ Desingularization.LogRegularModels.spec (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl)) ∧ R' ≤ R'' ∧
      IsLogRegularFFinite (principalIdeal (i g)) R'' := by
  obtain ⟨R₀, hR₀, j, hjJ, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [Set.mem_singleton_iff] at hR₀
  subst hR₀
  have hRR : R₀ ≤ R'' := hdom.1
  have hNR : N ≤ R'' := le_of_mem_spec hRN
  have hNn : ∀ x, IsIntegral N x → x ∈ N := fun x hx => by rw [hN] at hx ⊢; exact mem_normalization_of_isIntegral _ hx
  have hXN : Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ N := hN ▸ le_normalization _
  have hL : IsLocalSubring R'' := (hB.spec_iff.1 hRN).1
  have hj : Submodule.span R'' (torificIdeal i μ M R₀) = Submodule.span R'' {j} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨f / j, hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))⟩, div_mul_cancel₀ f hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hjJ
  obtain ⟨-, hSex, hrest⟩ := hTC D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hM D.hq
    D.hm.1 D.hm.2.1 D.hm.2.2
  choose S _ hS1 hS2 using hSex
  choose gl hgl hgle using exists_spanIn_character_eq_singleton D hB hL hRR hj0 hj S hS1 hS2
  have hglp : ∀ l : Fin M, gl l ∈ extendedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ) := fun l => hS1 _ _ (hgl l)
  have hsub : ∀ l : Fin M, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = (l : ℕ) → D.χ (m - gl l) ∈ R'' :=
    fun l m hm hw => character_sub_mem D hRR (hS2 _) (hgle l) hm hw
  have hQ : ∀ x ∈ torificChartMonoid D.Q D.wt gl, D.χ x ∈ R'' := fun x hx => character_mem_of_mem_torificChartMonoid D hB hNn hRN hRR gl hsub hx
  obtain ⟨hspl, -⟩ := hrest gl hglp
  set A' := adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl) with hA'
  have hA₀R : A₀ ≤ R₀.comap i := le_of_mem_spec hsp₀
  have hA'R : A' ≤ R'' := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hRR (hA₀R ha)
    · exact hQ x hx
  obtain ⟨h1, e1⟩ := D.hwt D.m₁
  rw [D.hm.2.2, zpow_one] at e1
  have he : ringExpChar K = ringExpChar K' := by rw [ringExpChar_eq_of_charP p K, ringExpChar_eq_of_charP p K']
  obtain ⟨hch, hgood⟩ := hMG D.χ (torificChartMonoid D.Q D.wt gl) (D.a₀, 0, 0) (fun l => i (D.W l)) A' D.char hspl
    (adjoinCharacters_fg i (character_zero D) (character_add D) hA₀.1 hspl)
    (generatesField_of_adjoin_eq_top i μ htop A' A₀ hA₀.2.1 (fun a ha => map_mem_adjoinCharacters i _ _ ha)
      (character_mem_adjoinCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedMonoid D.hm.1)) e1 (character_ne_zero D _))
    ⟨monoidSubalgebra_le_adjoinCharacters i χ₀ _ D.χ (torificChartMonoid D.Q D.wt gl) D.W A₀ hPM₀,
      isGeneratedOverPthPowers_adjoinCharacters i χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.χ (torificChartMonoid D.Q D.wt gl) D.W A₀ he hU₀
        (fun x hx => ⟨x, mem_torificChartMonoid_of_mem_extendedMonoid hx, hχ₀ x⟩),
      hasPDegree_finrank_add_numResidue p htr htop D⟩
  obtain ⟨R₃, ⟨hR₃, hdom₃⟩, -⟩ := hB.centre hL hA'R
  have hpt := hB.pt ⟨A', hch, hR₃⟩
  have hR₃n : ∀ x, IsIntegral R₃ x → x ∈ R₃ := hpt.2.1
  have hA'3 : A' ≤ R₃ := le_of_mem_spec hR₃
  have hR'3 : R₀ ≤ R₃ := by
    obtain ⟨-, hloc⟩ := hB.spec_iff.1 hR'B
    intro x hx
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hloc.2 x hx
    have hBA : adjoinCharacters i A₀ D.χ (extendedMonoid D.Q D.c) ≤ A' :=
      Algebra.adjoin_mono (Set.union_subset_union le_rfl (Set.image_mono fun y hy => mem_torificChartMonoid_of_mem_extendedMonoid hy))
    have hb3 : Desingularization.LogRegularModels.IsUnitIn R₃ b := isUnitIn_of_dominates hdom₃ (hA'3 (hBA hb)) ⟨hRR hub.1, hub.2.1, hRR hub.2.2⟩
    rw [div_eq_mul_inv]; exact R₃.mul_mem (hA'3 (hBA ha)) hb3.2.2
  set P := ∏ l : Fin M, D.χ (gl l) with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => character_ne_zero D _
  have hPT : P ∈ torificIdeal i μ M R₀ := by
    apply Submodule.subset_span
    refine ⟨fun l => D.χ (gl l), fun l => ?_, rfl⟩
    apply Submodule.subset_span
    obtain ⟨g', e'⟩ := D.hwt (gl l)
    refine ⟨D.mem _ (hglp l).1, g', ?_⟩
    show D.χ (gl l) = _
    rw [e', (hglp l).2, zpow_natCast]
  have hpiece : ∀ l : Fin M, ∀ a ∈ Desingularization.LogResolution.FrameTowers.weightIdeal i μ (l : ℕ) R₀, a / D.χ (gl l) ∈ R₃ := by
    intro l
    apply div_mem_of_mem_spanIn hR'3
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span (l : ℕ) _ hf ⟨g', by rw [zpow_natCast]⟩
    refine div_mem_of_mem_spanIn (fun x hx => ?_) ?_ _ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact hR'3 hy
    · rintro _ ⟨x, hx, hw, rfl⟩
      rw [← character_sub (character_zero D) (character_add D)]
      apply hA'3
      apply character_mem_adjoinCharacters
      exact ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inr ⟨l, x, hx, hw, rfl⟩)⟩
  have hdivP : ∀ f ∈ torificIdeal i μ M R₀, f / P ∈ R₃ := by
    apply div_mem_of_mem_spanIn hR'3
    rintro _ ⟨a, ha, rfl⟩
    rw [hPdef, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => hpiece l _ (ha l)
  have hu3 : j / P ∈ R₃ := hdivP j hjJ
  have hPj : P / j ∈ R'' := by
    have hmem : P ∈ Submodule.span R'' {j} := hj ▸ Submodule.subset_span hPT
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hj0]; exact r.2
  have huU : Desingularization.LogRegularModels.IsUnitIn R₃ (j / P) := by
    refine isUnitIn_of_dominates hdom₃ hu3 ⟨hdom₃.1 hu3, div_ne_zero hj0 hP0, ?_⟩
    rw [inv_div]; exact hPj
  have hX3 : Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ R₃ := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨f, hf, rfl⟩)
    · exact hR'3 hx
    · have e : f / j = f / P * (j / P)⁻¹ := by field_simp
      show f / j ∈ R₃
      rw [e]; exact R₃.mul_mem (hdivP f hf) huU.2.2
  have hN3 : N ≤ R₃ := hN ▸ normalization_le hX3 hR₃n
  have hR''3 : R'' ∈ Desingularization.LogRegularModels.spec R₃ := hB.mid hRN hN3 hdom₃.1
  have heq : R'' = R₃ := (hB.centre hL hdom₃.1).unique ⟨hR''3, le_rfl, subset_rfl⟩ ⟨hB.self hpt.1, hdom₃⟩
  rw [← heq] at hR₃
  refine ⟨gl, hglp, hch, hR₃, hRR, hgood R'' hR₃ _ ?_⟩
  show Desingularization.LogRegularModels.radical R'' (Desingularization.LogRegularModels.spanIn R'' {i g}) = _
  rw [radical_spanIn]
  have ha₀ : ((D.a₀, 0, 0) : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := ⟨D.a0_mem, fun _ => le_rfl⟩
  apply radical_singleton_eq_of_mem
  · have hself : i g ∈ Desingularization.LogRegularModels.radical R₀ {i g} := mem_radical_singleton_self hgR
    rw [D.bdry] at hself
    exact mem_radical_of_le hRR hself
  · have hself : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R₀ {D.χ (D.a₀, 0, 0)} := mem_radical_singleton_self (D.mem _ ha₀)
    rw [← D.bdry] at hself
    exact mem_radical_of_le hRR hself

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

end TorificChartLogRegular

open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem isLogRegularFFinite_comap_of_torificChart (hMG : SplitMonoidChartGood k) (hGL : GradedLocalChart k) (hTC : TorificationLatticeSplitting) (hM : 0 < M)
    (htr : Transcendental i.fieldRange μ) (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (hgR : i g ∈ R') (hg0 : g ≠ 0) (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (hPM₀ : monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.W ≤ A₀)
    (hU₀ : IsGeneratedOverPthPowers (χ₀ '' {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} ∪ Set.range D.W) A₀)
    (gl : Fin M → ExponentLattice D.r D.c) (hglp : ∀ l : Fin M, gl l ∈ extendedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ))
    (hch : Desingularization.LogRegularModels.IsAffineChart (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl))) {R'' : Subalgebra k K'}
    (hR''A : R'' ∈ Desingularization.LogRegularModels.spec (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl))) (hRR : R' ≤ R'') :
    IsLogRegularFFinite (principalIdeal g) (R''.comap i) := by
  have hμ : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have h0 := character_zero D
  have hm := character_add D
  set A' := adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl) with hA'
  set Q₀ : Set D.wt.ker := {x | (x : ExponentLattice D.r D.c) ∈ torificChartMonoid D.Q D.wt gl} with hQ₀
  set A'₀ := adjoinCharacters (AlgHom.id k K) A₀ χ₀ Q₀ with hA'₀
  set w₀ := D.wt (D.a₀, 0, 0) with hw₀
  set aL : ExponentLattice D.r D.c := (M • D.a₀, 0, -(D.q * w₀)) with haL
  have hkey : aL = M • ((D.a₀, 0, 0) : ExponentLattice D.r D.c) + (-w₀) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by
    rw [haL]; ext <;> simp [mul_comm]
  have haw : D.wt aL = 0 := by
    rw [hkey, map_add, map_nsmul, map_zsmul, apply_zero_zero_eq_mul_apply_zero_zero_one, D.hq, ← hw₀, smul_eq_mul, nsmul_eq_mul]; ring
  let a : D.wt.ker := ⟨aL, haw⟩
  have hchar0 : IsCharacter k χ₀ D.W := isCharacter_of_isCharacter_map i χ₀ D.χ D.wt.ker.subtype hχ₀ D.W D.char
  obtain ⟨-, -, hrest⟩ := hTC D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hM D.hq
    D.hm.1 D.hm.2.1 D.hm.2.2
  have hspl0 : IsSplitWithOrderUnit Q₀ a := (hrest gl hglp).2 a rfl
  have hFrac0 : GeneratesField A'₀ := by
    intro x
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA₀.2.1 x
    exact ⟨p, map_mem_adjoinCharacters (AlgHom.id k K) χ₀ Q₀ hp, q, map_mem_adjoinCharacters (AlgHom.id k K) χ₀ Q₀ hq, hq0, rfl⟩
  have hPM0 : monoidSubalgebra k χ₀ Q₀ D.W ≤ A'₀ :=
    monoidSubalgebra_le_adjoinCharacters (AlgHom.id k K) χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} χ₀ Q₀ D.W A₀ hPM₀
  have hUnr0 : IsGeneratedOverPthPowers (χ₀ '' Q₀ ∪ Set.range D.W) A'₀ :=
    isGeneratedOverPthPowers_adjoinCharacters (AlgHom.id k K) χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} χ₀ Q₀ D.W A₀ rfl hU₀
      (fun x hx => ⟨x, mem_torificChartMonoid_of_mem_extendedMonoid hx, rfl⟩)
  have hdim0 : HasPDegree (ringExpChar K) K (@Module.finrank ℤ D.wt.ker _ _ (AddCommGroup.toIntModule _) + D.d) := by
    rw [finrank_ker_of_apply_eq_one D.wt D.m₁ D.hm.2.2]; exact D.dim
  obtain ⟨hch0, hgood0⟩ := hMG χ₀ Q₀ a D.W A'₀ hchar0 hspl0 (adjoinCharacters_fg (AlgHom.id k K) hchar0.1 hchar0.2 hA₀.1 hspl0)
    hFrac0 ⟨hPM0, hUnr0, hdim0⟩
  set u := D.χ (0, 0, D.q) with hu
  obtain ⟨c', ec⟩ := D.hwt (0, 0, D.q)
  rw [apply_zero_zero_eq_mul_apply_zero_zero_one, D.hq, zpow_natCast] at ec
  have hneg : -((0, 0, D.q) : ExponentLattice D.r D.c) = (0, 0, -D.q) := by ext <;> simp
  have huA : u ∈ A' := character_mem_adjoinCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedMonoid (mk_zero_zero_mem_extendedMonoid _ _))
  have huA' : u⁻¹ ∈ A' := by
    rw [hu, ← character_neg h0 hm, hneg]; exact character_mem_adjoinCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedMonoid (mk_zero_zero_mem_extendedMonoid _ _))
  have hu' : u = μ ^ M * i c' := by rw [hu, ec, mul_comm]
  have hinv : IsPowerInvariant i μ A' := by
    apply isPowerInvariant_adjoin i μ hμ
    rintro _ (⟨b, -, rfl⟩ | ⟨x, -, rfl⟩)
    · exact ⟨0, b, by simp⟩
    · exact ⟨_, D.hwt x⟩
  have hunit : Desingularization.LogRegularModels.IsUnitIn A' (μ ^ M * i c') := by
    rw [← hu']; exact ⟨huA, character_ne_zero D _, huA'⟩
  obtain ⟨-, -, hspec, hnorm⟩ := hGL K K' i μ A' M c' htr htop hM hch hinv hunit
  have hle1 : A' ≤ Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (A'₀ : Set K) ∪ {μ ^ M * i c', (μ ^ M * i c')⁻¹})) := by
    rw [← hu']
    apply Algebra.adjoin_le
    rintro _ (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨b, map_mem_adjoinCharacters (AlgHom.id k K) χ₀ Q₀ hb, rfl⟩))
    · set w := D.wt x
      have hy : M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) ∈ torificChartMonoid D.Q D.wt gl :=
        add_mem_torificChartMonoid (nsmul_mem_torificChartMonoid hx M) (mem_torificChartMonoid_of_mem_extendedMonoid (mk_zero_zero_mem_extendedMonoid _ _))
      have hyw : D.wt (M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) = 0 := by
        rw [map_add, map_nsmul, apply_zero_zero_eq_mul_apply_zero_zero_one, neg_mul, mul_assoc, D.hq, nsmul_eq_mul]; ring
      let y : D.wt.ker := ⟨_, hyw⟩
      have hyA : χ₀ y ∈ A'₀ := character_mem_adjoinCharacters (AlgHom.id k K) A₀ χ₀ (show y ∈ Q₀ from hy)
      have e2 : ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) = (-w) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by ext <;> simp
      have e3 : D.χ x ^ M = i (χ₀ y) * u ^ w := by
        rw [hχ₀]
        show D.χ x ^ M = D.χ (M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) * u ^ w
        rw [hm, e2, character_zsmul h0 hm, character_nsmul h0 hm, ← hu, mul_assoc, ← zpow_add₀ (character_ne_zero D _), neg_add_cancel,
          zpow_zero, mul_one]
      apply Algebra.subset_adjoin
      apply IsIntegral.of_pow hM
      rw [e3]
      apply isIntegral_of_mem
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, hyA, rfl⟩)) (zpow_mem_of_mem_of_inv_mem ?_ ?_ w)
      · exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      · exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl))
  have hcomap : A'.comap i = A'₀ := by
    apply le_antisymm
    · intro x hx
      have : x ∈ (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (A'₀ : Set K) ∪
          {μ ^ M * i c', (μ ^ M * i c')⁻¹}))).comap i := hle1 hx
      rw [hnorm] at this
      exact normalization_le le_rfl hch0.2.2 this
    · apply Algebra.adjoin_le
      rintro _ (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact map_mem_adjoinCharacters i D.χ _ hb
      · show i (χ₀ x) ∈ A'
        rw [hχ₀]; exact character_mem_adjoinCharacters i A₀ D.χ hx
  have hspec0 : R''.comap i ∈ Desingularization.LogRegularModels.spec A'₀ := hcomap ▸ hspec R'' hR''A
  refine hgood0 _ hspec0 (principalIdeal g) ?_
  show Desingularization.LogRegularModels.radical _ (Desingularization.LogRegularModels.spanIn _ {g}) = _
  rw [radical_spanIn]
  have hu2 : ∀ n : ℤ, u ^ n ∈ R'' := zpow_mem_of_mem_of_inv_mem (hRR (D.mem _ (mk_zero_zero_mem_extendedMonoid _ _)))
    (by rw [hu, ← character_neg h0 hm, hneg]; exact hRR (D.mem _ (mk_zero_zero_mem_extendedMonoid _ _)))
  have ha₀ : ((D.a₀, 0, 0) : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := ⟨D.a0_mem, fun _ => le_rfl⟩
  have hchiA : i (χ₀ a) = D.χ (D.a₀, 0, 0) ^ M * u ^ (-w₀) := by
    rw [hχ₀]; show D.χ aL = _
    rw [hkey, hm, character_nsmul h0 hm, character_zsmul h0 hm]
  have hig : i g ∈ Desingularization.LogRegularModels.radical R'' {D.χ (D.a₀, 0, 0)} := by
    have : i g ∈ Desingularization.LogRegularModels.radical R' {i g} := mem_radical_singleton_self hgR
    rw [D.bdry] at this
    exact mem_radical_of_le hRR this
  have hc0 : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R'' {i g} := by
    have : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R' {D.χ (D.a₀, 0, 0)} := mem_radical_singleton_self (D.mem _ ha₀)
    rw [← D.bdry] at this
    exact mem_radical_of_le hRR this
  have hcR : D.χ (D.a₀, 0, 0) ∈ R'' := hRR (D.mem _ ha₀)
  have h1 : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R'' {i (χ₀ a)} := by
    rw [mem_radical_singleton]
    refine ⟨hcR, M, u ^ w₀, hu2 _, ?_⟩
    rw [hchiA, ← mul_assoc, mul_comm (u ^ w₀), mul_assoc, ← zpow_add₀ (character_ne_zero D _), add_neg_cancel, zpow_zero,
      mul_one]
  have h2 : i (χ₀ a) ∈ Desingularization.LogRegularModels.radical R'' {D.χ (D.a₀, 0, 0)} := by
    rw [mem_radical_singleton]
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    have hr : D.χ (D.a₀, 0, 0) ^ M' * u ^ (-w₀) ∈ R'' := R''.mul_mem (R''.pow_mem hcR _) (hu2 _)
    refine ⟨by rw [hchiA]; exact R''.mul_mem (R''.pow_mem hcR _) (hu2 _), 1, _, hr, ?_⟩
    rw [pow_one, hchiA, pow_succ]; ring
  apply radical_singleton_eq_of_mem
  · exact mem_radical_comap_of_map_mem_radical i (Desingularization.LogResolution.Torification.TorificationPreservesGood.character_ne_zero hchar0.1 hchar0.2 a) (mem_radical_trans hig h1)
  · exact mem_radical_comap_of_map_mem_radical i hg0 (mem_radical_trans h2 hc0)

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

universe u

theorem torusBlowupGood_of_splitMonoidChartGood (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hMG : SplitMonoidChartGood k) (hHomogeneousLogCoordsExist : HomogeneousLogCoordinatesExist k) (hTCh : InvariantPartIsLogChart k) : TorusBlowupGood k := by
  intro K K' _ _ _ _ i μ E M c g hT R' hR' hG R'' hR''
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap k K').injective p
  have hB := localizationAxioms k
  obtain ⟨D⟩ := hHomogeneousLogCoordsExist i μ E M c g hT R' hR' hG
  obtain ⟨A₀, χ₀, hχ₀, hA₀, hsp₀, ⟨hPM₀, hU₀⟩, hR'B⟩ := hTCh i μ E M c g hT R' hR' D
  have hgR : i g ∈ R' := le_of_mem_spec hR' hT.g_mem
  obtain ⟨gl, hglp, hch, hR''A, hRR, hgood⟩ := exists_torificChart_isLogRegularFFinite p hB hMG torificationLatticeSplitting hT.pos hT.tr hT.top hgR D A₀ χ₀ hχ₀
    hA₀ hsp₀ hPM₀ hU₀ hR'B hR''
  exact ⟨hgood, isLogRegularFFinite_comap_of_torificChart hMG (gradedLocalChart_of_localizationAxioms k hB) torificationLatticeSplitting hT.pos hT.tr hT.top hgR hT.g_ne D A₀ χ₀ hχ₀ hA₀ hPM₀ hU₀
    gl hglp hch hR''A hRR⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
