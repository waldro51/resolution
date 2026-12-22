module

public import Desingularization.HahnEmbedding.AdditivePolynomialOre
public import Desingularization.HahnEmbedding.AlgebraicMatroidClosureField
public import Desingularization.HahnEmbedding.ConnectedSubgroupSup
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

section AutomorphismClosure

open Set Polynomial

namespace Desingularization.AbsorbingWords
universe u v

section
variable {κ : Type*} [Field κ]

theorem VectorGroupCharacters.le_span_coord_invariant_of_map_mem {V J Γ : Type*} [AddCommGroup V] [Module κ V] (co : J → V →ₗ[κ] κ)
    (hinj : ∀ w, (∀ j, co j w = 0) → w = 0) (hfin : ∀ w, {j | co j w ≠ 0}.Finite)
    (s : Γ → κ →+* κ) (t : Γ → V → V) (hco : ∀ g w j, co j (t g w) = s g (co j w))
    (N : Submodule κ V) (hN : ∀ g, ∀ w ∈ N, t g w ∈ N) :
    N ≤ Submodule.span κ {w | w ∈ N ∧ ∀ g j, s g (co j w) = co j w} := by
  have key : ∀ n : ℕ, ∀ w ∈ N, {j | co j w ≠ 0}.ncard = n → w ≠ 0 → ∃ u ∈ N, ∃ j, co j u = 1 ∧
      {j | co j u ≠ 0} ⊆ {j | co j w ≠ 0} ∧ ∀ g j, s g (co j u) = co j u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro w hw hn w0
    obtain ⟨j, hj⟩ : ∃ j, co j w ≠ 0 := by
      by_contra h; push Not at h; exact w0 (hinj w h)
    have h1 : co j ((co j w)⁻¹ • w) = 1 := by simp [hj]
    have h2 : {k | co k ((co j w)⁻¹ • w) ≠ 0} ⊆ {j | co j w ≠ 0} := fun k hk h => hk (by simp [h])
    have hu := N.smul_mem (co j w)⁻¹ hw
    generalize (co j w)⁻¹ • w = u at h1 h2 hu
    by_cases hf : ∀ g j, s g (co j u) = co j u
    · exact ⟨u, hu, j, h1, h2, hf⟩
    push Not at hf
    obtain ⟨g, k, hk⟩ := hf
    have h3 : {k | co k (t g u - u) ≠ 0} ⊆ {j | co j w ≠ 0} := fun k hk =>
      h2 fun h => hk (by simp [hco, h])
    have h4 : {k | co k (t g u - u) ≠ 0} ⊂ {j | co j w ≠ 0} :=
      (ssubset_iff_of_subset h3).2 ⟨j, hj, by simp [hco, h1]⟩
    obtain ⟨u', a, i, b, c, d⟩ := ih _ (hn ▸ ncard_lt_ncard h4 (hfin w)) _
      (N.sub_mem (hN g u hu) hu) rfl (fun h => hk (by
        have := congrArg (co k) h
        simpa [hco, sub_eq_zero] using this))
    exact ⟨u', a, i, b, c.trans h3, d⟩
  intro w hw
  generalize hn : {j | co j w ≠ 0}.ncard = n
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases w0 : w = 0
  · rw [w0]; exact zero_mem _
  obtain ⟨u, hu, j, h1, h2, h3⟩ := key _ w hw rfl w0
  have h4 : {k | co k (w - co j w • u) ≠ 0} ⊂ {j | co j w ≠ 0} := by
    refine (ssubset_iff_of_subset ?_).2 ⟨j, h2 (by simp [h1]), by simp [h1]⟩
    intro k hk h
    refine hk ?_
    have : co k u = 0 := by by_contra h'; exact h2 h' h
    simp [h, this]
  have := ih _ (hn ▸ ncard_lt_ncard h4 (hfin w)) (N.sub_mem hw (N.smul_mem (co j w) hu)) rfl
  have := add_mem this (Submodule.smul_mem _ (co j w) (Submodule.subset_span ⟨hu, h3⟩))
  simpa using this

end

section
variable (L : Type u) {κ : Type v} [Field L] [Field κ] [Algebra L κ]

noncomputable def autClosure (S : Set κ) : IntermediateField L κ :=
  IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S)

variable {L} {S : Set κ} {x : κ}

lemma mem_autClosure : x ∈ autClosure L S ↔ ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, σ x = x :=
  IntermediateField.mem_fixedField_iff _ _

lemma subset_autClosure : S ⊆ autClosure L S := fun _ hx => mem_autClosure.2 fun _ hσ => mem_fixingSubgroup_iff.1 hσ _ hx

lemma autClosure_mono {S' : Set κ} (h : S ⊆ S') : autClosure L S ≤ autClosure L S' :=
  fun _ hx => mem_autClosure.2 fun σ hσ => mem_autClosure.1 hx σ (mem_fixingSubgroup_of_subset hσ h)

lemma adjoin_le_autClosure : IntermediateField.adjoin L S ≤ autClosure L S :=
  IntermediateField.adjoin_le_iff.2 subset_autClosure

lemma mem_fixingSubgroup_autClosure_iff {σ : κ ≃ₐ[L] κ} :
    σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (autClosure L S : Set κ) ↔ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
  ⟨fun h => mem_fixingSubgroup_of_subset h subset_autClosure, fun h => mem_fixingSubgroup_iff.2 fun _ ha => mem_autClosure.1 ha σ h⟩

lemma mem_autClosure_of_pow_mem (p : ℕ) [Fact p.Prime] [CharP κ p] (x : κ) (h : x ^ p ∈ autClosure L S) : x ∈ autClosure L S :=
  mem_autClosure.2 fun σ hσ => frobenius_inj κ p (by
    rw [frobenius_def, frobenius_def, ← map_pow]; exact mem_autClosure.1 h σ hσ)

lemma restrictScalars_mem_fixingSubgroup {K : IntermediateField L κ} (τ : κ ≃ₐ[K] κ) (h : S ⊆ K) :
    τ.restrictScalars L ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
  mem_fixingSubgroup_iff.2 fun a ha => τ.commutes (⟨a, h ha⟩ : K)

lemma exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent [IsAlgClosed κ] {K : IntermediateField L κ} {ι : Type} [Finite ι]
    {x y : ι → κ} (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (K : Set κ), ∀ i, σ (x i) = y i := by
  obtain ⟨τ, hτ⟩ := AlgebraicClosureMatroid.exists_algEquiv_comp_eq (K := K) (R := MvPolynomial ι K) (κ := κ)
    (by rw [MvPolynomial.trdeg_of_isDomain]; simp)
    (MvPolynomial.aeval x) (MvPolynomial.aeval y) hx hy
  exact ⟨_, restrictScalars_mem_fixingSubgroup τ subset_rfl, fun i => by simpa using hτ (MvPolynomial.X i)⟩

lemma algebraicIndependent_add_algebraMap {K : Type*} [Field K] [Algebra K κ] {ι : Type*} {x : ι → κ}
    (hx : AlgebraicIndependent K x) (z : ι → K) :
    AlgebraicIndependent K fun i => x i + algebraMap K κ (z i) := by
  have e : (MvPolynomial.aeval fun i => x i + algebraMap K κ (z i) : MvPolynomial ι K →ₐ[K] κ) =
      (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (z i)) := by
    ext i; simp
  have e' : (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (z i) :
      MvPolynomial ι K →ₐ[K] MvPolynomial ι K).comp
        (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (z i)) = AlgHom.id _ _ := by
    ext i : 1; simp
  rw [AlgebraicIndependent, e]
  rw [AlgHom.coe_comp]
  exact Function.Injective.comp hx (Function.HasLeftInverse.injective
    ⟨_, fun P => (AlgHom.comp_apply _ _ P).symm.trans (DFunLike.congr_fun e' P)⟩)

lemma exists_mem_fixingSubgroup_apply_eq_add [IsAlgClosed κ] {K : IntermediateField L κ} {ι : Type} [Finite ι]
    {x z : ι → κ} (hx : AlgebraicIndependent K x) (hz : ∀ i, z i ∈ K) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (K : Set κ), ∀ i, σ (x i) = x i + z i :=
  exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent hx (algebraicIndependent_add_algebraMap hx fun i => ⟨z i, hz i⟩)

lemma exists_mem_fixingSubgroup_apply_eq_add_of_transcendental [IsAlgClosed κ] {K : IntermediateField L κ} {x z : κ}
    (hx : Transcendental K x) (hz : z ∈ K) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (K : Set κ), σ x = x + z := by
  obtain ⟨σ, h, e⟩ := exists_mem_fixingSubgroup_apply_eq_add (ι := Unit) (x := fun _ => x) (z := fun _ => z)
    (algebraicIndependent_unique_type_iff.2 hx) fun _ => hz
  exact ⟨σ, h, e ()⟩

theorem mem_autClosure_iff_exists_pow_mem_adjoin [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] :
    x ∈ autClosure L S ↔ ∃ j : ℕ, x ^ p ^ j ∈ IntermediateField.adjoin L S := by
  constructor
  · intro hx
    set K := IntermediateField.adjoin L S
    have hS : S ⊆ K := IntermediateField.subset_adjoin L S
    have ha : IsAlgebraic K x := by
      by_contra h
      obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental h (one_mem K)
      rw [mem_autClosure.1 hx σ (mem_fixingSubgroup_of_subset hσ hS)] at e
      simp at e
    have hi := ha.isIntegral
    have hr : ∀ y ∈ (minpoly K x).aroots κ, y = x := by
      intro y hy
      have hy' := (mem_aroots.1 hy).2
      have : Fact (Irreducible (minpoly K x)) := ⟨minpoly.irreducible hi⟩
      have : Module.Finite K (AdjoinRoot (minpoly K x)) :=
        (AdjoinRoot.powerBasis (minpoly.ne_zero hi)).finite
      obtain ⟨τ, hτ⟩ := AlgebraicClosureMatroid.exists_algEquiv_comp_eq (K := K) (R := AdjoinRoot (minpoly K x)) (κ := κ)
        (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)
        (AdjoinRoot.liftAlgHom _ (Algebra.ofId K κ) x (minpoly.aeval K x))
        (AdjoinRoot.liftAlgHom _ (Algebra.ofId K κ) y hy')
        (RingHom.injective _) (RingHom.injective _)
      have h1 := hτ (AdjoinRoot.root _)
      erw [AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root] at h1
      exact h1.symm.trans (mem_autClosure.1 hx _ (restrictScalars_mem_fixingSubgroup τ hS))
    have : CharP K p := (algebraMap K κ).charP (algebraMap K κ).injective p
    have h1 : (minpoly K x).natSepDegree = 1 := by
      classical
      rw [natSepDegree_eq_of_isAlgClosed κ, Finset.card_eq_one]
      refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => hr y (by simpa using hy)⟩⟩
      simp [minpoly.ne_zero hi, minpoly.aeval]
    obtain ⟨j, y, hy⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 h1
    exact ⟨j, hy ▸ y.2⟩
  · rintro ⟨j, hj⟩
    replace hj := adjoin_le_autClosure hj
    induction j with
    | zero => simpa using hj
    | succ j ih => exact ih (mem_autClosure_of_pow_mem p _ (by rwa [← pow_mul, ← pow_succ]))

lemma transcendental_closureField_of_notMem_closure (h : x ∉ (AlgebraicIndependent.matroid L κ).closure S) :
    Transcendental (AlgebraicClosureMatroid.closureField L S) x := fun ha => h (by
  have := (AlgebraicClosureMatroid.closure_closureField (κ₀ := L) S ∅).subset (AlgebraicClosureMatroid.mem_closure_iff_isAlgebraic_adjoin.2
    (ha.extendScalars fun a b h => (algebraMap _ κ).injective (congrArg Subtype.val h)))
  simpa using this)

theorem autClosure_subset_closure [IsAlgClosed κ] :
    (autClosure L S : Set κ) ⊆ (AlgebraicIndependent.matroid L κ).closure S := by
  intro x hx
  by_contra h
  obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental (transcendental_closureField_of_notMem_closure h) (one_mem _)
  rw [mem_autClosure.1 hx σ (mem_fixingSubgroup_of_subset hσ (by
    rw [AlgebraicClosureMatroid.coe_closureField]; exact subset_closure_of_subset rfl subset_rfl))] at e
  simp at e

theorem autClosure_eq_of_isFiniteRankFlat [IsAlgClosed κ] {B : Set κ} (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) :
    (autClosure L B : Set κ) = B :=
  subset_antisymm (autClosure_subset_closure.trans hB.closure_eq.subset) subset_autClosure

theorem eq_span_coeffsMem_autClosure_of_invariant {ι : Type*} [Finite ι] (S : Set κ) (N : Submodule κ (ι → κ[X]))
    (hN : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ χ ∈ N,
      (fun i => (χ i).map (σ : κ →+* κ)) ∈ N) :
    N = Submodule.span κ {χ | χ ∈ N ∧ ∀ i, CoeffsMem (autClosure L S : Set κ) (χ i)} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ h => h.1)
  refine (VectorGroupCharacters.le_span_coord_invariant_of_map_mem (J := ι × ℕ) (Γ := fixingSubgroup (κ ≃ₐ[L] κ) S)
    (fun j => (lcoeff κ j.2).comp (LinearMap.proj (φ := fun _ : ι => κ[X]) j.1)) ?_ ?_ (fun σ => (σ.1 : κ →+* κ))
    (fun σ χ i => (χ i).map (σ.1 : κ →+* κ)) ?_ N fun σ => hN σ.1 σ.2).trans
    (Submodule.span_mono fun χ h => ⟨h.1, fun i k => mem_autClosure.2 fun σ hσ => by simpa using h.2 ⟨σ, hσ⟩ (i, k)⟩)
  · intro w h; ext i k; exact h (i, k)
  · intro w
    refine (finite_iUnion fun i => ((w i).support.finite_toSet.image (Prod.mk i))).subset ?_
    rintro ⟨i, k⟩ h
    exact mem_iUnion.2 ⟨i, k, by simpa using h, rfl⟩
  · intro g w j; simp

theorem exists_ne_zero_coeffsMem_autClosure_of_invariant {ι : Type*} [Finite ι] (S : Set κ) (N : Submodule κ (ι → κ[X]))
    (hN : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ χ ∈ N,
      (fun i => (χ i).map (σ : κ →+* κ)) ∈ N) (h0 : N ≠ ⊥) :
    ∃ χ ∈ N, χ ≠ 0 ∧ ∀ i, CoeffsMem (autClosure L S : Set κ) (χ i) := by
  by_contra h
  refine h0 ((eq_span_coeffsMem_autClosure_of_invariant S N hN).trans (Submodule.span_eq_bot.2 fun χ hχ => ?_))
  by_contra h'
  exact h ⟨χ, hχ.1, h', hχ.2⟩

end

end Desingularization.AbsorbingWords

end AutomorphismClosure

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v

section
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {A B S : Set κ} {H K : Subgroup G}
  {G' : Type*} [Group G'] [MulDistribMulAction Γ G']

lemma map_typeRatioSubgroup (f : G →* G') (hf : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x) (g : G) :
    (typeRatioSubgroup Γ B g).map f = typeRatioSubgroup Γ B (f g) := by
  rw [typeRatioSubgroup, MonoidHom.map_closure, typeRatioSubgroup]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, by rw [map_mul, map_inv, hf σ hσ, hf τ hτ]⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩, by rw [map_mul, map_inv, hf σ hσ, hf τ hτ]⟩

theorem IsConnected.map (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hH : IsConnected Γ M H)
    (fS : M.IsRkFinite S) (f : G →* G')
    (hf : ∀ σ ∈ fixingSubgroup Γ S, ∀ x, f (σ • x) = σ • f x) : IsConnected Γ M (H.map f) := by
  obtain ⟨B, hB, hSB, g, rfl⟩ := exists_isConnectedOver_superset hG hF hH fS
  exact ⟨B, f g, hB, map_typeRatioSubgroup f (fun σ hσ => hf σ (mem_fixingSubgroup_of_subset hσ hSB)) g⟩

lemma relRankNat_map_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) {n' : ℕ} (hF' : HasBoundedRankSupport Γ M G' n')
    (fB : M.IsRkFinite B) (f : G → G')
    (hf : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x) (x : G) :
    relRankNat Γ M B (f x) ≤ relRankNat Γ M B x :=
  relRkNat_le_relRkNat_of_subset_closure (isRkFinite_leastSupport hG hF x) fB (subset_closure_of_subset hG.ground subset_rfl)
    (leastSupport_subset_closure hG hF' ((isRkFinite_leastSupport hG hF x).union fB) (supports_iff_forall_mem_fixingSubgroup.2 fun σ hσ => by
      rw [← hf σ (mem_fixingSubgroup_of_subset hσ subset_union_right),
        smul_eq_self_of_leastSupport_subset hG hF hσ subset_union_left]))

theorem IsConnected.dim_map_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) {n' : ℕ}
    (hF' : HasBoundedRankSupport Γ M G' n') (hH : IsConnected Γ M H) (fS : M.IsRkFinite S) (f : G →* G')
    (hf : ∀ σ ∈ fixingSubgroup Γ S, ∀ x, f (σ • x) = σ • f x) :
    infSupRelRank Γ M (H.map f) ≤ infSupRelRank Γ M H := by
  obtain ⟨B, hB, hSB, o⟩ := exists_isConnectedOver_superset hG hF hH fS
  have hf' : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x :=
    fun σ hσ => hf σ (mem_fixingSubgroup_of_subset hσ hSB)
  have o' : IsConnectedOver Γ B (H.map f) := by
    obtain ⟨g, rfl⟩ := o
    exact ⟨f g, map_typeRatioSubgroup f hf' g⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := o'.exists_isGeneric hG hF' hB
  refine e ▸ le_trans ?_ (o.relRank_le_dim hG hF hB hx)
  rw [← cast_relRankNat hG hF' hB.isRkFinite, ← cast_relRankNat hG hF hB.isRkFinite]
  exact_mod_cast relRankNat_map_le hG hF hF' hB.isRkFinite f hf' x

lemma identityComponent_le (S : Subgroup G) : identityComponent Γ M S ≤ S := sSup_le fun _ h => h.2

lemma IsConnected.le_identityComponent (hH : IsConnected Γ M H) (h : H ≤ K) : H ≤ identityComponent Γ M K := le_sSup ⟨hH, h⟩

lemma identityComponent_mono (h : H ≤ K) : identityComponent Γ M H ≤ identityComponent Γ M K :=
  sSup_le_sSup fun _ h' => ⟨h'.1, h'.2.trans h⟩

theorem isConnected_identityComponent (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (S : Subgroup G) :
    IsConnected Γ M (identityComponent Γ M S) := (sSupConnectedSubgroups κ Γ M hG G n hF
      {H | IsConnected Γ M H ∧ H ≤ S} fun _ h => h.1).1

lemma typeRatioSubgroup_le_of_stable (hK : ∀ σ ∈ fixingSubgroup Γ B, ∀ x ∈ K, σ • x ∈ K) {g : G} (hg : g ∈ K) :
    typeRatioSubgroup Γ B g ≤ K := by
  refine typeRatioSubgroup_le ?_
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  exact mul_mem (hK σ hσ g hg) (inv_mem (hK τ hτ g hg))

theorem smul_mul_inv_mem_identityComponent (hB : IsFiniteRankFlat M B)
    (hK : ∀ σ ∈ fixingSubgroup Γ B, ∀ x ∈ K, σ • x ∈ K) {g : G} (hg : g ∈ K) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ B) : σ • g * g⁻¹ ∈ identityComponent Γ M K :=
  IsConnected.le_identityComponent ⟨B, g, hB, rfl⟩ (typeRatioSubgroup_le_of_stable hK hg)
    (mul_inv_mem_typeRatioSubgroup ⟨σ, hσ, rfl⟩ (mem_fixingOrbit_self _ _))

lemma smul_mem_typeRatioSubgroup_smul (σ : Γ) (A : Set κ) (g : G) {x : G} (hx : x ∈ typeRatioSubgroup Γ A g) :
    σ • x ∈ typeRatioSubgroup Γ (σ • A) (σ • g) := by
  have key : ∀ y ∈ fixingOrbit Γ A g, σ • y ∈ fixingOrbit Γ (σ • A) (σ • g) := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨σ * τ * σ⁻¹, mem_fixingSubgroup_iff.2 ?_, by simp [mul_smul]⟩
    rintro _ ⟨a, ha, rfl⟩
    simp [mul_smul, mem_fixingSubgroup_iff.1 hτ a ha]
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [smul_mul', smul_inv']
    exact mul_inv_mem_typeRatioSubgroup (key a ha) (key b hb)
  | one => rw [smul_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [smul_mul']; exact mul_mem hx hy
  | inv x _ hx => rw [smul_inv']; exact inv_mem hx

theorem smul_mem_identityComponent (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) {σ : Γ} (hK : ∀ x ∈ K, σ • x ∈ K)
    {x : G} (hx : x ∈ identityComponent Γ M K) : σ • x ∈ identityComponent Γ M K := by
  obtain ⟨A, g, hA, e⟩ := isConnected_identityComponent hG hF K
  refine IsConnected.le_identityComponent ⟨_, _, hG.isFiniteRankFlat_smul σ hA, rfl⟩ (fun y hy => ?_)
    (smul_mem_typeRatioSubgroup_smul σ A g (e ▸ hx))
  have := smul_mem_typeRatioSubgroup_smul σ⁻¹ _ _ hy
  rw [inv_smul_smul, inv_smul_smul, ← e] at this
  simpa using hK _ (identityComponent_le K this)

theorem IsConnected.le_of_finite_cosets_cover (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hH : IsConnected Γ M H)
    (fS : M.IsRkFinite S) (hK : ∀ σ ∈ fixingSubgroup Γ S, ∀ x ∈ K, σ • x ∈ K) {F : Set G}
    (fF : F.Finite) (h : ∀ x ∈ H, ∃ k ∈ K, ∃ f ∈ F, x = k * f) : H ≤ K := by
  obtain ⟨B, hB, hSB, o⟩ := exists_isConnectedOver_superset hG hF hH (fS.union (isRkFinite_biUnion_leastSupport hG hF fF))
  obtain ⟨x, hx⟩ := o.exists_isGeneric hG hF hB
  obtain ⟨k, hk, f, hf, rfl⟩ := h x hx.1
  rw [← o.typeRatioSubgroup_eq_of_isGeneric hG hF hB hx]
  refine typeRatioSubgroup_le ?_
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  have s : leastSupport Γ M f ⊆ B :=
    ((subset_biUnion_of_mem (u := fun h => leastSupport Γ M h) hf).trans subset_union_right).trans hSB
  have s' : S ⊆ B := subset_union_left.trans hSB
  rw [smul_mul', smul_mul', smul_eq_self_of_leastSupport_subset hG hF hσ s, smul_eq_self_of_leastSupport_subset hG hF hτ s]
  simpa [mul_assoc] using mul_mem (hK σ (mem_fixingSubgroup_of_subset hσ s') k hk)
    (inv_mem (hK τ (mem_fixingSubgroup_of_subset hτ s') k hk))

end

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] {ι : Type*}

@[simp] lemma smul_toAdd_apply (σ : κ ≃ₐ[L] κ) (z : Multiplicative (ι → κ)) (i : ι) :
    (σ • z).toAdd i = σ (z.toAdd i) := rfl

lemma ext_of_toAdd_apply {x y : Multiplicative (ι → κ)} (h : ∀ i, x.toAdd i = y.toAdd i) : x = y :=
  Multiplicative.toAdd.injective (funext h)

lemma eRk_range_le_card [Fintype ι] (z : ι → κ) :
    (AlgebraicIndependent.matroid L κ).eRk (range z) ≤ Fintype.card ι := by
  refine ((AlgebraicIndependent.matroid L κ).eRk_le_encard _).trans ?_
  rw [← image_univ]
  exact (encard_image_le _ _).trans (by simp)

lemma isRkFinite_range_of_finite [Finite ι] (z : ι → κ) :
    (AlgebraicIndependent.matroid L κ).IsRkFinite (range z) :=
  (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range z)

lemma supports_of_range_subset (z : Multiplicative (ι → κ)) {S : Set κ} (h : range z.toAdd ⊆ S) :
    MulAction.Supports (κ ≃ₐ[L] κ) S z :=
  supports_iff_forall_mem_fixingSubgroup.2 fun _ hσ => ext_of_toAdd_apply fun i => mem_fixingSubgroup_iff.1 hσ _ (h ⟨i, rfl⟩)

theorem hasBoundedRankSupport_pi [Fintype ι] : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
    (Multiplicative (ι → κ)) (Fintype.card ι) :=
  fun z => ⟨(AlgebraicIndependent.matroid L κ).closure (range z.toAdd),
    (AlgebraicIndependent.matroid L κ).isFlat_closure _,
    by rw [Matroid.eRk_closure_eq]; exact eRk_range_le_card _,
    supports_of_range_subset z (subset_closure_of_subset rfl subset_rfl)⟩

theorem leastSupport_pi_eq [IsAlgClosed κ] [Finite ι] (z : Multiplicative (ι → κ)) :
    leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) z =
      (AlgebraicIndependent.matroid L κ).closure (range z.toAdd) := by
  refine subset_antisymm (sInter_subset_of_mem ⟨isFiniteRankFlat_closure (isRkFinite_range_of_finite _),
    supports_of_range_subset z (subset_closure_of_subset rfl subset_rfl)⟩) (subset_sInter fun A hA => ?_)
  rw [← hA.1.closure_eq]
  refine Matroid.closure_subset_closure _ ?_
  rintro _ ⟨i, rfl⟩
  rw [← autClosure_eq_of_isFiniteRankFlat hA.1]
  exact mem_autClosure.2 fun σ hσ => congrArg (fun y => y.toAdd i) (supports_iff_forall_mem_fixingSubgroup.1 hA.2 σ hσ)

theorem relRank_pi_eq [IsAlgClosed κ] [Finite ι] (A : Set κ) (z : Multiplicative (ι → κ)) :
    relRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) A z =
      (AlgebraicIndependent.matroid L κ).eRk (range z.toAdd ∪ A) -
        (AlgebraicIndependent.matroid L κ).eRk A := by
  simp [relRank, leastSupport_pi_eq]

lemma exists_notMem_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {S : Set κ} (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) :
    ∃ t, t ∉ (AlgebraicIndependent.matroid L κ).closure S := by
  by_contra h
  push Not at h
  exact hinf (fS.closure.subset fun t _ => h t)

theorem isConnected_top [IsAlgClosed κ] [Finite ι]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) :
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) := by
  classical
  have := Fintype.ofFinite ι
  have hG := algebraicMatroidGeometry L κ hinf
  have h := isConnected_identityComponent hG (hasBoundedRankSupport_pi (ι := ι)) ⊤
  suffices e : identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) = ⊤ by rwa [e] at h
  refine top_le_iff.1 fun z _ => ?_
  have e : z = ∏ i, Multiplicative.ofAdd (Pi.single i (z.toAdd i)) := by
    rw [← ofAdd_sum, Finset.univ_sum_single]; rfl
  rw [e]
  refine prod_mem fun i _ => ?_
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite {z.toAdd i} :=
    (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton _)
  obtain ⟨t, ht⟩ := exists_notMem_closure hinf fS
  obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental (z := z.toAdd i) (transcendental_closureField_of_notMem_closure ht)
    (by rw [← SetLike.mem_coe, AlgebraicClosureMatroid.coe_closureField]; exact subset_closure_of_subset rfl subset_rfl rfl)
  rw [AlgebraicClosureMatroid.coe_closureField] at hσ
  have := smul_mul_inv_mem_identityComponent (K := ⊤) (isFiniteRankFlat_closure fS) (fun _ _ _ _ => trivial)
    (g := Multiplicative.ofAdd (Pi.single i t : ι → κ)) trivial hσ
  convert this using 1
  refine ext_of_toAdd_apply fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [e]
  · simp [hj]

theorem isConnected_range [IsAlgClosed κ] [Finite ι]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {S : Set κ}
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {G : Type*} [Group G]
    [MulDistribMulAction (κ ≃ₐ[L] κ) G]
    (f : Multiplicative (ι → κ) →* G)
    (hf : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (σ • x) = σ • f x) :
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) f.range := by
  have := Fintype.ofFinite ι
  rw [MonoidHom.range_eq_map]
  exact (isConnected_top hinf).map (algebraicMatroidGeometry L κ hinf) hasBoundedRankSupport_pi fS f hf

lemma exists_isRkFinite_coeffsMem [Finite ι] (χ : ι → κ[X]) :
    ∃ S : Set κ, (AlgebraicIndependent.matroid L κ).IsRkFinite S ∧ ∀ i, CoeffsMem S (χ i) := by
  refine ⟨⋃ i, insert 0 ((χ i).coeffs : Set κ),
    (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
    (finite_iUnion fun i => (Finset.finite_toSet _).insert 0), fun i k => mem_iUnion.2 ⟨i, ?_⟩⟩
  by_cases h : (χ i).coeff k = 0
  · simp [h]
  · exact Or.inr (coeff_mem_coeffs h)

end

end Desingularization.AbsorbingWords
