module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section CompositionExpansionRename

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {K : Type u} [Field K]

lemma coeff_mapDomain_renameVars {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K)
    (d₀ : σ →₀ ℕ) : coeff (Finsupp.mapDomain e d₀) (renameVars e F) = coeff d₀ F := by
  classical
  have h : ∃ d₁ : σ →₀ ℕ, Finsupp.mapDomain e d₁ = Finsupp.mapDomain e d₀ := ⟨d₀, rfl⟩
  show (if h : _ then _ else _) = _
  rw [dif_pos h]
  exact congrArg (fun d => coeff d F) (Finsupp.mapDomain_injective he h.choose_spec)

lemma coeff_renameVars_eq_zero_of_not_mem_range {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K)
    (d : σ' →₀ ℕ) (hd : d ∉ Set.range (Finsupp.mapDomain e)) : coeff d (renameVars e F) = 0 := by
  classical
  show (if h : _ then _ else _) = _
  rw [dif_neg]
  rintro ⟨d₀, h⟩
  exact hd ⟨d₀, h⟩

lemma renameVars_eq_rename {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) :
    haveI := Filter.tendstoCofinite_of_injective he
    renameVars e F = rename e F := by
  have := Filter.tendstoCofinite_of_injective he
  ext d
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d₀, rfl⟩ := hd
    rw [coeff_mapDomain_renameVars he]
    have : Finsupp.mapDomain e d₀ = Finsupp.embDomain ⟨e, he⟩ d₀ := by
      rw [Finsupp.embDomain_eq_mapDomain]; rfl
    rw [this]
    exact (coeff_embDomain_rename (R := K) ⟨e, he⟩ F d₀).symm
  · rw [coeff_renameVars_eq_zero_of_not_mem_range e F d hd, coeff_rename_eq_zero _ _ hd]

end

section
variable {K : Type u} [Field K]

lemma sumFinsuppEquivProdFinsupp_mapDomain_sumMap {σ₁ σ₂ τ₁ τ₂ : Type} (e₁ : σ₁ → τ₁) (e₂ : σ₂ → τ₂) (a : (σ₁ ⊕ σ₂) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.map e₁ e₂) a) =
      (Finsupp.mapDomain e₁ (Finsupp.sumFinsuppEquivProdFinsupp a).1,
        Finsupp.mapDomain e₂ (Finsupp.sumFinsuppEquivProdFinsupp a).2) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => ext <;> simp
  | add x y hx hy =>
    ext z
    · have a := congrArg (fun p => p.1 z) hx
      have b := congrArg (fun p => p.1 z) hy
      simp only [Finsupp.fst_sumFinsuppEquivProdFinsupp] at a b ⊢
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, a, b, ← Finsupp.add_apply, ← Finsupp.mapDomain_add]
      congr 2
      ext w; simp
    · have a := congrArg (fun p => p.2 z) hx
      have b := congrArg (fun p => p.2 z) hy
      simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp] at a b ⊢
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, a, b, ← Finsupp.add_apply, ← Finsupp.mapDomain_add]
      congr 2
      ext w; simp
  | single x n =>
    cases x <;> ext <;> simp [Finsupp.mapDomain_single, Finsupp.single_apply]

lemma compExpansion_eq_renameVars_of_map_eq_C {σ₁ σ₂ : Type} (t₁ : K → MvPowerSeries σ₁ K) (t₂ : K → MvPowerSeries σ₂ K) (y : K)
    (z₁ : t₁ 0 = 0) (h₂ : t₂ y = C y) : compExpansion t₁ t₂ y = renameVars Sum.inl (t₁ y) := by
  classical
  ext d
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂))
  · obtain ⟨d₀, rfl⟩ := hd
    rw [coeff_mapDomain_renameVars Sum.inl_injective]
    have : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) d₀) = (d₀, 0) := by
      ext x <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp _).1 (t₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp _).2 (t₂ y))) = _
    rw [this, h₂]
    simp
  · rw [coeff_renameVars_eq_zero_of_not_mem_range _ _ _ hd]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (t₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (t₂ y))) = 0
    rw [h₂, coeff_C, if_neg, z₁, map_zero]
    intro h0
    apply hd
    refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp d).1, ?_⟩
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    ext x
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · have := congrArg (fun p => p x) h0
      simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.coe_zero, Pi.zero_apply] at this
      simp [Finsupp.mapDomain_of_notMem_range, this]

end

section
variable {K K' : Type u} [Field K] [Field K']

lemma renameVars_C {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (x : K) :
    renameVars e (C x : MvPowerSeries σ K) = C x := by
  have := Filter.tendstoCofinite_of_injective he
  rw [renameVars_eq_rename he, rename_C]

lemma compExpansion_map_renameVars {σ₁ σ₂ τ₁ τ₂ : Type} (i : K →+* K') {e₁ : σ₁ → τ₁} {e₂ : σ₂ → τ₂}
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (t₁ : K → MvPowerSeries σ₁ K) (t₂ : K → MvPowerSeries σ₂ K)
    (t₁' : K' → MvPowerSeries τ₁ K') (t₂' : K' → MvPowerSeries τ₂ K') (z₁ : t₁' 0 = 0)
    (H₁ : ∀ g, t₁' (i g) = renameVars e₁ (map i (t₁ g))) (H₂ : ∀ g, t₂' (i g) = renameVars e₂ (map i (t₂ g))) (f : K) :
    compExpansion t₁' t₂' (i f) = renameVars (Sum.map e₁ e₂) (map i (compExpansion t₁ t₂ f)) := by
  classical
  have hS : Function.Injective (Sum.map e₁ e₂) := Sum.map_injective.mpr ⟨h₁, h₂⟩
  ext d
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (t₁' (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (t₂' (i f)))) = _
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain (Sum.map e₁ e₂))
  · obtain ⟨a, rfl⟩ := hd
    rw [coeff_mapDomain_renameVars hS, coeff_map, sumFinsuppEquivProdFinsupp_mapDomain_sumMap, H₂, coeff_mapDomain_renameVars h₂, coeff_map, H₁,
      coeff_mapDomain_renameVars h₁, coeff_map]
    rfl
  · rw [coeff_renameVars_eq_zero_of_not_mem_range _ _ _ hd]
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ∈ Set.range (Finsupp.mapDomain e₂)
    · obtain ⟨a2, ha2⟩ := h2
      rw [← ha2, H₂, coeff_mapDomain_renameVars h₂, coeff_map, H₁]
      by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 ∈ Set.range (Finsupp.mapDomain e₁)
      · obtain ⟨a1, ha1⟩ := h1
        exfalso
        apply hd
        refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (a1, a2), ?_⟩
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        rw [sumFinsuppEquivProdFinsupp_mapDomain_sumMap, Equiv.apply_symm_apply, ha1, ha2]
      · exact coeff_renameVars_eq_zero_of_not_mem_range _ _ _ h1
    · rw [H₂, coeff_renameVars_eq_zero_of_not_mem_range _ _ _ h2, z₁, map_zero]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming

end CompositionExpansionRename

section WordExpansionRename

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma dominates_comap (i : K →ₐ[k] K') {R : Subalgebra k K} {z' : Subalgebra k K'}
    (h : Dominates z' (R.map i)) : Dominates (z'.comap i) R := by
  refine ⟨fun f hf => h.1 ⟨f, hf, rfl⟩, ?_⟩
  rintro f ⟨hfR, hfu⟩
  have hmem : i f ∈ R.map i := ⟨f, hfR, rfl⟩
  have hn : i f ∈ nonUnitsIn (R.map i) := by
    refine ⟨hmem, ?_⟩
    rintro ⟨-, h0, ⟨g, hg, hgi⟩⟩
    apply hfu
    have hf0 : f ≠ 0 := fun e => h0 (by simp [e])
    refine ⟨hfR, hf0, ?_⟩
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      exact hgi.trans (map_inv₀ i f).symm
    exact this ▸ hg
  obtain ⟨h1, h2⟩ := h.2 hn
  refine ⟨h1, ?_⟩
  rintro ⟨hf0', hf0, hinv⟩
  apply h2
  refine ⟨h1, fun e => hf0 (i.toRingHom.injective (by simpa using e)), ?_⟩
  have : i f⁻¹ = (i f)⁻¹ := map_inv₀ i f
  rw [← this]
  exact hinv

lemma presentationsAt_mono {V : BirationalSpace k K} (M : PresentationFamily V) {R R' : Subalgebra k K} (h : Dominates R' R)
    {p : LocalPresentation k K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, dominates_trans h hd⟩

lemma exists_injective_renameVars_of_inducesFixingVariables {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') :
    ∃ e : Fin p.N → Fin p'.N, Function.Injective e ∧ ∀ f, p'.τ (i f) = renameVars e (map i.toRingHom (p.τ f)) := by
  obtain ⟨⟨hN, -, -, hc⟩, -⟩ := h
  refine ⟨Fin.cast hN.symm, Fin.cast_injective _, fun f => ?_⟩
  ext d
  have hd : d = Finsupp.mapDomain (Fin.cast hN.symm) (Finsupp.equivMapDomain (finCongr hN) d) := by
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have : (Fin.cast hN.symm ∘ ⇑(finCongr hN)) = id := by funext x; simp
    rw [this, Finsupp.mapDomain_id]
  obtain ⟨hf, e⟩ := hc ⟨f, trivial⟩ d
  conv_rhs => rw [hd, coeff_mapDomain_renameVars (Fin.cast_injective _), coeff_map]
  exact e

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_wordExpansion_renameVars_of_liftsFamilies {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {V : BirationalSpace k K} {V' : BirationalSpace k K'}
    (R : Subalgebra k K) (z' : Subalgebra k K') (hz' : z' ∈ V') (hd : Dominates (z'.comap i) R) :
    ∀ (M : List (PresentationFamily V)) (M' : List (PresentationFamily V')) (l₀ : List (LocalPresentation k K)), LiftsFamilies i v M M' →
      List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) M l₀ →
      ∃ l₀' : List (LocalPresentation k K'), List.Forall₂ (fun (m' : PresentationFamily V') p' => p' ∈ m'.presentationsAt z') M' l₀' ∧
        ∃ e : (wordExpansion l₀).σ → (wordExpansion l₀').σ, Function.Injective e ∧
          (∀ f, (wordExpansion l₀').τ (i f) = renameVars e (map i.toRingHom ((wordExpansion l₀).τ f))) ∧
          ∀ a, (wordExpansion l₀').τ (v a) = C (v a) := by
  intro M M' l₀ hL hF
  induction hL generalizing l₀ with
  | nil =>
    cases hF
    refine ⟨[], List.Forall₂.nil, (id : Empty → Empty), fun _ _ h => h, fun f => ?_, fun a => rfl⟩
    show C (i f) = renameVars (id : Empty → Empty) (map i.toRingHom (C f))
    rw [map_C, renameVars_C (e := (id : Empty → Empty)) Function.injective_id]
    rfl
  | @cons m m' M M' hmm' _ ih =>
    cases hF with
    | cons hp hF' =>
      rename_i p l₀
      obtain ⟨p', hp', hind⟩ := (hmm' z' hz').2 p (presentationsAt_mono m hd hp)
      obtain ⟨l₀', h', e, he, h1, h2⟩ := ih l₀ hF'
      obtain ⟨e₀, he₀, hτ⟩ := exists_injective_renameVars_of_inducesFixingVariables i v hind
      refine ⟨p' :: l₀', List.Forall₂.cons hp' h', (Sum.map e₀ e : Fin p.N ⊕ (wordExpansion l₀).σ → Fin p'.N ⊕ (wordExpansion l₀').σ),
        Sum.map_injective.mpr ⟨he₀, he⟩, fun f => ?_, fun a => ?_⟩
      · show compExpansion p'.τ (wordExpansion l₀').τ (i f) = renameVars (Sum.map e₀ e) (map i.toRingHom (compExpansion p.τ (wordExpansion l₀).τ f))
        exact compExpansion_map_renameVars i.toRingHom he₀ he p.τ (wordExpansion l₀).τ p'.τ (wordExpansion l₀').τ (map_zero _) hτ h1 f
      · show compExpansion p'.τ (wordExpansion l₀').τ (v a) = C (v a)
        rw [compExpansion_eq_renameVars_of_map_eq_C _ _ _ (map_zero _) (h2 a), hind.2 a, renameVars_C Sum.inl_injective]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming

end WordExpansionRename

section TorusExpansionCube

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

lemma isUnit_prod_one_add_X_pow (L : Type*) [Field L] {n : ℕ} (a : Fin n → ℕ) :
    IsUnit (∏ b : Fin n, ((1 : MvPowerSeries (Fin n) L) + X b) ^ a b) := by
  apply isUnit_iff_constantCoeff.mpr
  simp [map_prod]

lemma rename_map_prod_one_add_X_pow {L L' : Type*} [Field L] [Field L'] (i : L →+* L') {n m : ℕ} {e : Fin n → Fin m}
    (he : Function.Injective e) (a : Fin n → ℕ) (a' : Fin m → ℕ) (h1 : ∀ c, a' (e c) = a c)
    (h0 : ∀ b ∉ Set.range e, a' b = 0) :
    haveI := Filter.tendstoCofinite_of_injective he
    rename e (map i (∏ b : Fin n, ((1 : MvPowerSeries (Fin n) L) + X b) ^ a b)) =
      ∏ b : Fin m, ((1 : MvPowerSeries (Fin m) L') + X b) ^ a' b := by
  have := Filter.tendstoCofinite_of_injective he
  simp only [map_prod, map_pow, map_add, map_one, map_X, rename_X]
  exact Fintype.prod_of_injective e he _ _ (fun b hb => by rw [h0 b hb, pow_zero]) (fun c => by rw [h1])

lemma ringHom_ext_of_torusGrading {k K : Type u} [Field k] [Field K] [Algebra k K] {L : Type*} [CommRing L] {j : ℕ}
    (G : TorusGrading k K j) (φ ψ : K →+* L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : φ = ψ := by
  have hS : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := fun x hx =>
    Submodule.iSup_induction _ (motive := fun x => φ x = ψ x) hx h (by simp)
      (fun x y hx hy => by simp [hx, hy])
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have h1 : φ b⁻¹ * φ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  have h2 : φ b * ψ b⁻¹ = 1 := by rw [hS b hb, ← map_mul, mul_inv_cancel₀ hb0, map_one]
  have h3 : φ b⁻¹ = ψ b⁻¹ := left_inv_eq_right_inv h1 h2
  rw [div_eq_mul_inv, map_mul, map_mul, h3, hS a ha]

section
variable {k : Type u} [Field k]

theorem exists_torus_expansion_of_isCube (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ)
    (hc : IsCube A B i v N) :
    ∃ (e₀ : Fin A.c.tor.N → Fin B.c.tor.N) (s : ι → Fin B.c.tor.N), Function.Injective e₀ ∧
      Function.Injective s ∧ (∀ x a, e₀ x ≠ s a) ∧
      (∀ f, B.c.tor.τ (i f) = renameVars e₀ (map i.toRingHom (A.c.tor.τ f))) ∧
      ∀ a, B.c.tor.τ (v a) = C (v a) * (1 + X (s a)) := by
  classical
  obtain ⟨σ, hwt⟩ := hc.wt
  obtain ⟨-, -, hA, hτA⟩ := A.c.isTor
  obtain ⟨-, -, hB, hτB⟩ := B.c.isTor
  let e₀ : Fin A.c.tor.N → Fin B.c.tor.N := fun c => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA c)))
  let s : ι → Fin B.c.tor.N := fun a => Fin.cast hB.symm (σ.symm (Sum.inr a))
  have he₀ : Function.Injective e₀ := fun x y h =>
    Fin.cast_injective _ (Sum.inl_injective (σ.symm.injective (Fin.cast_injective _ h)))
  have hs : Function.Injective s := fun x y h =>
    Sum.inr_injective (σ.symm.injective (Fin.cast_injective _ h))
  have hdis : ∀ x a, e₀ x ≠ s a := fun x a h =>
    Sum.inl_ne_inr (σ.symm.injective (Fin.cast_injective _ h))
  have hσ : ∀ b : Fin B.c.tor.N, (∃ c, σ (Fin.cast hB b) = Sum.inl c ∧ b = e₀ (Fin.cast hA.symm c)) ∨
      ∃ a, σ (Fin.cast hB b) = Sum.inr a ∧ b = s a := by
    intro b
    rcases h : σ (Fin.cast hB b) with c | a
    · left
      have : σ.symm (Sum.inl c) = Fin.cast hB b := by rw [← h, Equiv.symm_apply_apply]
      refine ⟨c, rfl, ?_⟩
      simp [e₀, this]
    · right
      have : σ.symm (Sum.inr a) = Fin.cast hB b := by rw [← h, Equiv.symm_apply_apply]
      refine ⟨a, rfl, ?_⟩
      simp [s, this]
  have := Filter.tendstoCofinite_of_injective he₀
  have key : ∀ l, ∀ f ∈ A.F.G.pc l, B.c.tor.τ (i f) = rename e₀ (map i.toRingHom (A.c.tor.τ f)) := by
    intro l f hf
    have hw : i f ∈ B.F.G.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) := by
      have := hwt l 0 f hf
      rwa [show ∏ a, v a ^ (0 : ι → ℤ) a = 1 by simp, mul_one] at this
    have h1 := hτB _ (i f) hw
    have h2 := congrArg (fun F => rename e₀ (map i.toRingHom F)) (hτA l f hf)
    simp only [map_mul, map_C, rename_C] at h2
    have hex : ∀ (g : ℤ → ℕ), g 0 = 0 →
        rename e₀ (map i.toRingHom (∏ c : Fin A.c.tor.N,
          ((1 : MvPowerSeries (Fin A.c.tor.N) A.K) + X c) ^ g (l (Fin.cast hA c)))) =
          ∏ b : Fin B.c.tor.N, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) + X b) ^
            g (Sum.elim l (0 : ι → ℤ) (σ (Fin.cast hB b))) := by
      intro g hg
      apply rename_map_prod_one_add_X_pow i.toRingHom he₀
      · intro c
        simp [e₀]
      · intro b hb
        rcases hσ b with ⟨c, -, rfl⟩ | ⟨a, ha, -⟩
        · exact absurd ⟨_, rfl⟩ hb
        · rw [ha]; simpa using hg
    rw [hex (fun z => (-z).toNat) (by simp), hex (fun z => z.toNat) (by simp)] at h2
    exact (isUnit_prod_one_add_X_pow _ _).mul_right_cancel (h1.trans h2.symm)
  have hall : B.c.tor.τ.toRingHom.comp i.toRingHom =
      (rename (R := B.K) e₀).toRingHom.comp ((map i.toRingHom).comp A.c.tor.τ.toRingHom) :=
    ringHom_ext_of_torusGrading A.F.G _ _ (fun l f hf => key l f hf)
  refine ⟨e₀, s, he₀, hs, hdis, fun f => ?_, fun a => ?_⟩
  · rw [renameVars_eq_rename he₀]
    exact congrArg (fun φ : A.K →+* MvPowerSeries (Fin B.c.tor.N) B.K => φ f) hall
  · have hw : v a ∈ B.F.G.pc (fun b => Sum.elim (0 : Fin A.j → ℤ) (Pi.single a 1 : ι → ℤ) (σ b)) := by
      have := hwt 0 (Pi.single a 1) 1 A.F.G.one
      rwa [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [Pi.single_apply, hb]),
        Pi.single_eq_same, zpow_one] at this
    have h1 := hτB _ (v a) hw
    have hE : ∀ b, Sum.elim (0 : Fin A.j → ℤ) (Pi.single a 1 : ι → ℤ) (σ (Fin.cast hB b)) =
        if b = s a then 1 else 0 := by
      intro b
      rcases hσ b with ⟨c, hc', rfl⟩ | ⟨a', ha', rfl⟩
      · rw [hc', if_neg (hdis _ a)]; rfl
      · rw [ha']
        by_cases haa : a' = a
        · subst haa; simp
        · rw [if_neg (fun h => haa (hs h))]; simp [Pi.single_apply, haa]
    simp only [hE] at h1
    have p0 : ∏ b : Fin B.c.tor.N, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) + X b) ^
        (-(if b = s a then (1 : ℤ) else 0)).toNat = 1 :=
      Finset.prod_eq_one (fun b _ => by split_ifs <;> simp)
    have p1 : ∏ b : Fin B.c.tor.N, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) + X b) ^
        (if b = s a then (1 : ℤ) else 0).toNat = 1 + X (s a) := by
      rw [Fintype.prod_eq_single (s a) (fun b hb => by simp [hb])]
      simp
    rw [p0, p1, mul_one] at h1
    exact h1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming

end TorusExpansionCube

section CubeWords

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeWordsExist : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWordsExist k := by
  intro A B i ι _ v N hc z' hz' R _ hdom l hl
  obtain ⟨l₀, rfl, hF⟩ := hl
  have hd := dominates_comap i hdom
  obtain ⟨l₀', hF', e, he, h1, h2⟩ := exists_wordExpansion_renameVars_of_liftsFamilies i v R z' hz' hd A.c.M B.c.M l₀ hc.lifts hF
  obtain ⟨e₀, s, he₀, hs, hdis, hτ, hτv⟩ := exists_torus_expansion_of_isCube A B i v N hc
  refine ⟨B.c.tor :: l₀', ⟨l₀', rfl, hF'⟩,
    (Sum.map e₀ e : Fin A.c.tor.N ⊕ (wordExpansion l₀).σ → Fin B.c.tor.N ⊕ (wordExpansion l₀').σ),
    (fun a => Sum.inl (s a) : ι → Fin B.c.tor.N ⊕ (wordExpansion l₀').σ),
    Sum.map_injective.mpr ⟨he₀, he⟩, fun a b h => hs (Sum.inl_injective h), ?_, ?_, ?_⟩
  · intro x a
    cases x with
    | inl x => exact fun h => hdis x a (Sum.inl_injective h)
    | inr x => exact fun h => Sum.inr_ne_inl h
  · intro f
    show compExpansion B.c.tor.τ (wordExpansion l₀').τ (i f) = renameVars (Sum.map e₀ e) (map i.toRingHom (compExpansion A.c.tor.τ (wordExpansion l₀).τ f))
    exact compExpansion_map_renameVars i.toRingHom he₀ he _ _ _ _ (map_zero _) hτ h1 f
  · intro a
    change compExpansion B.c.tor.τ (wordExpansion l₀').τ (v a) = _
    rw [compExpansion_eq_renameVars_of_map_eq_C _ _ _ (map_zero _) (h2 a), hτv a, renameVars_eq_rename Sum.inl_injective, map_mul, rename_C,
      map_add, map_one, rename_X]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeWords
