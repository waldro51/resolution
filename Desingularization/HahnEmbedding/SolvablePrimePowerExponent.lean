module

public import Desingularization.HahnEmbedding.ConnectedSubgroupSup
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Group

@[expose] public section

section ConnectedSubgroupCommutator

open Set Pointwise
open scoped commutatorElement

namespace Desingularization.AbsorbingWords

namespace ConnectedSubgroups
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {A B D : Set κ} {H : Subgroup G}

lemma smul_commutatorElement (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) {b : G} (hb : leastSupport Γ M b ⊆ B) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ B) (x : G) : σ • ⁅x, b⁆ = ⁅σ • x, b⁆ := by
  simp only [commutatorElement_def, smul_mul', smul_inv', smul_eq_self_of_leastSupport_subset hG hF hσ hb]

lemma isConnected_closure_commutator_right (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hH : IsConnected Γ M H) (b : G) :
    IsConnected Γ M (Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}) := by
  have hE := hG.ground
  obtain ⟨B, hB, hb, o⟩ := exists_isConnectedOver_superset hG hF hH (isRkFinite_leastSupport hG hF b)
  have fB := hB.isRkFinite
  obtain ⟨x, hx⟩ := o.exists_isGeneric hG hF hB
  have horb : ∀ y, IsGeneric Γ M B H y → ⁅y, b⁆ ∈ fixingOrbit Γ B ⁅x, b⁆ := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := o.mem_fixingOrbit_of_isGeneric hG hF hB hx hy
    exact ⟨σ, hσ, smul_commutatorElement hG hF hb hσ x⟩
  have hnorm : ∀ h ∈ H, ∀ c ∈ typeRatioSubgroup Γ B ⁅x, b⁆, h * c * h⁻¹ ∈ typeRatioSubgroup Γ B ⁅x, b⁆ := by
    intro h hh
    have fh := isRkFinite_leastSupport hG hF h
    have b' := isFiniteRankFlat_closure (fB.union fh)
    have s : B ⊆ M.closure (B ∪ leastSupport Γ M h) := subset_closure_of_subset hE subset_union_left
    have o' := o.mono hG hF hB b' s
    obtain ⟨y, hy'⟩ := o'.exists_isGeneric hG hF b'
    have hy := o.isGeneric_of_subset hG hF hB b'.isRkFinite s hy'
    have fy := isRkFinite_leastSupport hG hF y
    have i : IndepOver M (leastSupport Γ M ⁅y, b⁆) B (M.closure (B ∪ leastSupport Γ M h)) := by
      refine (indepOver_of_isGeneric hG hF fB b'.isRkFinite s hy hy').mono_left hE fy fB b'.isRkFinite
        (leastSupport_subset_closure hG hF (fB.union fy) (supports_iff_forall_mem_fixingSubgroup.2 fun σ hσ => ?_))
      rw [smul_commutatorElement hG hF hb (mem_fixingSubgroup_of_subset hσ subset_union_left),
        smul_eq_self_of_leastSupport_subset hG hF hσ subset_union_right]
    have e : typeRatioSubgroup Γ (M.closure (B ∪ leastSupport Γ M h)) ⁅y, b⁆ = typeRatioSubgroup Γ B ⁅x, b⁆ := by
      rw [typeRatioSubgroup_eq_of_indepOver hG hF hB b' s i, typeRatioSubgroup, fixingOrbit_eq_of_mem (horb y hy), typeRatioSubgroup]
    have key : ∀ σ ∈ fixingSubgroup Γ (M.closure (B ∪ leastSupport Γ M h)),
        IsGeneric Γ M B H (h * σ • y) := fun σ hσ => by
      have g := o'.isGeneric_of_mem_fixingOrbit hG hF b' hy' ⟨σ, hσ, rfl⟩
      refine o.isGeneric_of_subset hG hF hB b'.isRkFinite s ⟨mul_mem hh g.1, ?_⟩
      rw [relRank_mul_left hG hF b'.isRkFinite (subset_closure_of_subset hE (subset_closure_of_subset hE subset_union_right)), g.2]
    have : typeRatioSubgroup Γ (M.closure (B ∪ leastSupport Γ M h)) ⁅y, b⁆ ≤
        (typeRatioSubgroup Γ B ⁅x, b⁆).comap (MulAut.conj h).toMonoidHom := by
      refine typeRatioSubgroup_le ?_
      rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
      have := mul_inv_mem_typeRatioSubgroup (horb _ (key σ hσ)) (horb _ (key τ hτ))
      rw [smul_commutatorElement hG hF (hb.trans s) hσ, smul_commutatorElement hG hF (hb.trans s) hτ,
        Subgroup.mem_comap]
      convert this using 1
      simp only [commutatorElement_def, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    rw [e] at this
    exact fun c hc => this hc
  refine ⟨B, ⁅x, b⁆, hB, le_antisymm ((Subgroup.closure_le _).2 ?_) (typeRatioSubgroup_le ?_)⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := o.exists_eq_mul_inv_of_isGeneric hG hF hB hh
    have inv : ∀ y, IsGeneric Γ M B H y → IsGeneric Γ M B H y⁻¹ := fun y hy =>
      ⟨inv_mem hy.1, by rw [relRank, leastSupport_inv]; exact hy.2⟩
    have := hnorm y hy.1 _ (mul_inv_mem_typeRatioSubgroup (horb _ (inv z hz)) (horb _ (inv y hy)))
    change _ ∈ typeRatioSubgroup Γ B ⁅x, b⁆
    convert this using 1
    simp only [commutatorElement_def]
    group
  · rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    rw [smul_commutatorElement hG hF hb hσ, smul_commutatorElement hG hF hb hτ]
    exact mul_mem (Subgroup.subset_closure ⟨_, o.smul_mem hσ hx.1, rfl⟩)
      (inv_mem (Subgroup.subset_closure ⟨_, o.smul_mem hτ hx.1, rfl⟩))

lemma commutator_eq_sSup_closure (H K : Subgroup G) : ⁅H, K⁆ =
    sSup {C | ∃ b ∈ K, C = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}} := by
  refine le_antisymm (Subgroup.commutator_le.2 fun h hh b hb => ?_) (sSup_le ?_)
  · exact le_sSup (s := {C | ∃ b ∈ K, C = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}})
      ⟨b, hb, rfl⟩ (Subgroup.subset_closure ⟨h, hh, rfl⟩)
  · rintro _ ⟨b, hb, rfl⟩
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨h, hh, rfl⟩
    exact Subgroup.commutator_mem_commutator hh hb

lemma isConnected_commutator (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hH : IsConnected Γ M H)
    (K : Subgroup G) : IsConnected Γ M ⁅H, K⁆ := by
  rw [commutator_eq_sSup_closure]
  refine (sSupConnectedSubgroups κ Γ M hG G n hF _ ?_).1
  rintro _ ⟨b, -, rfl⟩
  exact isConnected_closure_commutator_right hG hF hH b

lemma exists_finite_commutator_le_closure (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedRankSupport Γ M G n) (hH : IsConnected Γ M H)
    (K : Subgroup G) : ∃ s : Set G, s.Finite ∧ s ⊆ K ∧
      ⁅H, K⁆ ≤ Subgroup.closure {z | ∃ h ∈ H, ∃ b ∈ s, z = ⁅h, b⁆} := by
  obtain ⟨T, hT, fT, e⟩ := (sSupConnectedSubgroups κ Γ M hG G n hF
    {C | ∃ b ∈ K, C = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}}
    (by rintro _ ⟨b, -, rfl⟩; exact isConnected_closure_commutator_right hG hF hH b)).2
  have hT' : ∀ C : T, ∃ b ∈ K, C.1 = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆} :=
    fun C => hT C.2
  choose f hf ef using hT'
  have := fT.to_subtype
  refine ⟨range f, finite_range f, range_subset_iff.2 hf, ?_⟩
  rw [commutator_eq_sSup_closure, ← e]
  refine sSup_le fun C hC => (ef ⟨C, hC⟩).le.trans (Subgroup.closure_mono ?_)
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, _, mem_range_self _, rfl⟩

lemma pow_mul_inv_mul_inv_mem_commutator {y z : G} (hy : y ∈ H) (hz : z ∈ H) (p : ℕ) :
    (y * z⁻¹) ^ p * (y ^ p * (z ^ p)⁻¹)⁻¹ ∈ ⁅H, H⁆ := by
  have h1 : ((⟨y, hy⟩ : H) * ⟨z, hz⟩⁻¹) ^ p * (⟨y, hy⟩ ^ p * (⟨z, hz⟩ ^ p)⁻¹)⁻¹ ∈
      commutator H := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    simp only [map_mul, map_pow, map_inv, mul_pow, inv_pow, mul_inv_cancel]
  have h2 := Subgroup.mem_map_of_mem H.subtype h1
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.subtype_range] at h2
  simpa using h2

end ConnectedSubgroups

open Desingularization.AbsorbingWords.ConnectedSubgroups

universe u v w

theorem connectedSubgroupCommutatorPow : ConnectedSubgroupCommutatorPow.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF H hH
  refine ⟨isConnected_closure_commutator_right hG hF hH, isConnected_commutator hG hF hH, fun p => ?_⟩
  obtain ⟨B, hB, -, o⟩ := exists_isConnectedOver_superset hG hF hH (.empty M)
  obtain ⟨x, hx⟩ := o.exists_isGeneric hG hF hB
  have e : Subgroup.closure {z | ∃ h ∈ H, z = h ^ p} ⊔ ⁅H, H⁆ = typeRatioSubgroup Γ B (x ^ p) ⊔ ⁅H, H⁆ := by
    refine le_antisymm (sup_le ((Subgroup.closure_le _).2 ?_) le_sup_right)
      (sup_le_sup_right (typeRatioSubgroup_le ?_) _)
    · rintro _ ⟨h, hh, rfl⟩
      obtain ⟨y, z, hy, hz, rfl⟩ := o.exists_eq_mul_inv_of_isGeneric hG hF hB hh
      have horb : ∀ y, IsGeneric Γ M B H y → y ^ p ∈ fixingOrbit Γ B (x ^ p) := fun y hy => by
        obtain ⟨σ, hσ, rfl⟩ := o.mem_fixingOrbit_of_isGeneric hG hF hB hx hy
        exact ⟨σ, hσ, smul_pow' σ x p⟩
      have := mul_mem (Subgroup.mem_sup_right (S := typeRatioSubgroup Γ B (x ^ p))
        (pow_mul_inv_mul_inv_mem_commutator hy.1 hz.1 p))
        (Subgroup.mem_sup_left (mul_inv_mem_typeRatioSubgroup (horb y hy) (horb z hz)))
      rwa [inv_mul_cancel_right] at this
    · rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
      rw [smul_pow', smul_pow']
      exact mul_mem (Subgroup.subset_closure ⟨_, o.smul_mem hσ hx.1, rfl⟩)
        (inv_mem (Subgroup.subset_closure ⟨_, o.smul_mem hτ hx.1, rfl⟩))
  rw [e]
  exact isConnected_sup hG hF ⟨B, _, hB, rfl⟩ (isConnected_commutator hG hF hH H)

end Desingularization.AbsorbingWords

end ConnectedSubgroupCommutator

section NilpotencyCriteria

open Set
open scoped commutatorElement

namespace Desingularization.AbsorbingWords.ConnectedSubgroups

lemma top_le_of_le_sup_range_nilpotent {V : Type*} [AddCommGroup V] {s : Set (Module.End ℤ V)} (hs : s.Finite)
    (hc : ∀ S ∈ s, ∀ T ∈ s, Commute S T) (hn : ∀ T ∈ s, IsNilpotent T) (W : Submodule ℤ V)
    (hW : ∀ T ∈ s, W.map T ≤ W) (h : ⊤ ≤ W ⊔ ⨆ T ∈ s, LinearMap.range T) : ⊤ ≤ W := by
  induction s, hs using Set.Finite.induction_on generalizing W with
  | empty => simpa using h
  | @insert T s _ _ ih =>
    have h1 : ⊤ ≤ W ⊔ LinearMap.range T := by
      refine ih (fun S hS T hT => hc S (mem_insert_of_mem _ hS) T (mem_insert_of_mem _ hT))
        (fun T hT => hn T (mem_insert_of_mem _ hT)) _ (fun S hS => ?_)
        (by rwa [iSup_insert, ← sup_assoc] at h)
      rw [Submodule.map_sup]
      refine sup_le_sup (hW S (mem_insert_of_mem _ hS)) ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨S a, LinearMap.congr_fun (hc T (mem_insert _ _) S (mem_insert_of_mem _ hS)).eq a⟩
    have h2 : ∀ k : ℕ, ∀ a : V, ∃ w ∈ W, ∃ b, a = w + (T ^ k) b := by
      intro k
      induction k with
      | zero => exact fun a => ⟨0, zero_mem _, a, by simp⟩
      | succ k ihk =>
        intro a
        obtain ⟨w, hw, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h1 (Submodule.mem_top (x := a)))
        obtain ⟨w', hw', c, rfl⟩ := ihk b
        refine ⟨w + T w', add_mem hw (hW T (mem_insert _ _) ⟨w', hw', rfl⟩), c, ?_⟩
        rw [pow_succ', map_add, add_assoc, Module.End.mul_apply]
    obtain ⟨k, hk⟩ := hn T (mem_insert _ _)
    intro a _
    obtain ⟨w, hw, b, rfl⟩ := h2 k a
    simpa [hk] using hw

lemma isNilpotent_sub_one_of_pow_eq_one {R : Type*} [Ring R] {p m : ℕ} (hp : p.Prime) (h0 : (p : R) ^ m = 0)
    {b : R} (hb : b ^ p ^ m = 1) : IsNilpotent (b - 1) := by
  obtain ⟨r, hr⟩ := (Commute.one_right (b - 1)).exists_add_pow_prime_pow_eq hp m
  rw [sub_add_cancel, hb, one_pow, mul_one] at hr
  have e : (b - 1) ^ p ^ m = (p : R) * -((b - 1) * r) := by
    rw [mul_neg, ← mul_assoc, eq_neg_iff_add_eq_zero]
    rw [add_right_comm] at hr
    exact (add_eq_right.1 hr.symm)
  refine ⟨p ^ m * m, ?_⟩
  rw [pow_mul, e, (Nat.cast_commute p _).mul_pow, h0, zero_mul]

lemma eq_bot_of_le_closure_commutator {Q : Type*} [Group Q] {p m : ℕ} (hp : p.Prime) (hexp : ∀ q : Q, q ^ p ^ m = 1)
    (A : Subgroup Q) [A.Normal] (hA : ⁅A, A⁆ = ⊥) {s : Set Q} (hs : s.Finite)
    (hc : ∀ b ∈ s, ∀ c ∈ s, ∀ a ∈ A, ⁅a, ⁅b, c⁆⁆ = 1)
    (h : A ≤ Subgroup.closure {z | ∃ a ∈ A, ∃ b ∈ s, z = ⁅a, b⁆}) : A = ⊥ := by
  letI : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1
      (Subgroup.mem_bot.1 (hA ▸ Subgroup.commutator_mem_commutator a.2 b.2))) }
  let φ : Q →* Module.End ℤ (Additive A) :=
    { toFun := fun q => (MonoidHom.toAdditive (MulAut.conjNormal q : MulAut A).toMonoidHom
        ).toIntLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  have hφ : ∀ (q : Q) (a : Additive A), ((φ q a).toMul : Q) = q * (a.toMul : Q) * q⁻¹ :=
    fun q a => rfl
  have h0 : ((p : ℕ) : Module.End ℤ (Additive A)) ^ m = 0 := by
    rw [← Nat.cast_pow]
    refine LinearMap.ext fun a => ?_
    rw [Module.End.natCast_apply, LinearMap.zero_apply]
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    exact Subtype.ext (hexp _)
  have key := top_le_of_le_sup_range_nilpotent (s := (fun b => φ b - 1) '' s) (hs.image _) ?_ ?_ ⊥
    (fun T _ => by simp) ?_
  · refine le_bot_iff.1 fun a ha => ?_
    have := key (Submodule.mem_top (x := Additive.ofMul (⟨a, ha⟩ : A)))
    exact congrArg (fun x : Additive A => (x.toMul : Q)) ((Submodule.mem_bot ℤ).1 this)
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc', rfl⟩
    have e1 : φ ⁅b, c⁆ = 1 := by
      refine LinearMap.ext fun a => Additive.toMul.injective (Subtype.ext ?_)
      rw [hφ, ← commutatorElement_eq_one_iff_mul_comm.1 (hc b hb c hc' _ a.toMul.2),
        mul_inv_cancel_right]
      rfl
    have e2 : Commute (φ b) (φ c) := by
      have : b * c = ⁅b, c⁆ * (c * b) := by rw [commutatorElement_def]; group
      rw [Commute, SemiconjBy, ← map_mul, this, map_mul, e1, one_mul, map_mul]
    exact (e2.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  · rintro _ ⟨b, -, rfl⟩
    exact isNilpotent_sub_one_of_pow_eq_one hp h0 (by rw [← map_pow, hexp, map_one])
  · rw [bot_sup_eq]
    set W := ⨆ T ∈ (fun b => φ b - 1) '' s, LinearMap.range T
    have : ∀ x ∈ Subgroup.closure {z | ∃ a ∈ A, ∃ b ∈ s, z = ⁅a, b⁆},
        ∃ y ∈ W, (y.toMul : Q) = x := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        refine ⟨(φ b - 1) (Additive.ofMul ⟨a⁻¹, inv_mem ha⟩),
          le_iSup₂_of_le (f := fun T (_ : T ∈ (fun b => φ b - 1) '' s) => LinearMap.range T)
            (φ b - 1) ⟨b, hb, rfl⟩ le_rfl ⟨_, rfl⟩, ?_⟩
        rw [LinearMap.sub_apply, sub_eq_neg_add, toMul_add, Subgroup.coe_mul, hφ]
        simp [commutatorElement_def, mul_assoc]
      | one => exact ⟨0, zero_mem _, rfl⟩
      | mul x y _ _ hx hy =>
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        exact ⟨x + y, add_mem hx hy, rfl⟩
      | inv x _ hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        exact ⟨-x, neg_mem hx, rfl⟩
    intro a _
    obtain ⟨y, hy, e⟩ := this _ (h a.toMul.2)
    rwa [← Additive.toMul.injective (Subtype.ext e)]

lemma eq_bot_of_le_commutator_top {K : Type*} [Group K] [hK : Group.IsSolvable K] {p m : ℕ} (hp : p.Prime)
    (hexp : ∀ q : K, q ^ p ^ m = 1) (N : Subgroup K) [N.Normal] (hN : N ≤ ⁅N, ⊤⁆)
    (hfin : ∀ D : Subgroup K, ∃ s : Set K, s.Finite ∧ s ⊆ D ∧
      ⁅N, D⁆ ≤ Subgroup.closure {z | ∃ a ∈ N, ∃ b ∈ s, z = ⁅a, b⁆}) : N = ⊥ := by
  have key : ∀ i, N ≤ ⁅N, Subgroup.derivedSeries K i⁆ ⊔ ⁅N, N⁆ := by
    intro i
    induction i with
    | zero => exact hN.trans le_sup_left
    | succ i ih =>
      set M := ⁅N, Subgroup.derivedSeries K (i + 1)⁆ ⊔ ⁅N, N⁆ with hM
      haveI : M.Normal := by rw [hM]; infer_instance
      obtain ⟨s, fs, hs, hle⟩ := hfin (Subgroup.derivedSeries K i)
      let f := QuotientGroup.mk' M
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
      have hk : f.ker = M := QuotientGroup.ker_mk' M
      haveI : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
      have hNN : (⁅N, N⁆ : Subgroup K).map f = ⊥ := by
        rw [Subgroup.map_eq_bot_iff, hk]; exact le_sup_right
      rw [← hk, ← Subgroup.map_eq_bot_iff]
      refine eq_bot_of_le_closure_commutator (m := m) hp (fun q => ?_) (N.map f) (by rw [← Subgroup.map_commutator, hNN])
        (fs.image f) ?_ ?_
      · obtain ⟨q, rfl⟩ := hf q
        rw [← map_pow, hexp, map_one]
      · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨a, ha, rfl⟩
        rw [← map_commutatorElement, ← map_commutatorElement, ← MonoidHom.mem_ker, hk]
        exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator ha
          (Subgroup.commutator_mem_commutator (hs hb) (hs hc)))
      · refine (Subgroup.map_mono ih).trans ?_
        rw [Subgroup.map_sup, hNN, sup_bot_eq]
        refine (Subgroup.map_mono hle).trans ?_
        rw [MonoidHom.map_closure]
        refine Subgroup.closure_mono ?_
        rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, map_commutatorElement f a b⟩
  obtain ⟨k, hk⟩ := hK.solvable
  have := key k
  rw [hk, Subgroup.commutator_bot_right, bot_sup_eq] at this
  by_contra hne
  exact (Group.IsSolvable.commutator_lt_of_ne_bot hne).not_ge this

end Desingularization.AbsorbingWords.ConnectedSubgroups

end NilpotencyCriteria

open Set
open scoped commutatorElement

namespace Desingularization.AbsorbingWords

open Desingularization.AbsorbingWords.ConnectedSubgroups

universe u v w

theorem nilpotent_of_solvable_primePow_exponent : NilpotentOfSolvablePrimePowExponent.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF p m hp H hH hsol hexp
  have hc : ∀ j, IsConnected Γ M (H.lowerCentralSeries j) := fun j => by
    induction j with
    | zero => exact hH
    | succ j ih => exact isConnected_commutator hG hF ih H
  obtain ⟨_, ⟨j, rfl⟩, hm⟩ := exists_minimal_of_isConnected hG hF (S := range H.lowerCentralSeries)
    (by rintro _ ⟨j, rfl⟩; exact hc j) (range_nonempty _)
  have e := hm _ ⟨j + 1, rfl⟩ (H.lowerCentralSeries_antitone (Nat.le_succ j))
  have inj := H.subtype_injective
  have em := H.top_subtype_lowerCentralSeries
  refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨j, eq_bot_of_le_commutator_top (m := m) hp
    (fun q => Subtype.ext (hexp q q.2)) _ ?_ fun D => ?_⟩
  · rw [← Subgroup.lowerCentralSeries_succ, ← Subgroup.map_le_map_iff_of_injective inj, em, em, e]
  · obtain ⟨s, fs, hs, hle⟩ := exists_finite_commutator_le_closure hG hF (hc j) (D.map H.subtype)
    refine ⟨H.subtype ⁻¹' s, fs.preimage inj.injOn, fun b hb => ?_, ?_⟩
    · obtain ⟨c, hc, ec⟩ := hs hb
      exact inj ec ▸ hc
    · rw [← Subgroup.map_le_map_iff_of_injective inj, Subgroup.map_commutator, em,
        MonoidHom.map_closure]
      refine hle.trans (Subgroup.closure_mono ?_)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← em] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, -, rfl⟩ := hs hb
      exact ⟨_, ⟨a, ha, b, hb, rfl⟩, map_commutatorElement _ a b⟩

end Desingularization.AbsorbingWords
