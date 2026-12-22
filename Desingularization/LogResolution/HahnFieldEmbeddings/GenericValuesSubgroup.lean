module

public import Desingularization.LogResolution.HahnFieldEmbeddings.GenericWordSubgroup
public import Desingularization.HahnEmbedding.FiberGroupAction
public import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension

@[expose] public section

section FiberGroupAction

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)

theorem exists_stabilizer_smul_eq {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : ∃ g : S.Stabilizer y₀, ∀ c, g • c = σ c := by
  obtain ⟨g, h1, h2⟩ := S.lift y₀ (σ.restrictScalars k) fun c hc => σ.commutes ⟨c, hL hc⟩
  exact ⟨Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S g h1, fun c => by rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_ofSmulEq, h2]; rfl⟩

theorem smul_finiteRankSupportSubgroup_congr {y₀ : Y} {g g' : S.Stabilizer y₀} (hg : ∀ c : κ, g • c = g' • c) (γ : S.finiteRankSupportSubgroup y₀) :
    g • γ = g' • γ := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  rw [Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint, Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint]
  obtain ⟨_, T, _, hT⟩ := γ.2
  have h1 := hT (g'⁻¹ * g) (fun c _ => by rw [mul_smul, hg, inv_smul_smul]) (S.fiberBasePoint y₀)
  rw [Desingularization.AbsorbingWords.MoveSystem.smul_fiberBasePoint] at h1
  conv_rhs => rw [h1]
  rw [mul_smul, smul_inv_smul]

def FiberGroupOver (y₀ : Y) (L' : IntermediateField k κ) (_ : S.L (S.xi y₀) ≤ L') : Type _ := S.finiteRankSupportSubgroup y₀

variable {S}

instance instGroupFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Group (FiberGroupOver S y₀ L' hL) :=
  inferInstanceAs (Group (S.finiteRankSupportSubgroup y₀))

noncomputable def stabilizerLift {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : S.Stabilizer y₀ := Classical.choose (exists_stabilizer_smul_eq S hL σ)

theorem stabilizerLift_smul {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) (c : κ) : stabilizerLift hL σ • c = σ c := Classical.choose_spec (exists_stabilizer_smul_eq S hL σ) c

def toFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L') (γ : S.finiteRankSupportSubgroup y₀) :
    FiberGroupOver S y₀ L' hL := γ

def ofFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} (γ : FiberGroupOver S y₀ L' hL) :
    S.finiteRankSupportSubgroup y₀ := γ

@[simp] theorem ofFiberGroupOver_toFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (γ : S.finiteRankSupportSubgroup y₀) : ofFiberGroupOver (toFiberGroupOver hL γ) = γ := rfl

theorem ofFiberGroupOver_injective {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Function.Injective (ofFiberGroupOver (hL := hL)) := fun _ _ e => e

noncomputable instance instMulDistribMulActionAlgEquivFiberGroupOver
    {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    MulDistribMulAction (κ ≃ₐ[L'] κ) (FiberGroupOver S y₀ L' hL) where
  smul σ γ := toFiberGroupOver hL (stabilizerLift hL σ • ofFiberGroupOver γ)
  one_smul γ := (smul_finiteRankSupportSubgroup_congr S (g' := 1) (fun c => by rw [stabilizerLift_smul, one_smul]; rfl)
    (ofFiberGroupOver γ)).trans (one_smul _ _)
  mul_smul σ τ γ := (smul_finiteRankSupportSubgroup_congr S (g' := stabilizerLift hL σ * stabilizerLift hL τ)
    (fun c => by rw [stabilizerLift_smul, mul_smul, stabilizerLift_smul, stabilizerLift_smul]; rfl)
    (ofFiberGroupOver γ)).trans (mul_smul _ _ _)
  smul_mul σ a b := smul_mul' (stabilizerLift hL σ) (ofFiberGroupOver a) (ofFiberGroupOver b)
  smul_one σ := (smul_one (stabilizerLift hL σ) : stabilizerLift hL σ • (1 : S.finiteRankSupportSubgroup y₀) = 1)

theorem ofFiberGroupOver_smul_of_smul_eq {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (σ : κ ≃ₐ[L'] κ) (γ : FiberGroupOver S y₀ L' hL) (g : S.Stabilizer y₀) (hg : ∀ c, g • c = σ c) :
    ofFiberGroupOver (σ • γ) = g • ofFiberGroupOver γ :=
  smul_finiteRankSupportSubgroup_congr S (g := stabilizerLift hL σ) (g' := g) (fun c => by rw [stabilizerLift_smul, hg]) _

theorem hasBoundedRankSupport_fiberGroupOver (y₀ : Y) :
    Desingularization.AbsorbingWords.HasBoundedRankSupport (κ ≃ₐ[S.L (S.xi y₀)] κ) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (FiberGroupOver S y₀ (S.L (S.xi y₀)) le_rfl) n := by
  intro γ
  obtain ⟨A, h1, h2, h3⟩ := S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀ γ
  refine ⟨A, h1, h2, fun σ hσ => ofFiberGroupOver_injective ?_⟩
  rw [ofFiberGroupOver_smul_of_smul_eq σ γ (stabilizerLift le_rfl σ) (stabilizerLift_smul le_rfl σ)]
  exact h3 (stabilizerLift le_rfl σ) (by intro a ha; rw [stabilizerLift_smul]; exact hσ ha)

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end FiberGroupAction

section WordAtBasePoint

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem isGenericFamilyOver_curry_iff_algebraicIndependent (L : IntermediateField k κ) (α : Fin (M * N) → κ) :
    Desingularization.AbsorbingWords.IsGenericFamilyOver k (L : Set κ) (fun i j => α (finProdFinEquiv (i, j))) ↔ AlgebraicIndependent L α := by
  rw [Desingularization.AbsorbingWords.isGenericFamilyOver_iff_isGenericOver_uncurry, Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent]
  exact algebraicIndependent_equiv finProdFinEquiv

variable (h) in
def wordAtBasePoint (α : Fin (M * N) → κ) (s : κ) (w : Y) : Y := ((h w α s).1 (S.fiberBasePoint w)).1

theorem family_toAut_apply_eq_smul (E : ExtendsToOpenParameters S R sh u h) (g : 𝒜) {y₀ y₁ : Y} (e : g • y₀ = y₁)
    (α : Fin (M * N) → κ) (s : κ) (y : S.Fiber y₀) (y' : S.Fiber y₁) (hy : y'.1 = g • y.1)
    (hu : MvPolynomial.aeval α (u y₀) ≠ 0) :
    ((h y₁ (fun i => S.res g (α i)) (S.res g s)).1 y').1 = g • ((h y₀ α s).1 y).1 := by
  subst e
  exact E.smul g y₀ α s y y' hu hy

theorem wordAtBasePoint_toAut_smul (E : ExtendsToOpenParameters S R sh u h) (g : 𝒜) {w : Y} (α : Fin (M * N) → κ) (s : κ)
    (hu : MvPolynomial.aeval α (u w) ≠ 0) :
    wordAtBasePoint h (fun i => S.res g (α i)) (S.res g s) (g • w) = g • wordAtBasePoint h α s w :=
  family_toAut_apply_eq_smul E g rfl α s (S.fiberBasePoint w) (S.fiberBasePoint (g • w)) rfl hu

theorem family_apply_eq_wordAtBasePoint (E : ExtendsToOpenParameters S R sh u h) {y₀ : Y} {α : Fin (M * N) → κ}
    (hu : MvPolynomial.aeval α (u y₀) ≠ 0) (s : κ) (y : S.Fiber y₀) :
    ((h y₀ α s).1 y).1 = wordAtBasePoint h α s y.1 := by
  obtain ⟨g, hg, e⟩ := S.Gp_trans y₀ y.1 y.2.symm
  have h1 := family_toAut_apply_eq_smul E g e α s (S.fiberBasePoint y₀) (S.fiberBasePoint y.1) e.symm hu
  have h2 : ∀ c, S.res g c = c := fun c => by rw [S.Gp_res g hg]; rfl
  simp only [h2] at h1
  rw [wordAtBasePoint, h1]
  exact (h y₀ α s).2.1 g hg (S.fiberBasePoint y₀) y e.symm

theorem wordAtBasePoint_eq_evalShape (E : ExtendsToOpenParameters S R sh u h) {w : Y} {α : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi w)) α) (s : κ) :
    wordAtBasePoint h α s w = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s w :=
  E.gen w α s (S.fiberBasePoint w) hα

theorem aeval_ne_zero_of_algebraicIndependent {L : IntermediateField k κ} {P : ℕ} {α : Fin P → κ}
    (hα : AlgebraicIndependent L α) {f : MvPolynomial (Fin P) L} (hf : f ≠ 0) :
    MvPolynomial.aeval α f ≠ 0 := fun e => hf (hα.eq_zero_of_aeval_eq_zero f e)

variable (h) in
def wordProduct : (m : ℕ) → (Fin m → Fin (M * N) → κ) → (Fin m → κ) → Y → Y
  | 0, _, _, w => w
  | m + 1, α, s, w => wordAtBasePoint h (α 0) (s 0) (wordProduct m (fun j => α j.succ) (fun j => s j.succ) w)

theorem valueWord_succ {G : Type*} [Group G] {P : ℕ} (h' : (Fin P → κ) → κ → G) {m : ℕ}
    (α : Fin (m + 1) → Fin P → κ) (s : Fin (m + 1) → κ) :
    Desingularization.AbsorbingWords.valueWord h' (fun _ => 1) α s =
      h' (α 0) (s 0) * Desingularization.AbsorbingWords.valueWord h' (fun _ => 1) (fun j => α j.succ) (fun j => s j.succ) := by
  simp [Desingularization.AbsorbingWords.valueWord, List.ofFn_succ]

theorem valueWord_apply_eq_wordProduct (E : ExtendsToOpenParameters S R sh u h) : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) {y₀ : Y}, (∀ j, MvPolynomial.aeval (α j) (u y₀) ≠ 0) → ∀ y : S.Fiber y₀,
    ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) α s).1 y).1 = wordProduct h m α s y.1
  | 0, α, s, y₀, _, y => rfl
  | m + 1, α, s, y₀, hu, y => by
    rw [valueWord_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, family_apply_eq_wordAtBasePoint E (hu 0),
      valueWord_apply_eq_wordProduct E m _ _ (fun j => hu j.succ) y]
    rfl

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end WordAtBasePoint

section FiberConjugation

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)

def fiberSmulEquiv (g : 𝒜) (y₀ : Y) : S.Fiber y₀ ≃ S.Fiber (g • y₀) where
  toFun y := ⟨g • y.1, by rw [S.xi_smul, y.2, ← S.xi_smul]⟩
  invFun y := ⟨g⁻¹ • y.1, by rw [S.xi_smul, y.2, S.xi_smul, inv_smul_smul]⟩
  left_inv y := Subtype.ext (inv_smul_smul g y.1)
  right_inv y := Subtype.ext (smul_inv_smul g y.1)

theorem fiberSmulEquiv_conj_mem_finiteRankSupportSubgroup (g : 𝒜) (y₀ : Y) (γ : S.finiteRankSupportSubgroup y₀) :
    ((fiberSmulEquiv S g y₀).symm.trans γ.1).trans (fiberSmulEquiv S g y₀) ∈ S.finiteRankSupportSubgroup (g • y₀) := by
  obtain ⟨γ, hγ, T, fT, hT⟩ := γ
  refine ⟨fun g' hg' y y' e => ?_, S.res g '' T, ?_, fun d hd y => ?_⟩
  · have h1 := hγ (g⁻¹ * g' * g) (by simpa using S.Gp_normal.conj_mem g' hg' g⁻¹)
      ((fiberSmulEquiv S g y₀).symm y) ((fiberSmulEquiv S g y₀).symm y') (by
        change g⁻¹ • y'.1 = (g⁻¹ * g' * g) • g⁻¹ • y.1
        rw [e]; simp [mul_smul])
    change g • (γ ((fiberSmulEquiv S g y₀).symm y')).1 = g' • g • (γ ((fiberSmulEquiv S g y₀).symm y)).1
    rw [h1]; simp [mul_smul]
  · rw [← Matroid.eRk_lt_top_iff] at fT ⊢
    exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.eRk_image_of_injective (S.res g).toAlgHom (S.res g).injective T).trans_lt fT
  · let d' : S.Stabilizer y₀ := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S (g⁻¹ * d.val * g) (by
      rw [mul_smul, mul_smul, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq d, inv_smul_smul])
    have hd' : ∀ c ∈ T, d' • c = c := fun c hc => by
      rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_ofSmulEq, map_mul, map_mul, AlgEquiv.mul_apply,
        AlgEquiv.mul_apply, ← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, hd _ ⟨c, hc, rfl⟩, map_inv, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    have h2 := hT d' hd' ((fiberSmulEquiv S g y₀).symm y)
    have h3 : (fiberSmulEquiv S g y₀).symm (d • y) = d' • (fiberSmulEquiv S g y₀).symm y :=
      Subtype.ext (by
        change g⁻¹ • d.val • y.1 = (g⁻¹ * d.val * g) • g⁻¹ • y.1
        simp [mul_smul])
    apply Subtype.ext
    change g • (γ ((fiberSmulEquiv S g y₀).symm (d • y))).1 = d.val • g • (γ ((fiberSmulEquiv S g y₀).symm y)).1
    rw [h3, h2]
    change g • (g⁻¹ * d.val * g) • _ = _
    simp [mul_smul]

def conjFiberGroup (g : 𝒜) (y₀ : Y) : S.finiteRankSupportSubgroup y₀ →* S.finiteRankSupportSubgroup (g • y₀) where
  toFun γ := ⟨((fiberSmulEquiv S g y₀).symm.trans γ.1).trans (fiberSmulEquiv S g y₀), fiberSmulEquiv_conj_mem_finiteRankSupportSubgroup S g y₀ γ⟩
  map_one' := Subtype.ext (Equiv.ext fun y => by simp)
  map_mul' γ δ := Subtype.ext (Equiv.ext fun y => by simp [Equiv.Perm.mul_apply])

theorem conjFiberGroup_apply_fiberBasePoint (g : 𝒜) (y₀ : Y) (γ : S.finiteRankSupportSubgroup y₀) :
    ((conjFiberGroup S g y₀ γ).1 (S.fiberBasePoint (g • y₀))).1 = g • (γ.1 (S.fiberBasePoint y₀)).1 := by
  change g • (γ.1 ((fiberSmulEquiv S g y₀).symm (S.fiberBasePoint (g • y₀)))).1 = _
  congr 3
  exact Subtype.ext (inv_smul_smul g y₀)

theorem conjFiberGroup_injective (g : 𝒜) (y₀ : Y) : Function.Injective (conjFiberGroup S g y₀) := by
  intro γ δ e
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  have := congrArg (fun x : S.finiteRankSupportSubgroup (g • y₀) => (x.1 (S.fiberBasePoint (g • y₀))).1) e
  simp only [conjFiberGroup_apply_fiberBasePoint] at this
  exact MulAction.injective g this

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem ofFiberGroupOver_smul_apply_fiberBasePoint {w : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi w) ≤ L'} (σ : κ ≃ₐ[L'] κ)
    (γ : FiberGroupOver S w L' hL) : ((ofFiberGroupOver (σ • γ)).1 (S.fiberBasePoint w)).1 =
      (stabilizerLift hL σ).val • ((ofFiberGroupOver γ).1 (S.fiberBasePoint w)).1 := by
  rw [ofFiberGroupOver_smul_of_smul_eq σ γ (stabilizerLift hL σ) (stabilizerLift_smul hL σ), Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint]
  rfl

theorem smul_toFiberGroupOver_eq_of_aeval_ne_zero (E : ExtendsToOpenParameters S R sh u h) {w : Y} {L' : IntermediateField k κ}
    (hL : S.L (S.xi w) ≤ L') (σ : κ ≃ₐ[L'] κ) (α : Fin (M * N) → κ) (s : κ)
    (hu : MvPolynomial.aeval α (u w) ≠ 0) :
    σ • toFiberGroupOver hL (h w α s) = toFiberGroupOver hL (h w (fun i => σ (α i)) (σ s)) := by
  apply ofFiberGroupOver_injective
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  rw [ofFiberGroupOver_smul_apply_fiberBasePoint]
  simp only [ofFiberGroupOver_toFiberGroupOver]
  have h1 := wordAtBasePoint_toAut_smul E (stabilizerLift hL σ).val α s hu
  rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq] at h1
  simp only [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul] at h1
  exact h1.symm

variable (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
include hxi

theorem wordAtBasePoint_wordAtBasePoint_eq_evalShape (E : ExtendsToOpenParameters S R sh u h) {w : Y} {α : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi w)) α) (s t : κ) :
    wordAtBasePoint h α s (wordAtBasePoint h α t w) = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s
      (S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) t w) := by
  have h1 := hxi w _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ α).2 hα) t
  rw [wordAtBasePoint_eq_evalShape E hα t, wordAtBasePoint_eq_evalShape E (by rw [h1]; exact hα) s]

theorem family_add_of_evalShape_add (E : ExtendsToOpenParameters S R sh u h)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {w : Y} {α : Fin (M * N) → κ} (hα : AlgebraicIndependent (S.L (S.xi w)) α) (s t : κ) :
    h w α (s + t) = h w α s * h w α t := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  simp only [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne w))]
  change wordAtBasePoint h α (s + t) w = wordAtBasePoint h α s (wordAtBasePoint h α t w)
  rw [wordAtBasePoint_wordAtBasePoint_eq_evalShape hxi E hα, wordAtBasePoint_eq_evalShape E hα, hadd w _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ α).2 hα)]

theorem commute_of_evalShape_comm (E : ExtendsToOpenParameters S R sh u h)
    (hcomm : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ β s t, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) β →
      S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y))
    {w : Y} {α β : Fin (M * N) → κ} (hα : AlgebraicIndependent (S.L (S.xi w)) α)
    (hβ : AlgebraicIndependent (S.L (S.xi w)) β) (s t : κ) :
    Commute (h w α s) (h w β t) := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne w)), family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hβ (E.ne w))]
  change wordAtBasePoint h α s (wordAtBasePoint h β t w) = wordAtBasePoint h β t (wordAtBasePoint h α s w)
  have h1 := hxi w _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ β).2 hβ) t
  have h2 := hxi w _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ α).2 hα) s
  rw [wordAtBasePoint_eq_evalShape E hβ, wordAtBasePoint_eq_evalShape E (by rw [h1]; exact hα), wordAtBasePoint_eq_evalShape E hα, wordAtBasePoint_eq_evalShape E (by rw [h2]; exact hβ),
    hcomm w _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ α).2 hα) _ s t ((isGenericFamilyOver_curry_iff_algebraicIndependent _ β).2 hβ)]

omit hxi in
theorem exists_ne_one_of_evalShape_ne (E : ExtendsToOpenParameters S R sh u h)
    (hne : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∃ s, S.evalShape R sh α s y ≠ y)
    {w : Y} {α : Fin (M * N) → κ} (hα : AlgebraicIndependent (S.L (S.xi w)) α) :
    ∃ s, h w α s ≠ 1 := by
  obtain ⟨s, hs⟩ := hne w _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ α).2 hα)
  refine ⟨s, fun e => hs ?_⟩
  have h1 := congrArg (fun γ : S.finiteRankSupportSubgroup w => (γ.1 (S.fiberBasePoint w)).1) e
  change wordAtBasePoint h α s w = w at h1
  rwa [wordAtBasePoint_eq_evalShape E hα] at h1

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end FiberConjugation

section ConjugateMoves

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)
  (i : I) {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)

theorem moveFiberEquiv_conj_mem_finiteRankSupportSubgroup (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    ((S.moveFiberEquiv (i, true) hb).trans γ.1).trans (S.moveFiberEquiv (i, true) hb).symm ∈ S.finiteRankSupportSubgroup y := by
  obtain ⟨γ, hγ, T, fT, hT⟩ := γ
  have hlz : ∀ z : S.Fiber y, S.IsLegal z.1 b := fun z => hb.of_index_eq z.2
  have hlv : ∀ v : S.Fiber (S.mv (i, true) b y), S.IsLegal v.1 b := fun v => (hb.move (i, true)).of_index_eq v.2
  refine ⟨fun g hg z z' e => ?_, T ∪ range b, fT.union ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).isRkFinite_of_finite
    (finite_range b)), fun d hd z => ?_⟩
  · have h1 := hγ g hg (S.moveFiberEquiv (i, true) hb z) (S.moveFiberEquiv (i, true) hb z') (by
      change S.mv (i, true) b z'.1 = g • S.mv (i, true) b z.1
      rw [e, S.smul_move_of_mem_fiberGroup hg _ (hlz z)])
    change S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z')).1 =
      g • S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z)).1
    rw [h1, S.smul_move_of_mem_fiberGroup hg _ (hlv _)]
  · have hdb : ∀ j, S.res d.val (b j) = b j := fun j => hd _ (Or.inr ⟨j, rfl⟩)
    let d' : S.Stabilizer (S.mv (i, true) b y) := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S d.val (by
      rw [S.smul_move_of_toAut_eq _ hb hdb, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq d])
    have h1 : S.moveFiberEquiv (i, true) hb (d • z) = d' • S.moveFiberEquiv (i, true) hb z :=
      Subtype.ext (S.smul_move_of_toAut_eq _ (hlz z) hdb).symm
    have h2 := hT d' (fun c hc => hd c (Or.inl hc)) (S.moveFiberEquiv (i, true) hb z)
    apply Subtype.ext
    change S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb (d • z))).1 =
      d.val • S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z)).1
    rw [h1, h2, S.smul_move_of_toAut_eq _ (hlv _) hdb]
    rfl

def conjMove : S.finiteRankSupportSubgroup (S.mv (i, true) b y) →* S.finiteRankSupportSubgroup y where
  toFun γ := ⟨((S.moveFiberEquiv (i, true) hb).trans γ.1).trans (S.moveFiberEquiv (i, true) hb).symm,
    moveFiberEquiv_conj_mem_finiteRankSupportSubgroup S i hb γ⟩
  map_one' := Subtype.ext (Equiv.ext fun z => by simp)
  map_mul' γ δ := Subtype.ext (Equiv.ext fun z => by simp [Equiv.Perm.mul_apply])

theorem conjMove_apply (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) (z : S.Fiber y) :
    (γ.1 (S.moveFiberEquiv (i, true) hb z)).1 = S.mv (i, true) b ((conjMove S i hb γ).1 z).1 := by
  change _ = ((S.moveFiberEquiv (i, true) hb) ((S.moveFiberEquiv (i, true) hb).symm
    (γ.1 (S.moveFiberEquiv (i, true) hb z)))).1
  rw [Equiv.apply_symm_apply]

theorem conjMove_injective : Function.Injective (conjMove S i hb) := by
  intro γ δ e
  refine Subtype.ext (Equiv.ext fun v => ?_)
  obtain ⟨z, rfl⟩ := (S.moveFiberEquiv (i, true) hb).surjective v
  apply Subtype.ext
  rw [conjMove_apply, conjMove_apply, e]

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)

include hb in
theorem smul_toFiberGroupOver_conjMove {L₀ : IntermediateField k κ} (hy : S.L (S.xi y) ≤ L₀)
    (hy' : S.L (S.xi (S.mv (i, true) b y)) ≤ L₀) (hbL : ∀ j, b j ∈ L₀) (σ : κ ≃ₐ[L₀] κ)
    (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    σ • toFiberGroupOver hy (conjMove S i hb γ) = toFiberGroupOver hy (conjMove S i hb (ofFiberGroupOver (σ • toFiberGroupOver hy' γ))) := by
  set g := stabilizerLift hy σ
  have hgb : ∀ j, S.res g.val (b j) = b j := fun j => by
    rw [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul]; exact σ.commutes ⟨b j, hbL j⟩
  have hgb' : ∀ j, S.res g.val⁻¹ (b j) = b j := fun j => by
    conv_lhs => rw [← hgb j]
    exact S.toAut_inv_toAut _ _
  let g' : S.Stabilizer (S.mv (i, true) b y) := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S g.val (by
    rw [S.smul_move_of_toAut_eq _ hb hgb, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq g])
  have hg' : ∀ c, g' • c = σ c := fun c => by
    rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_ofSmulEq, ← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul]
  apply ofFiberGroupOver_injective
  rw [ofFiberGroupOver_smul_of_smul_eq σ _ g (stabilizerLift_smul hy σ), ofFiberGroupOver_smul_of_smul_eq σ _ g' hg']
  simp only [ofFiberGroupOver_toFiberGroupOver]
  refine Subtype.ext (Equiv.ext fun z => Subtype.ext ?_)
  have e1 : S.moveFiberEquiv (i, true) hb (g⁻¹ • z) = g'⁻¹ • S.moveFiberEquiv (i, true) hb z := Subtype.ext (by
    change S.mv (i, true) b (g.val⁻¹ • z.1) = g.val⁻¹ • S.mv (i, true) b z.1
    exact (S.smul_move_of_toAut_eq _ (hb.of_index_eq z.2) hgb').symm)
  change g.val • S.mv (i, !true) b (γ.1 (S.moveFiberEquiv (i, true) hb (g⁻¹ • z))).1 =
    S.mv (i, !true) b (g'.val • (γ.1 (g'⁻¹ • S.moveFiberEquiv (i, true) hb z)).1)
  rw [e1, S.smul_move_of_toAut_eq _ ((hb.move (i, true)).of_index_eq (γ.1 (g'⁻¹ • S.moveFiberEquiv (i, true) hb z)).2) hgb]
  rfl

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

include hb in
theorem conjMove_eq_of_evalShape_move (E : ExtendsToOpenParameters S R sh u h) {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B)
    (hFieldSubset : (S.L (S.xi y) : Set κ) ⊆ B) (hbB : range b ⊆ B) {α α' : Fin (M * N) → κ}
    (hα : Desingularization.AbsorbingWords.IsGenericFamilyOver k B fun i j => α (finProdFinEquiv (i, j)))
    (hα' : Desingularization.AbsorbingWords.IsGenericFamilyOver k B fun i j => α' (finProdFinEquiv (i, j)))
    (hrel : ∀ t y'', S.xi y'' = S.xi y →
      S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) t (S.mv (i, true) b y'') =
        S.mv (i, true) b (S.evalShape R sh (fun i j => α' (finProdFinEquiv (i, j))) t y'')) (t : κ) :
    conjMove S i hb (h (S.mv (i, true) b y) α t) = h y α' t := by
  have hαy' : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α :=
    (isGenericFamilyOver_curry_iff_algebraicIndependent _ α).1 (hα.of_subset_closure fB ((S.defField_move_subset_closure (i, true) hb).trans
      ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure_subset_closure (union_subset hFieldSubset hbB))))
  have hα'y : AlgebraicIndependent (S.L (S.xi y)) α' := (isGenericFamilyOver_curry_iff_algebraicIndependent _ α').1 (hα'.of_subset fB hFieldSubset)
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  have h1 := conjMove_apply S i hb (h (S.mv (i, true) b y) α t) (S.fiberBasePoint y)
  rw [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hαy' (E.ne _))] at h1
  change wordAtBasePoint h α t (S.mv (i, true) b y) = _ at h1
  rw [wordAtBasePoint_eq_evalShape E hαy', hrel t y rfl, ← wordAtBasePoint_eq_evalShape E hα'y] at h1
  exact (S.move_injective (i, true) (hb.of_index_eq ((conjMove S i hb _).1 (S.fiberBasePoint y)).2)
    (hb.of_index_eq ((h y α' t).1 (S.fiberBasePoint y)).2) h1.symm)

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end ConjugateMoves

section GenericityRankCriterion

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isGenericOver_iff_eRk {B : Set κ} (hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B) {P : ℕ} {a : Fin P → κ} :
    Desingularization.AbsorbingWords.IsGenericOver k B a ↔ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range a) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + P := by
  have fU : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (range a ∪ B) :=
    ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).isRkFinite_of_finite (finite_range a)).union hB
  have hm : Desingularization.AbsorbingWords.rkNat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) B ≤ Desingularization.AbsorbingWords.rkNat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) (range a ∪ B) := Desingularization.AbsorbingWords.rkNat_mono fU subset_union_right
  rw [Desingularization.AbsorbingWords.isGenericOver_iff_relRkNat_eq_card hB, Fintype.card_fin, Desingularization.AbsorbingWords.relRkNat, union_comm B, ← Desingularization.AbsorbingWords.cast_rkNat fU, ← Desingularization.AbsorbingWords.cast_rkNat hB]
  constructor
  · intro h1; norm_cast; omega
  · intro h1; norm_cast at h1; omega

theorem isGenericFamilyOver_curry_iff_eRk {M N : ℕ} {B : Set κ} (hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B)
    {α : Fin (M * N) → κ} :
    Desingularization.AbsorbingWords.IsGenericFamilyOver k B (fun i j => α (finProdFinEquiv (i, j))) ↔
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range α) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + ↑(M * N) := by
  rw [Desingularization.AbsorbingWords.isGenericFamilyOver_iff_isGenericOver_uncurry, ← isGenericOver_iff_eRk hB]
  exact algebraicIndependent_equiv finProdFinEquiv

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}
include hb

theorem conjMove_eq_of_wordAtBasePoint_move (E : ExtendsToOpenParameters S R sh u h) {α α' : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α)
    (hrel : ∀ t w, S.xi w = S.xi y → wordAtBasePoint h α t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α' t w))
    (t : κ) : conjMove S i hb (h (S.mv (i, true) b y) α t) = h y α' t := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  have h1 := conjMove_apply S i hb (h (S.mv (i, true) b y) α t) (S.fiberBasePoint y)
  rw [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne _))] at h1
  change wordAtBasePoint h α t (S.mv (i, true) b y) = _ at h1
  rw [hrel t y rfl] at h1
  exact (S.move_injective (i, true) (hb.of_index_eq ((conjMove S i hb _).1 (S.fiberBasePoint y)).2)
    (hb.of_index_eq ((h y α' t).1 (S.fiberBasePoint y)).2) h1.symm)

theorem wordAtBasePoint_toAut_move_eq (E : ExtendsToOpenParameters S R sh u h) {α α₂ : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi y)) α)
    (hα₂ : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α₂)
    (hrel : ∀ t w, S.xi w = S.xi y → wordAtBasePoint h α₂ t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α t w))
    (g : 𝒜) (hgy : g • y = y) (hgb : ∀ j, S.res g (b j) = b j)
    (hgα : ∀ j, S.res g (α j) = α j) (t : κ) (w : Y) (hw : S.xi w = S.xi y) :
    wordAtBasePoint h (fun j => S.res g (α₂ j)) t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α t w) := by
  have hgy' : g⁻¹ • y = y := by rw [inv_smul_eq_iff, hgy]
  have hw' : S.xi (g⁻¹ • w) = S.xi y := by rw [S.xi_smul, hw, ← S.xi_smul, hgy']
  have hgb' : ∀ j, S.res g⁻¹ (b j) = b j := fun j => by
    conv_lhs => rw [← hgb j]
    exact S.toAut_inv_toAut _ _
  have e1 : S.mv (i, true) b w = g • S.mv (i, true) b (g⁻¹ • w) := by
    rw [S.smul_move_of_toAut_eq _ (hb.of_index_eq hw') hgb, smul_inv_smul]
  have e2 : t = S.res g (S.res g⁻¹ t) := (S.toAut_toAut_inv g t).symm
  have hu2 : MvPolynomial.aeval α₂ (u (S.mv (i, true) b (g⁻¹ • w))) ≠ 0 := by
    refine aeval_ne_zero_of_algebraicIndependent ?_ (E.ne _)
    rw [S.index_move_congr (i, true) hb hw']
    exact hα₂
  have hu1 : MvPolynomial.aeval α (u (g⁻¹ • w)) ≠ 0 := by
    refine aeval_ne_zero_of_algebraicIndependent ?_ (E.ne _)
    rw [hw']
    exact hα
  have hv : S.xi (wordAtBasePoint h α (S.res g⁻¹ t) (g⁻¹ • w)) = S.xi y := by
    exact ((h (g⁻¹ • w) α (S.res g⁻¹ t)).1 (S.fiberBasePoint (g⁻¹ • w))).2.trans hw'
  rw [e1, e2, wordAtBasePoint_toAut_smul E g α₂ _ hu2, hrel _ _ hw', S.smul_move_of_toAut_eq _ (hb.of_index_eq hv) hgb,
    ← wordAtBasePoint_toAut_smul E g α _ hu1, smul_inv_smul]
  simp only [hgα]

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end GenericityRankCriterion

section CharacterDegreeCondition

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem characterDegreeCondition_conjMove_of_isAdditiveCover {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ)
    [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
    (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : ExtendsToOpenParameters S R sh u h)
    (hW2 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    {e : ℕ} {Θ' : (Fin e → κ) → S.finiteRankSupportSubgroup (S.mv (i, true) b y)}
    (hF' : Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi (S.mv (i, true) b y))) (h (S.mv (i, true) b y)) Θ') :
    Desingularization.AbsorbingWords.CharacterDegreeCondition p (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) : IntermediateField k κ) (h y)
      (fun s => conjMove S i hb (Θ' s)) := by
  set L := S.L (S.xi y) with hLdef
  set L' := S.L (S.xi (S.mv (i, true) b y)) with hL'def
  set L₀ : IntermediateField k κ := L ⊔ IntermediateField.adjoin k (range b) with hL₀def
  have fL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L := S.L_fin _
  have fL' : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L' := S.L_fin _
  have fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀ :=
    ((fL.union (Desingularization.AbsorbingWords.isRkFinite_range _ b)).closure).subset (Desingularization.AbsorbingWords.sup_adjoin_subset_closure_union _ _)
  have hLL₀ : L ≤ L₀ := le_sup_left
  have hL'L₀ : L' ≤ L₀ := S.L_mv (i, true) b y hb
  have hbL₀ : range b ⊆ (L₀ : Set κ) := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k (range b) ≤ L₀)
      (IntermediateField.subset_adjoin k _ hx)
  have hinfL₀ : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).IsRkFinite univ := fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL₀).1 hf)
  intro B hB χ hχ hχB α hα B' hB' s z hs hz a bb ha hbb hbb0 hrel
  obtain ⟨hB1, hB2⟩ := isFiniteRankFlat_restrict_and_subset fL fL₀ hLL₀ hB
  have fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B := (Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL).1 hB1.2
  have hFieldSubset : (L : Set κ) ⊆ B := (show (L : Set κ) ⊆ L₀ from hLL₀).trans hB2
  have hL'B : (L' : Set κ) ⊆ B := (show (L' : Set κ) ⊆ L₀ from hL'L₀).trans hB2
  have hbB : range b ⊆ B := hbL₀.trans hB2
  have hαk : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range α) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + ↑(M * N) :=
    (isGenericTupleOver_iff_eRk fL₀ hB2).1 hα
  obtain ⟨α₂c, hα₂c, hrel2⟩ := hW2 B fB hFieldSubset hbB _ ((isGenericFamilyOver_curry_iff_eRk fB).2 hαk)
  set α₂ : Fin (M * N) → κ := fun j => α₂c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    with hα₂def
  have hc2 : (fun i j => α₂ (finProdFinEquiv (i, j))) = α₂c := by
    funext i' j'; simp only [α₂, Equiv.symm_apply_apply]
  rw [← hc2] at hα₂c hrel2
  have hαL : AlgebraicIndependent L α :=
    (isGenericFamilyOver_curry_iff_algebraicIndependent L α).1 (((isGenericFamilyOver_curry_iff_eRk fB).2 hαk).of_subset fB hFieldSubset)
  have hα₂L' : AlgebraicIndependent L' α₂ := (isGenericFamilyOver_curry_iff_algebraicIndependent L' α₂).1 (hα₂c.of_subset fB hL'B)
  have hrelH : ∀ t w, S.xi w = S.xi y →
      wordAtBasePoint h α₂ t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α t w) := fun t w hw => by
    rw [wordAtBasePoint_eq_evalShape E (by rw [S.index_move_congr (i, true) hb hw]; exact hα₂L'),
      wordAtBasePoint_eq_evalShape E (by rw [hw]; exact hαL)]
    exact hrel2 t w hw
  have hP : B' = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (B ∪ range α) := by
    rw [hB', algebraicMatroid_closure_eq_of_subset L₀ (hB2.trans subset_union_left)]
  have hBB' : B ⊆ B' := by
    rw [hB']; exact subset_union_left.trans ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).subset_closure _ (subset_univ _))
  have hαB' : range α ⊆ B' := by
    rw [hB']; exact subset_union_right.trans ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).subset_closure _ (subset_univ _))
  have fBα : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).IsRkFinite (B ∪ range α) := (Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL₀).2 (fB.union (Desingularization.AbsorbingWords.isRkFinite_range _ α))
  have fT : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).IsRkFinite (B' ∪ range α₂) := by
    rw [hB']; exact fBα.closure.union (Desingularization.AbsorbingWords.isRkFinite_range _ α₂)
  obtain ⟨σ, hσ, hσs⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_aut_apply_not_mem_closure (L := L₀) hinfL₀ fBα (by rw [← hB']; exact hs) fT
  rw [← hB'] at hσ
  have hσx : ∀ x ∈ B', σ x = x := fun x hx => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hσ x hx
  have hτ : ∀ x ∈ B', σ.symm x = x := fun x hx => (σ.symm_apply_eq).2 (hσx x hx).symm
  set α₃ : Fin (M * N) → κ := fun j => σ.symm (α₂ j) with hα₃def
  have hs3 : s ∉ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).closure (B' ∪ range α₃) := by
    intro hm
    apply hσs
    have h1 : σ '' (B' ∪ range α₃) = B' ∪ range α₂ := by
      rw [image_union, ← range_comp]
      congr 1
      · ext x
        constructor
        · rintro ⟨x', hx', rfl⟩; rwa [hσx x' hx']
        · intro hx; exact ⟨x, hx, hσx x hx⟩
      · congr 1; funext j; simp [α₃]
    rw [← h1, Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_image_algEquiv]
    exact mem_image_of_mem _ hm
  set g := stabilizerLift (S := S) (y₀ := y) hLL₀ σ.symm with hgdef
  have hgc : ∀ c, S.res g.val c = σ.symm c := fun c => by
    rw [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul]
  have hgb : ∀ j, S.res g.val (b j) = b j := fun j => by
    rw [hgc]; exact hτ _ (hBB' (hbB ⟨j, rfl⟩))
  have hgα : ∀ j, S.res g.val (α j) = α j := fun j => by
    rw [hgc]; exact hτ _ (hαB' ⟨j, rfl⟩)
  have hrel3 := wordAtBasePoint_toAut_move_eq hb E hαL hα₂L' hrelH g.val (Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq g) hgb hgα
  have e3 : (fun j => S.res g.val (α₂ j)) = α₃ := by funext j; exact hgc _
  rw [e3] at hrel3
  have hα₃c : Desingularization.AbsorbingWords.IsGenericFamilyOver k B (fun i j => α₃ (finProdFinEquiv (i, j))) :=
    hα₂c.map_of_fixes fB (σ.symm.restrictScalars k) (fun c hc => hτ c (hBB' hc))
  have hα₃L' : AlgebraicIndependent L' α₃ := (isGenericFamilyOver_curry_iff_algebraicIndependent L' α₃).1 (hα₃c.of_subset fB hL'B)
  have hz3 : Θ' z = h (S.mv (i, true) b y) α₃ s := by
    apply conjMove_injective S i hb
    have hz' : conjMove S i hb (Θ' z) = h y α s := hz
    rw [hz', conjMove_eq_of_wordAtBasePoint_move hb E hα₃L' (fun t w hw => hrel3 t w hw) s]
  have hgen3 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range α₃) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + ↑(M * N) :=
    (isGenericFamilyOver_curry_iff_eRk fB).1 hα₃c
  classical
  obtain ⟨β, hβA, hβg, hβcl⟩ := exists_subset_eRk_union_eq_and_subset_closure (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) rfl fB hgen3 (Finset.univ.image α)
  have hAα : ((Finset.univ.image α : Finset κ) : Set κ) = range α := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
  rw [hAα] at hβA hβcl
  have fβ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (B ∪ β) := fB.union ((Desingularization.AbsorbingWords.isRkFinite_range _ α).subset hβA)
  have hL'Bβ : (L' : Set κ) ⊆ B ∪ β := hL'B.trans subset_union_left
  have hBs : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (B ∪ β) := algebraicMatroid_closure_eq_of_subset L' hL'Bβ
  have hBsB : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ) ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β)) :=
    ⟨Matroid.isFlat_closure _, ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL').2 fβ).closure⟩
  have hsubBs : B ∪ β ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β) := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).subset_closure _ (subset_univ _)
  have hL'Bs : (L' : Set κ) ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β) := hL'Bβ.trans hsubBs
  have k1 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (B ∪ β) ∪ range α₃) =
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ β ∪ range α₃) := by
    rw [← Matroid.eRk_closure_eq, Matroid.closure_union_closure_left_eq, Matroid.eRk_closure_eq]
  have hα₃Bs : Desingularization.AbsorbingWords.IsGenericTupleOver L' ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β)) α₃ := by
    rw [isGenericTupleOver_iff_eRk fL' hL'Bs, hBs, k1, Matroid.eRk_closure_eq]
    exact hβg
  have hB's : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β) ∪ range α₃) =
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (B ∪ β ∪ range α₃) := by
    rw [algebraicMatroid_closure_eq_of_subset L' (hL'Bs.trans subset_union_left), hBs,
      Matroid.closure_union_closure_left_eq]
  have hsub1 : B' ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (B ∪ β ∪ range α₃) := by
    rw [hP]
    refine Matroid.closure_subset_closure_of_subset_closure (union_subset ?_ hβcl)
    exact (subset_union_left.trans subset_union_left).trans
      ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).subset_closure _ (subset_univ _))
  have hsub2 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (B ∪ β ∪ range α₃) ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).closure (B' ∪ range α₃) := by
    rw [algebraicMatroid_closure_eq_of_subset L₀ ((hB2.trans hBB').trans subset_union_left)]
    exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure_subset_closure
      (union_subset_union (union_subset hBB' (hβA.trans hαB')) subset_rfl)
  have hsub3 : B' ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (B ∪ β) ∪ range α₃) := by
    rw [hB's]; exact hsub1
  exact hF'.characterDegree _ hBsB χ hχ (fun j n => hsubBs (Or.inl (hχB j n))) α₃ hα₃Bs _ rfl s z
    (fun hm => hs3 (hsub2 (hB's ▸ hm))) hz3 a bb (fun n => hsub3 (ha n)) (fun n => hsub3 (hbb n))
    hbb0 (hsub3 hrel)

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end CharacterDegreeCondition

section GenericValuesSubgroup

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isConnected_restrictScalars {L₀ : IntermediateField k κ} (fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) {ι : Type*}
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[L₀] κ) (AlgebraicIndependent.matroid L₀ κ) C) :
    Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C := by
  obtain ⟨A, g, hA, rfl⟩ := hC
  have hL₀A : (L₀ : Set κ) ⊆ A := subset_of_isFlat hA.1
  have hAk : Desingularization.AbsorbingWords.IsFiniteRankFlat (AlgebraicIndependent.matroid k κ) A := by
    refine ⟨?_, (Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL₀).1 hA.2⟩
    rw [Matroid.isFlat_iff_closure_eq, ← algebraicMatroid_closure_eq_of_subset L₀ hL₀A]
    exact hA.1.closure
  refine ⟨A, g, hAk, ?_⟩
  have horb : Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[L₀] κ) A g = Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[k] κ) A g := by
    ext x
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.restrictScalars k, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 fun a ha => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hσ a ha, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hτ x (hL₀A x.2),
        Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 fun a ha => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hτ a ha, rfl⟩
  simp only [Desingularization.AbsorbingWords.typeRatioSubgroup, horb]

end

section
universe u

theorem map_zero_of_map_add {G : Type*} [Group G] {κ : Type*} [Field κ] {e : ℕ}
    {Θ : (Fin e → κ) → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t) : Θ 0 = 1 := by
  have h1 := h 0 0
  rw [add_zero] at h1
  exact mul_eq_left.1 h1.symm

def uncurryBlock {κ : Type*} {M N : ℕ} (α : Fin M → Fin N → κ) : Fin (M * N) → κ :=
  fun j => α (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem uncurryBlock_finProdFinEquiv {κ : Type*} {M N : ℕ} (α : Fin M → Fin N → κ) :
    (fun i j => uncurryBlock α (finProdFinEquiv (i, j))) = α := by
  funext i' j'; simp only [uncurryBlock, Equiv.symm_apply_apply]

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] {N : ℕ} {M : ℕ}

theorem genericValuesSubgroup_eq_genericWordSubgroup {L L₀ : IntermediateField k κ} (fL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L)
    (fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {G : Type*} [Group G]
    (h' : (Fin (M * N) → κ) → κ → G) : Desingularization.AbsorbingWords.genericValuesSubgroup L₀ h' = genericWordSubgroup L (L₀ : Set κ) h' := by
  unfold Desingularization.AbsorbingWords.genericValuesSubgroup genericWordSubgroup
  congr 1
  ext g
  constructor
  · rintro ⟨α, s, hα, rfl⟩
    exact ⟨α, s, (isGenericTupleOver_iff_algebraicIndependent fL fL₀ hle).2 ((isGenericTupleOver_empty_iff _).1 hα), rfl⟩
  · rintro ⟨α, s, hα, rfl⟩
    exact ⟨α, s, (isGenericTupleOver_empty_iff _).2 ((isGenericTupleOver_iff_algebraicIndependent fL fL₀ hle).1 hα), rfl⟩

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end GenericValuesSubgroup
