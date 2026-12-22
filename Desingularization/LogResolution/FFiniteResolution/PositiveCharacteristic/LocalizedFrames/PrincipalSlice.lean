module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup

@[expose] public section

section SliceAtWallPoint

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace ExistsSliceAtWallPoint

theorem isLogRegularAtCenter_of_isDominatedAt (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} {w : A.Point} (hs : A.IsStable s) (ha : A.IsStable a)
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) : IsLogRegularAtCenter A.F s w :=
  (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h

theorem isEquivalentAt_symm {A : LocalizedFrame k} {s t : IdealSheaf k A.K} {w : A.Point} (h : A.IsEquivalentAt s t w) : A.IsEquivalentAt t s w :=
  ⟨h.2, h.1⟩

theorem isEquivalentAt_trans (C : OrderCalculus k) {A : LocalizedFrame k} {r s t : IdealSheaf k A.K} {w : A.Point} (hr : A.IsStable r) (hs : A.IsStable s)
    (ht : A.IsStable t) (hw : w ∈ A.F.tube A.space) (h1 : A.IsEquivalentAt r s w) (h2 : A.IsEquivalentAt s t w) : A.IsEquivalentAt r t w :=
  ⟨C.see.trans A r s t hr hs ht w hw h1.1 h2.1, C.see.trans A t s r ht hs hr w hw h2.2 h1.2⟩

end ExistsSliceAtWallPoint

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSliceAtWallPoint in
theorem existsSliceAtWallPoint_of_existsSimultaneousSlices (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h2 : ExistsSimultaneousSlices k) : ExistsSliceAtWallPoint k := by
  intro A B i μ N M a b s₁ s₂ Ξ hc hM ha hb hs₁ hs₂ hΞ
  have pst : ∀ J, A.IsStable J → B.IsStable (pullbackIdeal i A.space J) := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1
  obtain ⟨r₀, r, h0, hl⟩ := h2 A B i μ N M 2 a b Ξ (fun _ => a) (fun _ => b)
    ![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] hc hM ha hb hΞ
    (fun l => ⟨ha, hb, by fin_cases l <;> simp [pst _ hs₁, pst _ hs₂]⟩)
  refine ⟨r₀, h0.1, fun u w hW => ⟨?_, ?_⟩⟩
  · intro J hJ hsee
    have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    obtain ⟨hra, -, hrΞ, -⟩ := h0.2 u w hW
    have hB : B.IsDominatedAt (pullbackIdeal i A.space r₀) (pullbackIdeal i A.space J) u :=
      C.see.trans B _ _ _ (pst _ h0.1) hΞ (pst _ hJ) u hu hrΞ hsee
    exact (C.see.up A B i Unit _ _ hc r₀ J h0.1.1 hJ.1 u hu w hres
      (isLogRegularAtCenter_of_isDominatedAt C h0.1 ha hw hra)).1 hB
  · have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    have key : ∀ (l : Fin 2) (s : IdealSheaf k A.K), A.IsStable s →
        (![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] : Fin 2 → IdealSheaf k B.K) l = pullbackIdeal i A.space s →
        IsLogRegularAtCenter A.F s w → B.IsEquivalentAt Ξ (pullbackIdeal i A.space s) u → A.IsEquivalentAt r₀ s w := by
      intro l s hs hX hgd heq
      have hWl : IsWallSeen A B i μ M a b
          ((![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] : Fin 2 → IdealSheaf k B.K) l) u w := by
        rw [hX]
        exact ⟨hW.1, C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ ha) u hu heq.2 hW.2.1,
          C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ hb) u hu heq.2 hW.2.2⟩
      have hE : B.IsEquivalentAt ((![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] : Fin 2 → IdealSheaf k B.K) l) Ξ u := by
        rw [hX]; exact isEquivalentAt_symm heq
      have hrl : A.IsEquivalentAt (r l) r₀ w := (hl l).2 u w hW hWl hE
      have hSl := (hl l).1
      obtain ⟨hra, -, hrs, hsr⟩ := hSl.2 u w hWl
      rw [hX] at hrs hsr
      have hsr' := hsr (Or.inr ⟨s, hs, rfl, hgd⟩)
      have e1 : A.IsDominatedAt (r l) s w :=
        (C.see.up A B i Unit _ _ hc (r l) s hSl.1.1 hs.1 u hu w hres
          (isLogRegularAtCenter_of_isDominatedAt C hSl.1 ha hw hra)).1 hrs
      have e2 : A.IsDominatedAt s (r l) w :=
        (C.see.up A B i Unit _ _ hc s (r l) hs.1 hSl.1.1 u hu w hres hgd).1 hsr'
      exact isEquivalentAt_trans C h0.1 hSl.1 hs hw (isEquivalentAt_symm hrl) ⟨e1, e2⟩
    rintro s (rfl | rfl) hgd heq
    · exact key 0 _ hs₁ rfl hgd heq
    · exact key 1 _ hs₂ rfl hgd heq

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end SliceAtWallPoint

section OneVariableCubeOfCube

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace OneVariableSlices

theorem idealNorm_pos (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : 0 < A.idealNorm J w :=
  (HasUniqueCenter.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses (exists_hasUniqueCenter L.localResolutionHypotheses hw).choose_spec hJ).2.1

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v⟩
  rcases w' with ⟨R', v'⟩
  rcases h with ⟨h1, hv⟩
  rcases h' with ⟨h1', hv'⟩
  simp only at h1 h1' hv hv'
  subst h1 h1'
  have hvv : v = v' := funext fun f => (hv f).trans (hv' f).symm
  subst hvv
  rfl

theorem isCubeOneVariable_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] [Unique ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) : IsCubeOneVariable A B i (v default) (N default) := by
  have hr : Set.range (fun _ : Unit => v default) = Set.range v := by
    rw [Set.range_const, Set.range_unique]
  have hU : ∀ R : Subalgebra k A.K,
      (⋃ a : Unit, (fun f => i f / v default) '' powIdeal A.F.π (N default) R) =
        ⋃ a : ι, (fun f => i f / v a) '' powIdeal A.F.π (N a) R := by
    intro R
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨-, hx⟩
      exact ⟨default, hx⟩
    · rintro ⟨a, hx⟩
      rw [Unique.eq_default a] at hx
      exact ⟨(), hx⟩
  refine ⟨fun _ => hc.pos default, hc.indep.comp (fun _ : Unit => (default : ι)) (fun _ _ _ => rfl),
    by rw [hr]; exact hc.gen, ?_, hc.π_eq, ?_, ?_⟩
  · rw [hc.X_eq]
    unfold monomialCube
    simp only [hr, hU]
  · obtain ⟨σ, hσ⟩ := hc.wt
    refine ⟨σ.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique ι Unit)), fun l e f hf => ?_⟩
    have key := hσ l (fun _ => e ()) f hf
    simp only [Fintype.prod_unique] at key ⊢
    convert key using 2
    funext b
    rcases h : σ b with x | x <;> simp [h]
  · exact List.Forall₂.imp (fun m m' h R' hR' =>
      ⟨fun p' hp' => let ⟨p, hp, hi⟩ := (h R' hR').1 p' hp'; ⟨p, hp, hi.1, fun _ => hi.2 default⟩,
       fun p hp => let ⟨p', hp', hi⟩ := (h R' hR').2 p hp; ⟨p', hp', hi.1, fun _ => hi.2 default⟩⟩)
      (hc.lifts : List.Forall₂ _ A.c.M B.c.M)

end OneVariableSlices

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end OneVariableCubeOfCube

section PrincipalSlice

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.OneVariableSlices Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSliceAtWallPoint in
theorem principalSliceForAll_of_existsSimultaneousSlices (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h2 : ExistsSimultaneousSlices k) : PrincipalSliceForAll k := by
  intro A B i ι _ _ v N hc a b J s₁ s₂ M Ξ ha hb hJ hs₁ hs₂ hM hΞ
  obtain ⟨r, hr, hS⟩ := existsSliceAtWallPoint_of_existsSimultaneousSlices L Fm C h2 A B i (v default) (N default) M a b s₁ s₂ Ξ (isCubeOneVariable_of_isCube hc) hM
    ha hb hs₁ hs₂ hΞ
  refine ⟨r, hr, fun w hwL => ?_⟩
  intro t Ov ht0 ht1 hsee
  have hw : w ∈ A.F.tube A.space := hwL.1
  have hcf := Fm.cubeProperties A B i ι v N hc
  have hpi : A.idealNorm A.F.π w = Real.exp (-1) := hwL.2
  obtain ⟨u, hu, hres, huv⟩ := hcf.2.2.2.2.2.2.2.1 w hw (fun _ => Real.exp t) (fun a => by
    rw [Unique.eq_default a, hpi, ← Real.exp_nat_mul]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_one_iff.2 ht1⟩)
  have huL : u ∈ B.F.normalizedTube := by
    refine ⟨hu, ?_⟩
    obtain ⟨w', -, hres', hn, -⟩ := hcf.2.2.2.2.2.2.1 u hu
    rw [eq_of_isRestriction hres' hres] at hn
    exact hn.trans hpi
  have hut : u.v (v default) = Real.exp t := huv default
  have hOv : Ov u := ⟨huL, hres, by rw [hut]; exact Real.log_exp t⟩
  have hapos := idealNorm_pos L ha.1 hw
  have hbpos := idealNorm_pos L hb.1 hw
  have hwall : u.v (v default) ^ M * A.idealNorm b w = A.idealNorm a w := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hpow : Real.exp t ^ M = A.idealNorm a w / A.idealNorm b w := by
      rw [← Real.exp_nat_mul]
      have hmt : (M : ℝ) * t = A.logIdealNorm a w - A.logIdealNorm b w := by
        show (M : ℝ) * ((A.logIdealNorm a w - A.logIdealNorm b w) / M) = _
        field_simp
      rw [hmt, Real.exp_sub, Real.exp_log hapos, Real.exp_log hbpos]
    rw [hut, hpow, div_mul_cancel₀ _ hbpos.ne']
  have hWallSeen : IsWallSeen A B i (v default) M a b Ξ u w :=
    ⟨⟨hu, hw, hres, hwall⟩, (hsee u hOv).1, (hsee u hOv).2.1⟩
  obtain ⟨h1, h2'⟩ := hS u w hWallSeen
  refine ⟨h1 J hJ (hsee u hOv).2.2, fun s hs hsa _ hE => ?_⟩
  have hsSt : A.IsStable s := by rcases hs with rfl | rfl <;> assumption
  exact h2' s hs (isLogRegularAtCenter_of_isDominatedAt C hsSt ha hw hsa) (hE u hOv)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end PrincipalSlice
