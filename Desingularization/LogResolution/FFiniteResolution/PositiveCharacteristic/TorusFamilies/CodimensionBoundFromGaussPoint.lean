module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankFromCodimensionBound
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundFromRank
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundEverywhere
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadiusUnit
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeRenameCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeMonomialPullback
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AppendExponentCoefficients
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeWords

@[expose] public section

section TorusPresentationRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨le_trans h₂.1 h₁.1, fun _ hf => h₁.2 (h₂.2 hf)⟩

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  unfold spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r.1, h r.2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem radicalIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S :=
  fun _ hf => ⟨h hf.1, hf.2.choose, spanIn_mono h S hf.2.choose_spec⟩

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {n : K} (hn : n ∈ R) {T : Set K} (hT : T ⊆ radicalIn R {n}) :
    spanIn R T ⊆ radicalIn R {n} := by
  let I : Ideal R := Ideal.span {⟨n, hn⟩}
  let P : Submodule R K := Submodule.map (Algebra.linearMap R K) I.radical
  have key : ∀ (f : K) (hf : f ∈ R), f ∈ radicalIn R {n} ↔ (⟨f, hf⟩ : R) ∈ I.radical := by
    intro f hf
    constructor
    · rintro ⟨_, m, hm⟩
      refine ⟨m, ?_⟩
      unfold spanIn at hm
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      rw [Ideal.mem_span_singleton']
      refine ⟨a, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, ← ha]
      rfl
    · rintro ⟨m, hm⟩
      refine ⟨hf, m, ?_⟩
      rw [Ideal.mem_span_singleton'] at hm
      obtain ⟨a, ha⟩ := hm
      unfold spanIn
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      have := congrArg Subtype.val ha
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow] at this
      rw [Subalgebra.smul_def]
      exact this
  have hTP : T ⊆ P := by
    intro t ht
    exact ⟨⟨t, (hT ht).1⟩, (key t (hT ht).1).1 (hT ht), rfl⟩
  have hPr : (P : Set K) ⊆ radicalIn R {n} := by
    rintro x ⟨y, hy, rfl⟩
    exact (key (y : K) y.2).2 hy
  intro x hx
  unfold spanIn at hx
  exact hPr ((Submodule.span_le.mpr hTP) hx)

theorem radicalIn_subset_radicalIn_singleton_of_spanIn_subset {R : Subalgebra k K} {n : K} {I : Set K} (h : spanIn R I ⊆ radicalIn R {n}) :
    radicalIn R I ⊆ radicalIn R {n} := by
  rintro x ⟨hx, a, ha⟩
  obtain ⟨_, b, hb⟩ := h ha
  exact ⟨hx, a * b, by rw [pow_mul]; exact hb⟩

theorem mem_spanIn_of_mem_spanIn_spanIn {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ spanIn R (spanIn R S)) : x ∈ spanIn R S := by
  unfold spanIn at h ⊢
  rwa [Submodule.span_eq] at h

theorem algHom_ext_of_eq_on_component {j} {L : Type*} [CommRing L] [Algebra (⊥ : Subfield k) L] (G : TorusGrading k K j)
    (φ ψ : K →ₐ[(⊥ : Subfield k)] L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : φ = ψ := by
  have hS : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := fun x hx =>
    Submodule.iSup_induction _ (motive := fun x => φ x = ψ x) hx h (by simp)
      (fun x y hx hy => by simp [hx, hy])
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have h1 : φ b⁻¹ * φ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  have h2 : φ b * ψ b⁻¹ = 1 := by rw [hS b hb, ← map_mul, mul_inv_cancel₀ hb0, map_one]
  have h3 : φ b⁻¹ = ψ b⁻¹ := left_inv_eq_right_inv h1 h2
  rw [div_eq_mul_inv, map_mul, map_mul, h3, hS a ha]

theorem isUnit_prod_one_add_X_pow {N : ℕ} (n : Fin N → ℕ) :
    IsUnit (∏ i : Fin N, (1 + X i : MvPowerSeries (Fin N) K) ^ n i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem eq_of_isTorusPresentation {j} {G : TorusGrading k K j} {p p' : LocalPresentation k K} (hp : IsTorusPresentation G p) (hp' : IsTorusPresentation G p') :
    p = p' := by
  obtain ⟨hT, hε, h, hτ⟩ := hp
  obtain ⟨hT', hε', h', hτ'⟩ := hp'
  cases p with
  | mk N τ id0 T ε fixT =>
  cases p' with
  | mk N' τ' id0' T' ε' fixT' =>
  simp only at h h' hτ hτ' hT hT' hε hε'
  subst h
  subst h'
  subst hT
  subst hT'
  obtain rfl : ε = ε' := funext fun i => (hε i).trans (hε' i).symm
  obtain rfl : τ = τ' := by
    apply algHom_ext_of_eq_on_component G
    intro l f hf
    have e := hτ l f hf
    have e' := hτ' l f hf
    simp only [Fin.cast_eq_self] at e e'
    exact (isUnit_prod_one_add_X_pow (K := K) _).mul_left_inj.mp (e.trans e'.symm)
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationLifting

end TorusPresentationRadical

section CodimensionBoundOnModel

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem forall₂_of_forall₂_of_forall₂ {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop}
    (h : ∀ a b c, P a b → Q a c → S b c) : ∀ {as : List α} {bs : List β} {cs : List γ},
    List.Forall₂ P as bs → List.Forall₂ Q as cs → List.Forall₂ S bs cs
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, List.Forall₂.cons h₁ t₁, List.Forall₂.cons h₂ t₂ =>
      List.Forall₂.cons (h _ _ _ h₁ h₂) (forall₂_of_forall₂_of_forall₂ h t₁ t₂)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_presentationsAt_of_dominates {V : BirationalSpace k K} (m : PresentationFamily V) {z z' : Subalgebra k K} (hd : Dominates z' z) {p : LocalPresentation k K}
    (hp : p ∈ m.presentationsAt z) : p ∈ m.presentationsAt z' := by
  obtain ⟨i, hpi, R₀, hR₀, hd₀⟩ := hp
  exact ⟨i, hpi, R₀, hR₀, dominates_trans hd hd₀⟩

theorem isUnitIn_mono {z z' : Subalgebra k K} (h : z ≤ z') {x : K} (hx : IsUnitIn z x) : IsUnitIn z' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem hasUnitCoeff_mono {σ : Type} {z z' : Subalgebra k K} (h : z ≤ z') {F : MvPowerSeries σ K} (hF : HasUnitCoeff z F) :
    HasUnitCoeff z' F := by
  obtain ⟨d, hd⟩ := hF
  exact ⟨d, isUnitIn_mono h hd⟩

theorem mvPowerSeries_map_algHomId {σ : Type} (F : MvPowerSeries σ K) :
    MvPowerSeries.map (AlgHom.id k K).toRingHom F = F := by
  ext d
  simp
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationLifting

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationLifting
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnModel (hV : BirationalSubalgebras.VarietyProperties k) (hId : BirationalSubalgebras.IdealSheafProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k) (hMo : BirationalSubalgebras.ModelProperties k)
    (hCR : RankCodimOfCodimLE k) (hRC : CodimLEOfRankCodim k) (hRM : RatiosAlgIndependentMap k) : CodimLEOnModel k := by
  intro K _ _ j F F' W V c c' m hM hO hI hG hOv _hE hS hB hC w hw
  obtain ⟨_, _, z', hz', hcz'⟩ := hw
  obtain ⟨z, hz, hdz⟩ := hOv z' hz'
  have hzW : z ∈ W := hO.1 hz
  obtain ⟨⟨w0, hw0, _, hcw0⟩, -⟩ := hMo.surj hM hzW
  have hw0V : w0 ∈ F.tube V := ⟨hw0.1, hw0.2.1, z, hz, hcw0⟩
  have hcod := hCR K j F W V c V hM hO hI (Or.inl rfl) w0 hw0V z hz hcw0 m (hC w0 hw0V)
  have hWv := (hMo.var hM).1
  have hMod := (hMo.var hM).2.2.1
  have hloc : IsLocalSubalgebra z' := hP.cen_loc hcz'
  have hpull : pullback F.X F.π z' = spanIn z' (pullback F.X F.π z) := by
    rw [← hId.pull_pull F.var hWv hMod.1 hloc ⟨z, hzW, hdz⟩, hId.pull_at hWv hzW hloc hdz]
  have hmono : ∀ n ∈ monomials (pullback F.X F.π) z, n ∈ monomials (pullback F'.X F'.π) z' := by
    rintro n ⟨hnz, hn0, hsub⟩
    refine ⟨hdz.1 hnz, hn0, ?_⟩
    rw [hId.pull_self F'.var F'.idl hz']
    intro x hx
    have hx2 := hB z' hz' hx
    rw [hpull] at hx2
    refine radicalIn_subset_radicalIn_singleton_of_spanIn_subset ?_ hx2
    intro y hy
    exact spanIn_subset_radicalIn_singleton (hdz.1 hnz) (fun t ht => radicalIn_mono hdz.1 (hsub ht)) (mem_spanIn_of_mem_spanIn_spanIn hy)
  have htor : c'.tor = c.tor := eq_of_isTorusPresentation c'.isTor (by rw [hG]; exact c.isTor)
  have hword : ∀ l, c.IsPresentationWordAt z l → c'.IsPresentationWordAt z' l := by
    rintro l ⟨l', rfl, hl'⟩
    refine ⟨l', by rw [htor], ?_⟩
    exact forall₂_of_forall₂_of_forall₂ (fun mm mm' p h₁ h₂ => by rw [h₁ z' hz']; exact mem_presentationsAt_of_dominates mm hdz h₂) hS hl'
  rcases hcod with ⟨mm, hmm, q, hq, hqu⟩ | ⟨l, hl, ρ, n, u, n', u', htr, hi, hrk⟩
  · obtain ⟨mm', hmm', hr⟩ := exists_mem_right_of_forall₂ hS hmm
    exact Or.inl ⟨z', hz', hcz', mm', hmm', q, by rw [hr z' hz']; exact mem_presentationsAt_of_dominates mm hdz hq, hdz.1 hqu.1, hqu.2.1,
      hdz.1 hqu.2.2⟩
  have hrk' := hRM (AlgHom.id k K) z z' (by rwa [Subalgebra.map_id]) hloc _ _ hrk
  simp only [mvPowerSeries_map_algHomId] at hrk'
  have hcod' : RankCodimAt c' z' m := by
    refine Or.inr ⟨l, hword l hl, ρ, n, u, n', u', htr, fun i => ?_, hrk'⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi i
    exact ⟨hmono _ h1, hmono _ h2, hdz.1 h3, hdz.1 h4, hasUnitCoeff_mono hdz.1 h5, hasUnitCoeff_mono hdz.1 h6⟩
  have hopen : IsOpenIn F'.X F'.X := ⟨fun _ h => h, fun R hR => hV.pt F'.var hR⟩
  exact hRC K j F' F'.X F'.X c' F'.X (hMo.self F').1 hopen F'.inv (Or.inl rfl) w ⟨by assumption, by assumption, z', hz', hcz'⟩ z' hz' hcz' m hcod'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CodimensionBoundOnModel

section CodimensionBoundOnCube

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackMonomials
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_lift_presentations_of_mem {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {V : BirationalSpace k K} {V' : BirationalSpace k K'}
    {M : List (PresentationFamily V)} {M' : List (PresentationFamily V')} (h : LiftsFamilies i v M M') {m : PresentationFamily V} (hm : m ∈ M) :
    ∃ m' ∈ M', ∀ R' ∈ V', ∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixingVariables i v p p' := by
  induction h with
  | nil => simp at hm
  | cons hmm' _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self .., fun R' hR' => (hmm' R' hR').2⟩
    · obtain ⟨m', hm', h⟩ := ih hm
      exact ⟨m', List.mem_cons_of_mem _ hm', h⟩

theorem mem_presentationsAt_of_dominates {V : BirationalSpace k K} (M : PresentationFamily V) {R R' : Subalgebra k K} (h : Dominates R' R)
    {p : LocalPresentation k K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, dominates_trans h hd⟩
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnCube_of_codimLEIffRankEverywhere (hCod : CodimLEIffRankEverywhere k) (hRM : RatiosAlgIndependentMap k) (hRA : RatiosAlgIndependentAppendVariables k) (hWC : CubeWordsExist k)
    (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) : CodimLEOnCube k := by
  intro A B i ι _ v N hc m hA
  rw [hCod B m]
  intro z' hz'
  obtain ⟨R, hR, hd, hloc, hvz, hpow⟩ := exists_mem_space_dominated_of_isCube hB hc hz'
  rcases (hCod A m).1 hA R hR with hU | ⟨l, hl, ρ, n, u, n', u', htr, hw, hrank⟩
  · obtain ⟨mm, hmm, p, hp, hpU⟩ := hU
    obtain ⟨m', hm', hlift⟩ := exists_lift_presentations_of_mem hc.lifts hmm
    obtain ⟨p', hp', hind⟩ := hlift z' hz' p (mem_presentationsAt_of_dominates mm (dominates_comap i R z' hd) hp)
    obtain ⟨-, -, ⟨hT, hT'⟩, -⟩ := hind.1
    refine Or.inl ⟨m', hm', p', hp', ?_⟩
    rw [hT']
    exact isUnitIn_map i R z' hd.1 _ hpU
  right
  obtain ⟨l', hl', e, e', he, he', hdisj, hτ, hτv⟩ := hWC A B i ι v N hc z' hz' R hR hd l hl
  have hr1 := hRM i R z' hd hloc _ _ hrank
  have hr2 := hRA z' e (e' ∘ (Fintype.equivFin ι).symm) he (he'.comp (Fintype.equivFin ι).symm.injective)
    (fun x a => hdisj x _) hloc _ _ hr1
  refine ⟨l', hl', ρ + Fintype.card ι, Fin.append (fun j => i (n j)) (fun a => v ((Fintype.equivFin ι).symm a)),
    Fin.append (fun j => i (u j)) (fun _ => 1), Fin.append (fun j => i (n' j)) (fun _ => 1),
    Fin.append (fun j => i (u' j)) (fun _ => 1), ?_, ?_, ?_⟩
  · calc Algebra.trdeg k B.K ≤ Algebra.trdeg k A.K + Fintype.card ι := trdeg_le_trdeg_add_card i v hc.gen
      _ ≤ ((ρ + m : ℕ) : Cardinal) + Fintype.card ι := by gcongr
      _ = ((ρ + Fintype.card ι + m : ℕ) : Cardinal) := by push_cast; ring
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hw j
      refine ⟨map_mem_monomials_pullback_of_isCube hV hc hR hd hloc hn, map_mem_monomials_pullback_of_isCube hV hc hR hd hloc hn', hd.1 ⟨_, hu, rfl⟩,
        hd.1 ⟨_, hu', rfl⟩, ?_, ?_⟩
      · rw [hτ]; exact hasUnitCoeff_rename_map i he R z' hd.1 _ hU
      · rw [hτ]; exact hasUnitCoeff_rename_map i he R z' hd.1 _ hU'
    · simp only [Fin.append_right]
      refine ⟨mem_monomials_pullback_of_isCube hV hc hR hd hloc _ (hvz _) (hpow _), one_mem_monomials_pullback hV hc z', z'.one_mem, z'.one_mem, ?_, ?_⟩
      · rw [word_apply_one]; exact hasUnitCoeff_one z'
      · rw [word_apply_one]; exact hasUnitCoeff_one z'
  · convert hr2 using 1
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact C_inv_mul_apply_eq_rename_map i e _ _ hτ (n j) (u j)
      · simp only [Fin.append_right, Function.comp_apply]
        exact C_inv_mul_eq_one_add_X _ _ _ (hc.indep.ne_zero _) (hτv _)
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact C_inv_mul_apply_eq_rename_map i e _ _ hτ (n' j) (u' j)
      · simp only [Fin.append_right]
        rw [mul_one, word_apply_one, inv_one, map_one, one_mul]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CodimensionBoundOnCube

section RatiosIndependenceUnderMap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ratiosAlgIndependentMap : RatiosAlgIndependentMap k := by
  intro K K' _ _ _ _ σ φ z z' hD hz' ρ F G hR
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d
    rw [coeff_map]
    exact map_mem_of_dominates φ z z' hD ((hR.1 i).1 d)
  · intro d
    rw [coeff_map]
    exact map_mem_of_dominates φ z z' hD ((hR.1 i).2.1 d)
  · obtain ⟨d, hd⟩ := (hR.1 i).2.2
    exact ⟨d, by rw [coeff_map]; exact isUnitIn_map_of_dominates φ z z' hD hd⟩
  · intro D q' hq'z hu hdeg
    obtain ⟨α₀, hα₀⟩ := hu
    have hsupp := support_subset_exponentBox_of_degreeOf_le hdeg
    have hα₀S : α₀ ∈ exponentBox ρ D := hsupp (MvPolynomial.mem_support_iff.mpr hα₀.2.1)
    classical
    have hv : ∀ d (a : exponentBox ρ D), coeff d (monomialProduct D F G a.1) ∈ z := fun d a =>
      hasCoeffsIn_monomialProduct z F G (fun i => (hR.1 i).1) (fun i => (hR.1 i).2.1) a.1 d
    have hP : ∀ g : exponentBox ρ D → K, (∀ a, g a ∈ z) → (∃ a, IsUnitIn z (g a)) →
        ∃ d, IsUnitIn z (∑ a, g a * coeff d (monomialProduct D F G a.1)) := by
      intro g hg hgu
      obtain ⟨a, ha⟩ := hgu
      have hqz : ∀ β, (polynomialOnBox D g).coeff β ∈ z := by
        intro β
        rw [coeff_polynomialOnBox]
        split_ifs
        · exact hg _
        · exact z.zero_mem
      obtain ⟨d, hd⟩ := hR.2 D (polynomialOnBox D g) hqz ⟨a.1, by rw [coeff_polynomialOnBox_of_mem]; exact ha⟩
        (degreeOf_polynomialOnBox_le g)
      refine ⟨d, ?_⟩
      rw [coeff_homogenizedSum (support_polynomialOnBox_subset g)] at hd
      simpa only [coeff_polynomialOnBox_of_mem] using hd
    obtain ⟨d, hd⟩ := exists_isUnitIn_sum_mul_map_of_dominates φ z z' hD hz' (fun d (a : exponentBox ρ D) => coeff d (monomialProduct D F G a.1)) hv hP
      (fun a => q'.coeff a.1) (fun a => hq'z a.1) ⟨⟨α₀, hα₀S⟩, hα₀⟩
    refine ⟨d, ?_⟩
    rw [coeff_homogenizedSum hsupp]
    simp only [monomialProduct_map, coeff_map]
    exact hd

theorem ratiosAlgIndependentAppendVariables : RatiosAlgIndependentAppendVariables k := by
  intro K _ _ σ σ' z e s e' he he' hdis hz ρ F G hR
  classical
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · simp only [Fin.append_left]
      exact ⟨hasCoeffsIn_renameVars z e (hR.1 i).1, hasCoeffsIn_renameVars z e (hR.1 i).2.1,
        hasUnitCoeff_renameVars z he (hR.1 i).2.2⟩
    · simp only [Fin.append_right]
      refine ⟨hasCoeffsIn_add z (hasCoeffsIn_one z) (hasCoeffsIn_X z _), hasCoeffsIn_one z, ⟨0, ?_⟩⟩
      rw [coeff_zero_one]
      exact isUnitIn_one z
  · intro D q hqz hqu hdeg
    have hsupp := support_subset_exponentBox_of_degreeOf_le hdeg
    set U := (exponentBox (ρ + s) D).filter (fun ν => IsUnitIn z (q.coeff ν)) with hU
    have hUne : U.Nonempty := by
      obtain ⟨ν₀, h₀⟩ := hqu
      exact ⟨ν₀, Finset.mem_filter.mpr ⟨hsupp (MvPolynomial.mem_support_iff.mpr h₀.2.1), h₀⟩⟩
    obtain ⟨ν₁, hν₁U, hmax⟩ := Finset.exists_max_image U (fun ν => ∑ a, rightExponent ν a) hUne
    rw [Finset.mem_filter] at hν₁U
    set γ := rightExponent ν₁ with hγ
    have hγbox : γ ∈ exponentBox s D := ((mem_exponentBox_add_iff ν₁).mp hν₁U.1).2
    have hαbox : leftExponent ν₁ ∈ exponentBox ρ D := ((mem_exponentBox_add_iff ν₁).mp hν₁U.1).1
    set g : exponentBox ρ D → K := fun a => q.coeff (finAppendExponent a.1 γ) with hg
    have hgz : ∀ β, (polynomialOnBox D g).coeff β ∈ z := by
      intro β
      rw [coeff_polynomialOnBox]
      split_ifs
      · exact hqz _
      · exact z.zero_mem
    have hgu : IsUnitIn z ((polynomialOnBox D g).coeff (leftExponent ν₁)) := by
      rw [coeff_polynomialOnBox, dif_pos hαbox]
      simp only [hg, hγ, finAppendExponent_leftExponent_rightExponent]
      exact hν₁U.2
    obtain ⟨d, hd⟩ := hR.2 D (polynomialOnBox D g) hgz ⟨leftExponent ν₁, hgu⟩ (degreeOf_polynomialOnBox_le g)
    rw [coeff_homogenizedSum (support_polynomialOnBox_subset g)] at hd
    simp only [coeff_polynomialOnBox_of_mem, hg] at hd
    have hS : (∑ a : exponentBox ρ D, q.coeff (finAppendExponent a.1 γ) * coeff d (monomialProduct D F G a.1)) =
        ∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α γ) * coeff d (monomialProduct D F G α) :=
      Finset.sum_coe_sort (exponentBox ρ D) (fun α => q.coeff (finAppendExponent α γ) * coeff d (monomialProduct D F G α))
    rw [hS] at hd
    have hsm : ∀ β ∈ (exponentBox s D).erase γ,
        (∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α β) *
          (coeff d (monomialProduct D F G α) * coeff γ (onePlusXPowProd (K := K) β))) ∈ nonUnitsIn z := by
      intro β hβ
      obtain ⟨hne, hβbox⟩ := Finset.mem_erase.mp hβ
      by_cases hc : coeff γ (onePlusXPowProd (K := K) β) = 0
      · simp only [hc, mul_zero, Finset.sum_const_zero]
        exact zero_mem_nonUnitsIn z
      · have hle : γ ≤ β := (coeffSupportLe_onePlusXPowProd β).1 γ hc
        have hle' : ∀ a, γ a ≤ β a := fun a => (Finsupp.le_def.mp hle) a
        have hlt : ∑ a, γ a < ∑ a, β a := by
          have hex : ∃ a, γ a ≠ β a := by
            by_contra hh
            simp only [not_exists, not_not] at hh
            exact hne (Finsupp.ext fun a => (hh a).symm)
          obtain ⟨a, ha⟩ := hex
          exact Finset.sum_lt_sum (fun a _ => hle' a)
            ⟨a, Finset.mem_univ _, lt_of_le_of_ne (hle' a) ha⟩
        refine sum_mem_nonUnitsIn z hz _ _ fun α hα => ?_
        rw [mul_comm]
        refine mul_mem_nonUnitsIn z (z.mul_mem (hasCoeffsIn_monomialProduct z F G (fun i => (hR.1 i).1)
          (fun i => (hR.1 i).2.1) α d) (hasCoeffsIn_onePlusXPowProd z β γ)) ⟨hqz _, fun hu => ?_⟩
        have hmem : finAppendExponent α β ∈ U := Finset.mem_filter.mpr
          ⟨(mem_exponentBox_add_iff _).mpr (by rw [leftExponent_finAppendExponent, rightExponent_finAppendExponent]; exact ⟨hα, hβbox⟩), hu⟩
        have hm := hmax _ hmem
        simp only [rightExponent_finAppendExponent] at hm
        exact absurd (lt_of_lt_of_le hlt hm) (lt_irrefl _)
    refine ⟨Finsupp.mapDomain e d + Finsupp.mapDomain e' γ, ?_⟩
    rw [coeff_homogenizedSum_finAppend he he' hdis F G q hsupp d γ, ← Finset.add_sum_erase _ _ hγbox]
    have hγterm : (∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α γ) *
        (coeff d (monomialProduct D F G α) * coeff γ (onePlusXPowProd (K := K) γ))) =
        ∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α γ) * coeff d (monomialProduct D F G α) := by
      rw [(coeffSupportLe_onePlusXPowProd γ).2]
      simp only [mul_one]
    rw [hγterm]
    have hRn := sum_mem_nonUnitsIn z hz _ _ hsm
    rcases isUnitIn_or_mem_nonUnitsIn z (z.add_mem hd.1 hRn.1) with h | h
    · exact h
    · exfalso
      have hneg := mul_mem_nonUnitsIn z (z.neg_mem z.one_mem) hRn
      have h2 := add_mem_nonUnitsIn z hz h hneg
      rw [neg_one_mul, add_neg_cancel_right] at h2
      exact h2.2 hd

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end RatiosIndependenceUnderMap

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEIffRankEverywhere_of_gaussPointExistsUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : CodimLEIffRankEverywhere k :=
  codAll_of_modelProperties k hM (rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI)

theorem codimLEOnModel_of_gaussPointExistsUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : CodimLEOnModel k :=
  codimLEOnModel k hV hI hP hM (rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI) (ratiosAlgIndependentMap k)

theorem codimLEOnCube_of_gaussPointExistsUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : CodimLEOnCube k :=
  codimLEOnCube_of_codimLEIffRankEverywhere k (codimLEIffRankEverywhere_of_gaussPointExistsUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointExistsUnique) (ratiosAlgIndependentMap k)
    (ratiosAlgIndependentAppendVariables k) (cubeWordsExist k) hB hV

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
