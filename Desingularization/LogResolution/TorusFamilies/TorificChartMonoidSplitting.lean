module

public import Desingularization.CommutativeAlgebra.Saturation
public import Desingularization.LogResolution.TorusFamilies.TorificCharts
public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

section WeightZeroClosure

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {Λ : Type} [AddCommGroup Λ]

theorem zsmul_mem_of_neg_mem {P : AddSubmonoid Λ} {ν : Λ} (h1 : ν ∈ P) (h2 : -ν ∈ P) (k : ℤ) : k • ν ∈ P := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul]; exact P.nsmul_mem h1 n
  · rw [neg_smul, ← smul_neg, natCast_zsmul]; exact P.nsmul_mem h2 n

theorem exists_sub_eq_of_mem_closure {P : AddSubmonoid Λ} {x : Λ} (hx : x ∈ AddSubgroup.closure (P : Set Λ)) :
    ∃ a ∈ P, ∃ b ∈ P, x = a - b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, P.zero_mem, by simp⟩
  | zero => exact ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, P.add_mem ha hc, b + d, P.add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

theorem exists_finite_residues_mod_closure_weight_zero (P : AddSubmonoid Λ) (hfg : P.FG) (wt : Λ →+ ℤ) (ν : Λ) (h1 : ν ∈ P) (h2 : -ν ∈ P)
    (q : ℤ) (M : ℕ) (hq : q * wt ν = M) (hM : 0 < M) :
    ∃ G : Set Λ, G.Finite ∧ (∀ x ∈ G, x ∈ P ∧ wt x = 0) ∧ ∀ l : ℤ, ∃ S : Set Λ, S.Finite ∧
      (∀ s ∈ S, s ∈ P ∧ wt s = l) ∧ ∀ m ∈ P, wt m = l → ∃ s ∈ S, m - s ∈ AddSubmonoid.closure G := by
  classical
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  have hsP : ∀ h ∈ s, h ∈ P := fun h hh => hs ▸ AddSubmonoid.subset_closure hh
  have hlam : wt ν ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; omega
  let gen : Λ → Λ := fun h => M • h - (q * wt h) • ν
  have hgen0 : ∀ h, wt (gen h) = 0 := by
    intro h
    simp only [gen, map_sub, map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul]
    linear_combination (-(wt h)) * hq
  have hgenP : ∀ h ∈ P, gen h ∈ P := by
    intro h hh
    simp only [gen, sub_eq_add_neg, ← neg_smul]
    exact P.add_mem (P.nsmul_mem hh M) (zsmul_mem_of_neg_mem h1 h2 _)
  refine ⟨gen '' (s : Set Λ), s.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨hgenP h (hsP h hh), hgen0 h⟩
  intro l
  let red : (s → Fin M) → Λ := fun f =>
    (∑ i : s, (f i : ℕ) • (i : Λ)) + ((l - wt (∑ i : s, (f i : ℕ) • (i : Λ))) / wt ν) • ν
  refine ⟨Set.range red ∩ {x | x ∈ P ∧ wt x = l}, (Set.finite_range red).subset Set.inter_subset_left,
    fun x hx => hx.2, ?_⟩
  intro m hm hml
  rw [← hs, AddSubmonoid.mem_closure_finset'] at hm
  obtain ⟨a, rfl⟩ := hm
  let f : s → Fin M := fun i => ⟨a i % M, Nat.mod_lt _ hM⟩
  let t : s → ℕ := fun i => a i / M
  let K : ℤ := ∑ i : s, (t i : ℤ) * (q * wt (i : Λ))
  have hdec : ∑ i : s, a i • (i : Λ) = (∑ i : s, (f i : ℕ) • (i : Λ)) + ∑ i : s, t i • (M • (i : Λ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, t]
    rw [← mul_smul, ← add_smul, Nat.mod_add_div']
  have hKν : K • ν = ∑ i : s, t i • ((q * wt (i : Λ)) • ν) := by
    simp only [K, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, smul_smul]
  have hdiff : (∑ i : s, a i • (i : Λ)) - ((∑ i : s, (f i : ℕ) • (i : Λ)) + K • ν) = ∑ i : s, t i • gen i := by
    rw [hdec, hKν]; simp only [gen, smul_sub, Finset.sum_sub_distrib]; abel
  have hrP : (∑ i : s, (f i : ℕ) • (i : Λ)) + K • ν ∈ P :=
    P.add_mem (AddSubmonoid.sum_mem _ fun i _ => P.nsmul_mem (hsP _ i.2) _) (zsmul_mem_of_neg_mem h1 h2 K)
  have hwd : wt (∑ i : s, t i • gen i) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_; rw [map_nsmul, hgen0 i, smul_zero]
  have hwr : wt ((∑ i : s, (f i : ℕ) • (i : Λ)) + K • ν) = l := by
    have := congrArg wt hdiff; rw [map_sub, hml, hwd] at this; linarith
  have hK : K = (l - wt (∑ i : s, (f i : ℕ) • (i : Λ))) / wt ν := by
    apply Int.eq_ediv_of_mul_eq_right hlam
    rw [map_add, map_zsmul, smul_eq_mul] at hwr; linarith
  refine ⟨_, ⟨⟨f, ?_⟩, hrP, hwr⟩, ?_⟩
  · simp only [red]; rw [← hK]
  · rw [hdiff]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_image_of_mem gen (Finset.mem_coe.2 i.2))) _

theorem fg_inf_ker (P : AddSubmonoid Λ) (hfg : P.FG) (wt : Λ →+ ℤ) (ν : Λ) (h1 : ν ∈ P) (h2 : -ν ∈ P)
    (q : ℤ) (M : ℕ) (hq : q * wt ν = M) (hM : 0 < M) :
    (P ⊓ wt.ker.toAddSubmonoid).FG := by
  obtain ⟨G, hGf, hG, hS⟩ := exists_finite_residues_mod_closure_weight_zero P hfg wt ν h1 h2 q M hq hM
  obtain ⟨S, hSf, hSP, hSm⟩ := hS 0
  rw [AddSubmonoid.fg_iff]
  refine ⟨G ∪ S, le_antisymm ?_ ?_, hGf.union hSf⟩
  · rw [AddSubmonoid.closure_le]; rintro x (hx | hx)
    · exact AddSubmonoid.mem_inf.2 ⟨(hG x hx).1, AddMonoidHom.mem_ker.2 (hG x hx).2⟩
    · exact AddSubmonoid.mem_inf.2 ⟨(hSP x hx).1, AddMonoidHom.mem_ker.2 (hSP x hx).2⟩
  · intro m hm
    obtain ⟨hmP, hm0⟩ := AddSubmonoid.mem_inf.1 hm
    obtain ⟨s', hs', hms⟩ := hSm m hmP (AddMonoidHom.mem_ker.1 hm0)
    have : m = s' + (m - s') := by abel
    rw [this]
    exact add_mem (AddSubmonoid.subset_closure (Or.inr hs'))
      (AddSubmonoid.closure_mono Set.subset_union_left hms)

theorem exists_weight_zero_sub_eq_of_mem_closure (P : AddSubmonoid Λ) (wt : Λ →+ ℤ) (ν : Λ) (h1 : ν ∈ P) (h2 : -ν ∈ P)
    (q : ℤ) (M : ℕ) (hq : q * wt ν = M) (hM : 0 < M) {x : Λ}
    (hx : x ∈ AddSubgroup.closure (P : Set Λ)) (hx0 : wt x = 0) :
    ∃ a ∈ P, ∃ b ∈ P, wt a = 0 ∧ wt b = 0 ∧ x = a - b := by
  obtain ⟨m, hm, m', hm', rfl⟩ := exists_sub_eq_of_mem_closure hx
  have hw : wt m = wt m' := by rw [map_sub] at hx0; linarith
  have hM1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
  have hc : (M - 1) • m + (-(q * wt m')) • ν ∈ P := P.add_mem (P.nsmul_mem hm _) (zsmul_mem_of_neg_mem h1 h2 _)
  refine ⟨m + ((M - 1) • m + (-(q * wt m')) • ν), P.add_mem hm hc,
    m' + ((M - 1) • m + (-(q * wt m')) • ν), P.add_mem hm' hc, ?_, ?_, by abel⟩
  · simp only [map_add, map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul, hM1, hw]
    linear_combination (-(wt m')) * hq
  · simp only [map_add, map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul, hM1, hw]
    linear_combination (-(wt m')) * hq

theorem exists_orderUnit_of_fg (P : AddSubmonoid Λ) (hfg : P.FG) : ∃ u ∈ P, ∀ a ∈ P, ∃ n : ℕ, n • u - a ∈ P := by
  classical
  obtain ⟨s, rfl⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  refine ⟨∑ x ∈ s, x, AddSubmonoid.sum_mem _ fun x hx => AddSubmonoid.subset_closure hx, fun a ha => ?_⟩
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [one_smul, ← Finset.sum_erase_add _ _ hx, add_sub_cancel_right]
    exact AddSubmonoid.sum_mem _ fun y hy => AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hy)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (n + m) • (∑ x ∈ s, x) - (x + y) = (n • (∑ x ∈ s, x) - x) + (m • (∑ x ∈ s, x) - y) := by
      rw [add_smul]; abel
    rw [this]; exact add_mem hn hm

theorem nsmul_sub_mem_of_sub_nsmul_mem (P : AddSubmonoid Λ) {u b : Λ} (hu : u ∈ P) {N n : ℕ} (hn : 0 < n) (h : N • u - n • b ∈ P) :
    n • (N • u - b) ∈ P := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : (k + 1) • (N • u - b) = (N • u - (k + 1) • b) + (k * N) • u := by
    simp only [add_smul, one_smul, smul_sub, mul_smul]; abel
  rw [this]; exact add_mem h (P.nsmul_mem hu _)

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end WeightZeroClosure

section SplitWithOrderUnit

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting
open Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation

theorem fg_comap_subtype {Λ : Type} [AddCommGroup Λ] (T : AddSubgroup Λ) (P : AddSubmonoid Λ)
    (hPT : ∀ x ∈ P, x ∈ T) (hfg : P.FG) : (P.comap T.subtype).FG := by
  classical
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  rw [AddSubmonoid.fg_iff]
  refine ⟨T.subtype ⁻¹' (s : Set Λ), le_antisymm ?_ ?_,
    s.finite_toSet.preimage (fun a _ b _ h => Subtype.ext h)⟩
  · rw [AddSubmonoid.closure_le]; intro x hx
    show (x : Λ) ∈ P
    rw [← hs]; exact AddSubmonoid.subset_closure hx
  · intro x hx
    have hx' : (x : Λ) ∈ AddSubmonoid.closure (s : Set Λ) := by rw [hs]; exact hx
    suffices H : ∀ y (hy : y ∈ AddSubmonoid.closure (s : Set Λ)) (hyT : y ∈ T),
        (⟨y, hyT⟩ : T) ∈ AddSubmonoid.closure (T.subtype ⁻¹' (s : Set Λ)) from H _ hx' x.2
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy => intro hyT; exact AddSubmonoid.subset_closure hy
    | zero => intro _; exact zero_mem _
    | add y z hy hz ihy ihz =>
      intro _
      have hyT := hPT y (hs ▸ hy)
      have hzT := hPT z (hs ▸ hz)
      exact add_mem (ihy hyT) (ihz hzT)

theorem exists_addEquiv_fin_int {Λ₀ : Type} [AddCommGroup Λ₀] [Module.Free ℤ Λ₀] [Module.Finite ℤ Λ₀]
    (T : AddSubgroup Λ₀) : ∃ n : ℕ, Nonempty (T ≃+ (Fin n → ℤ)) := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ₀) (AddSubgroup.toIntSubmodule T)
  let e0 : T ≃+ AddSubgroup.toIntSubmodule T :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  exact ⟨n, ⟨e0.trans b.equivFun.toAddEquiv⟩⟩

theorem isSplitWithOrderUnit_of_addEquiv_prod {Λ' Λ'' ι : Type} [AddCommGroup Λ'] [AddCommGroup Λ''] [Fintype ι] {n : ℕ}
    (e : Λ' ≃+ Λ'' × (ι → ℤ)) (e'' : Λ'' ≃+ (Fin n → ℤ)) (P : AddSubmonoid Λ'') (hfg : P.FG)
    (hgen : ∀ x : Λ'', ∃ a ∈ P, ∃ b ∈ P, x = a - b) (Q' : Set Λ')
    (hQ : ∀ x, x ∈ Q' ↔ ∃ m : ℕ, 0 < m ∧ (e (m • x)).1 ∈ P ∧ ∀ j, 0 ≤ (e (m • x)).2 j) (a₀ : Λ')
    (h2 : (e a₀).2 = 0) (h1 : (e a₀).1 ∈ P) (hu : ∀ a ∈ P, ∃ N : ℕ, N • (e a₀).1 - a ∈ P) :
    IsSplitWithOrderUnit Q' a₀ := by
  classical
  let eι : (ι → ℤ) ≃+ (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun t => t ∘ (Fintype.equivFin ι).symm, invFun := fun s => s ∘ Fintype.equivFin ι,
      left_inv := fun t => by funext j; simp, right_inv := fun s => by funext j; simp,
      map_add' := fun _ _ => rfl }
  let ψ : Λ' ≃+ (Fin n → ℤ) × (Fin (Fintype.card ι) → ℤ) := e.trans (AddEquiv.prodCongr e'' eι)
  have hψ1 : ∀ x, (ψ x).1 = e'' (e x).1 := fun _ => rfl
  have hψ2 : ∀ x j, (ψ x).2 j = (e x).2 ((Fintype.equivFin ι).symm j) := fun _ _ => rfl
  let P' : AddSubmonoid (Fin n → ℤ) := P.map e''.toAddMonoidHom
  have hP' : ∀ z, z ∈ P' ↔ e''.symm z ∈ P := fun z => AddSubmonoid.mem_map_equiv
  refine ⟨n, Fintype.card ι, ψ, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation P', Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation _ (hfg.map _), Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro z _
    obtain ⟨a, ha, b, hb, hz⟩ := hgen (e''.symm z)
    have : z = e'' a - e'' b := by rw [← map_sub, ← hz]; simp
    rw [this]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((hP' _).2 (by simpa using ha))))
      (AddSubgroup.subset_closure (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((hP' _).2 (by simpa using hb))))
  · intro x
    rw [hQ, hψ1, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation]
    constructor
    · rintro ⟨m, hm, hP, hnn⟩
      refine ⟨⟨m, hm, (hP' _).2 ?_⟩, fun j => ?_⟩
      · rw [← map_nsmul, AddEquiv.symm_apply_apply]; rwa [map_nsmul] at hP
      · rw [hψ2]
        have := hnn ((Fintype.equivFin ι).symm j)
        rw [map_nsmul, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
        exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm)).1 this
    · rintro ⟨⟨m, hm, hP⟩, hnn⟩
      refine ⟨m, hm, ?_, fun j => ?_⟩
      · rw [hP', ← map_nsmul, AddEquiv.symm_apply_apply] at hP; rwa [map_nsmul]
      · have := hnn (Fintype.equivFin ι j)
        rw [hψ2, Equiv.symm_apply_apply] at this
        rw [map_nsmul, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul]
        exact mul_nonneg (by positivity) this
  · funext j; rw [hψ2, h2]; rfl
  · exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((hP' _).2 (by rw [hψ1]; simpa using h1))
  · rintro a ⟨m, hm, ha⟩
    rw [hP'] at ha
    obtain ⟨N, hN⟩ := hu _ (show m • e''.symm a ∈ P by rwa [map_nsmul] at ha)
    refine ⟨N, m, hm, (hP' _).2 ?_⟩
    rw [hψ1, map_nsmul, map_sub, map_nsmul, AddEquiv.symm_apply_apply]
    exact nsmul_sub_mem_of_sub_nsmul_mem P h1 hm hN

theorem isSplitWithOrderUnit_of_addSubgroup_prod {Λ₀ : Type} [AddCommGroup Λ₀] [Module.Free ℤ Λ₀] [Module.Finite ℤ Λ₀] {Λ' ι : Type}
    [AddCommGroup Λ'] [Fintype ι] (T : AddSubgroup Λ₀) (e : Λ' ≃+ T × (ι → ℤ)) (P : AddSubmonoid Λ₀)
    (hPT : ∀ x ∈ P, x ∈ T) (hfg : P.FG) (hgen : ∀ x ∈ T, ∃ a ∈ P, ∃ b ∈ P, x = a - b) (Q' : Set Λ')
    (hQ : ∀ x, x ∈ Q' ↔ ∃ m : ℕ, 0 < m ∧ ((e (m • x)).1 : Λ₀) ∈ P ∧ ∀ j, 0 ≤ (e (m • x)).2 j) (a₀ : Λ')
    (h2 : (e a₀).2 = 0) (h1 : ((e a₀).1 : Λ₀) ∈ P)
    (hu : ∀ a ∈ P, ∃ N : ℕ, N • ((e a₀).1 : Λ₀) - a ∈ P) : IsSplitWithOrderUnit Q' a₀ := by
  obtain ⟨n, ⟨e''⟩⟩ := exists_addEquiv_fin_int T
  refine isSplitWithOrderUnit_of_addEquiv_prod e e'' (P.comap T.subtype) (fg_comap_subtype T P hPT hfg) ?_ Q' hQ a₀ h2 h1 ?_
  · intro x
    obtain ⟨a, ha, b, hb, hx⟩ := hgen x x.2
    exact ⟨⟨a, hPT a ha⟩, ha, ⟨b, hPT b hb⟩, hb, Subtype.ext hx⟩
  · intro a ha
    obtain ⟨N, hN⟩ := hu a ha
    exact ⟨N, hN⟩

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end SplitWithOrderUnit

section ConeVanishingOn

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {r c : ℕ}

def nu (r c : ℕ) : ExponentLattice r c := (0, 0, 1)

def yBasis (r : ℕ) {c : ℕ} (j : Fin c) : ExponentLattice r c := (0, Pi.single j 1, 0)

def coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (F : Set (Fin c)) : AddSubmonoid (ExponentLattice r c) where
  carrier := {x | x ∈ extendedMonoid Q c ∧ ∀ j ∈ F, x.2.1 j = 0}
  zero_mem' := ⟨⟨Q.zero_mem, fun _ => le_refl _⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨⟨ha1, ha2⟩, ha3⟩ ⟨⟨hb1, hb2⟩, hb3⟩
    refine ⟨⟨Q.add_mem ha1 hb1, fun j => ?_⟩, fun j hj => ?_⟩
    · show 0 ≤ a.2.1 j + b.2.1 j; linarith [ha2 j, hb2 j]
    · show a.2.1 j + b.2.1 j = 0; rw [ha3 j hj, hb3 j hj, add_zero]

theorem mem_coneVanishingOn {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin c)} {x : ExponentLattice r c} :
    x ∈ coneVanishingOn Q c F ↔ x.1 ∈ Q ∧ (∀ j, 0 ≤ x.2.1 j) ∧ ∀ j ∈ F, x.2.1 j = 0 := by
  show (x.1 ∈ Q ∧ ∀ j, 0 ≤ x.2.1 j) ∧ _ ↔ _; exact and_assoc

theorem nu_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin c)) : nu r c ∈ coneVanishingOn Q c F :=
  mem_coneVanishingOn.2 ⟨Q.zero_mem, fun _ => le_refl _, fun _ _ => rfl⟩

theorem neg_nu_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin c)) : -nu r c ∈ coneVanishingOn Q c F :=
  mem_coneVanishingOn.2 ⟨by simp [nu], fun _ => by simp [nu], fun _ _ => by simp [nu]⟩

theorem eq_add_sum_yBasis_add_nu (x : ExponentLattice r c) (h : ∀ j, 0 ≤ x.2.1 j) :
    x = ((x.1, 0, 0) : ExponentLattice r c) + (∑ j, (x.2.1 j).toNat • yBasis r j) + x.2.2 • nu r c := by
  ext
  · simp [yBasis, nu, Prod.fst_sum]
  · rename_i j
    simp [yBasis, nu, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, h j]
  · simp [yBasis, nu, Prod.snd_sum]

theorem coneVanishingOn_fg {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG) (F : Set (Fin c)) : (coneVanishingOn Q c F).FG := by
  classical
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  rw [AddSubmonoid.fg_iff]
  let emb : (Fin r → ℤ) → ExponentLattice r c := fun a => (a, 0, 0)
  let G : Set (ExponentLattice r c) := emb '' (s : Set (Fin r → ℤ)) ∪ (yBasis r '' {j | j ∉ F}) ∪ {nu r c, -nu r c}
  refine ⟨G, le_antisymm ?_ ?_, ?_⟩
  · rw [AddSubmonoid.closure_le]
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩) | hx)
    · exact mem_coneVanishingOn.2 ⟨hs ▸ AddSubmonoid.subset_closure ha, fun _ => le_refl _, fun _ _ => rfl⟩
    · refine mem_coneVanishingOn.2 ⟨Q.zero_mem, fun j' => ?_, fun j' hj' => ?_⟩
      · simp only [yBasis, Pi.single_apply]; split_ifs <;> norm_num
      · have : j' ≠ j := fun h => hj (h ▸ hj')
        simp [yBasis, this]
    · rcases hx with rfl | rfl
      · exact nu_mem_coneVanishingOn Q F
      · exact neg_nu_mem_coneVanishingOn Q F
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_coneVanishingOn.1 hx
    have hemb : ∀ a ∈ Q, emb a ∈ AddSubmonoid.closure G := by
      intro a ha; rw [← hs] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem a ha => exact AddSubmonoid.subset_closure (Or.inl (Or.inl ⟨a, ha, rfl⟩))
      | zero => exact zero_mem _
      | add a b _ _ ha hb =>
        have : emb (a + b) = emb a + emb b := by simp [emb]
        rw [this]; exact add_mem ha hb
    have hn1 : nu r c ∈ AddSubmonoid.closure G := AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))
    have hn2 : -nu r c ∈ AddSubmonoid.closure G := AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))
    rw [eq_add_sum_yBasis_add_nu x h2]
    refine add_mem (add_mem (hemb _ h1) (AddSubmonoid.sum_mem _ fun j _ => ?_)) (zsmul_mem_of_neg_mem hn1 hn2 _)
    by_cases hj : j ∈ F
    · rw [h3 j hj]; simp
    · exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (show yBasis r j ∈ G from Or.inl (Or.inr (Set.mem_image_of_mem (yBasis r) hj)))) _
  · exact ((s.finite_toSet.image _).union ((Set.toFinite _).image _)).union (Set.toFinite _)

theorem exists_sub_eq_coneVanishingOn {Q : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (F : Set (Fin c)) (x : ExponentLattice r c) (hx : ∀ j ∈ F, x.2.1 j = 0) :
    ∃ a ∈ coneVanishingOn Q c F, ∃ b ∈ coneVanishingOn Q c F, x = a - b := by
  obtain ⟨a1, ha1, b1, hb1, h1⟩ := exists_sub_eq_of_mem_closure (P := Q) (x := x.1) (by rw [hgen]; trivial)
  refine ⟨(a1, fun j => max (x.2.1 j) 0, x.2.2),
    mem_coneVanishingOn.2 ⟨ha1, fun j => le_max_right _ _, fun j hj => by simp [hx j hj]⟩,
    (b1, fun j => max (-x.2.1 j) 0, 0),
    mem_coneVanishingOn.2 ⟨hb1, fun j => le_max_right _ _, fun j hj => by simp [hx j hj]⟩, ?_⟩
  ext
  · simp [h1]
  · simp
  · simp

theorem mem_extendedMonoid_of_nsmul_mem {Q : AddSubmonoid (Fin r → ℤ)} (hsat : IsSaturated Q) (x : ExponentLattice r c) (m : ℕ) (hm : 0 < m)
    (h : m • x ∈ extendedMonoid Q c) : x ∈ extendedMonoid Q c := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hsat _ m hm h1, fun j => ?_⟩
  have := h2 j
  change 0 ≤ m • x.2.1 j at this
  rw [nsmul_eq_mul] at this
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm)).1 this

theorem mem_extendedMonoid_of_mem_coneVanishingOn {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin c)} {x : ExponentLattice r c} (h : x ∈ coneVanishingOn Q c F) :
    x ∈ extendedMonoid Q c := ⟨(mem_coneVanishingOn.1 h).1, (mem_coneVanishingOn.1 h).2.1⟩

theorem exists_finite_residues_extendedMonoid_weight {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG) (wt : ExponentLattice r c →+ ℤ) (q : ℤ) (M : ℕ)
    (hq : q * wt (0, 0, 1) = M) (hM : 0 < M) (l : ℤ) :
    ∃ S : Set (ExponentLattice r c), S.Finite ∧ (∀ s ∈ S, s ∈ extendedMonoid Q c ∧ wt s = l) ∧
      ∀ m ∈ extendedMonoid Q c, wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid Q c := by
  obtain ⟨G, -, hG, hS⟩ := exists_finite_residues_mod_closure_weight_zero (coneVanishingOn Q c ∅) (coneVanishingOn_fg hfg ∅) wt (nu r c) (nu_mem_coneVanishingOn Q ∅) (neg_nu_mem_coneVanishingOn Q ∅) q M hq hM
  obtain ⟨S, hSf, hSP, hSm⟩ := hS l
  refine ⟨S, hSf, fun s hs => ⟨mem_extendedMonoid_of_mem_coneVanishingOn (hSP s hs).1, (hSP s hs).2⟩, fun m hm hml => ?_⟩
  obtain ⟨s, hs, hms⟩ := hSm m (mem_coneVanishingOn.2 ⟨hm.1, hm.2, fun _ h => h.elim⟩) hml
  refine ⟨s, hs, ?_⟩
  have : AddSubmonoid.closure G ≤ coneVanishingOn Q c ∅ := AddSubmonoid.closure_le.2 fun x hx => (hG x hx).1
  exact mem_extendedMonoid_of_mem_coneVanishingOn (this hms)

theorem exists_isSplitWithOrderUnit_ker {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG) (hsat : IsSaturated Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (wt : ExponentLattice r c →+ ℤ) (q : ℤ) (M : ℕ)
    (hq : q * wt (0, 0, 1) = M) (hM : 0 < M) :
    ∃ a : wt.ker, IsSplitWithOrderUnit {x : wt.ker | (x : ExponentLattice r c) ∈ extendedMonoid Q c} a := by
  let P := coneVanishingOn Q c ∅ ⊓ wt.ker.toAddSubmonoid
  have hPfg : P.FG := fg_inf_ker _ (coneVanishingOn_fg hfg ∅) wt (nu r c) (nu_mem_coneVanishingOn Q ∅) (neg_nu_mem_coneVanishingOn Q ∅) q M hq hM
  obtain ⟨u, huP, hu⟩ := exists_orderUnit_of_fg P hPfg
  have huk : u ∈ wt.ker := (AddSubmonoid.mem_inf.1 huP).2
  let e : wt.ker ≃+ wt.ker × (Fin 0 → ℤ) := AddEquiv.prodUnique.symm
  have he : ∀ y, (e y).1 = y := fun y => rfl
  refine ⟨⟨u, huk⟩, isSplitWithOrderUnit_of_addSubgroup_prod wt.ker e P (fun x hx => (AddSubmonoid.mem_inf.1 hx).2) hPfg ?_ _ ?_ _
    (Subsingleton.elim _ _) huP hu⟩
  · intro x hx
    have hxc : x ∈ AddSubgroup.closure ((coneVanishingOn Q c ∅ : AddSubmonoid (ExponentLattice r c)) : Set (ExponentLattice r c)) := by
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_sub_eq_coneVanishingOn hgen ∅ x (fun _ h => h.elim)
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
    obtain ⟨a, ha, b, hb, ha0, hb0, rfl⟩ := exists_weight_zero_sub_eq_of_mem_closure _ wt (nu r c) (nu_mem_coneVanishingOn Q ∅) (neg_nu_mem_coneVanishingOn Q ∅) q M hq hM
      hxc (AddMonoidHom.mem_ker.1 hx)
    exact ⟨a, AddSubmonoid.mem_inf.2 ⟨ha, AddMonoidHom.mem_ker.2 ha0⟩, b,
      AddSubmonoid.mem_inf.2 ⟨hb, AddMonoidHom.mem_ker.2 hb0⟩, rfl⟩
  · intro x
    constructor
    · intro hx
      refine ⟨1, one_pos, ?_, fun j => j.elim0⟩
      rw [one_smul, he]
      exact AddSubmonoid.mem_inf.2 ⟨mem_coneVanishingOn.2 ⟨hx.1, hx.2, fun _ h => h.elim⟩, x.2⟩
    · rintro ⟨m, hm, hP, -⟩
      rw [he] at hP
      obtain ⟨h1, -⟩ := AddSubmonoid.mem_inf.1 hP
      exact mem_extendedMonoid_of_nsmul_mem hsat _ m hm (mem_extendedMonoid_of_mem_coneVanishingOn h1)

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end ConeVanishingOn

section FreePartProjection

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {r c M : ℕ} (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def zeroDirections : Finset (Fin c) := Finset.univ.filter fun j => ∀ l, (g l).2.1 j = 0

theorem mem_zeroDirections {g : Fin M → ExponentLattice r c} {j : Fin c} : j ∈ zeroDirections g ↔ ∀ l, (g l).2.1 j = 0 := by
  simp [zeroDirections]

def weightResidue (j : Fin c) : Fin M :=
  ⟨(wt (yBasis r j) % (M : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos (wt (yBasis r j)) (by exact_mod_cast hM : (0 : ℤ) < M)
    have h2 := Int.emod_nonneg (wt (yBasis r j)) (by omega : (M : ℤ) ≠ 0)
    omega⟩

theorem coe_weightResidue (j : Fin c) : (((weightResidue wt hM j : ℕ)) : ℤ) = wt (yBasis r j) % (M : ℤ) := by
  have h2 := Int.emod_nonneg (wt (yBasis r j)) (by omega : (M : ℤ) ≠ 0)
  simp [weightResidue, Int.toNat_of_nonneg h2]

def shiftedGenerator (j : Fin c) : ExponentLattice r c := g (weightResidue wt hM j) + ((wt (yBasis r j) / M) * q) • nu r c

def adjustedY (j : Fin c) : ExponentLattice r c := yBasis r j - shiftedGenerator wt g q hM j

theorem weight_shiftedGenerator (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M) (j : Fin c) :
    wt (shiftedGenerator wt g q hM j) = wt (yBasis r j) := by
  simp only [shiftedGenerator, map_add, map_zsmul, smul_eq_mul, hg, coe_weightResidue]
  have := Int.emod_add_ediv_mul (wt (yBasis r j)) (M : ℤ)
  linear_combination this + (wt (yBasis r j) / M) * hq

theorem weight_adjustedY (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M) (j : Fin c) :
    wt (adjustedY wt g q hM j) = 0 := by
  simp [adjustedY, weight_shiftedGenerator wt g q hM hg hq]

theorem adjustedY_coord {i : Fin c} (hi : i ∈ zeroDirections g) (j : Fin c) :
    (adjustedY wt g q hM j).2.1 i = if i = j then 1 else 0 := by
  have := (mem_zeroDirections.1 hi) (weightResidue wt hM j)
  simp [adjustedY, shiftedGenerator, yBasis, nu, Pi.single_apply, this]

theorem sum_adjustedY_coord (t : Fin c → ℤ) {i : Fin c} (hi : i ∈ zeroDirections g) :
    (∑ j ∈ zeroDirections g, t j • adjustedY wt g q hM j).2.1 i = t i := by
  simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
    adjustedY_coord wt g q hM hi, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp [hi]

def projFreePart : ExponentLattice r c →+ ExponentLattice r c where
  toFun x := x - ∑ j ∈ zeroDirections g, x.2.1 j • adjustedY wt g q hM j
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem projFreePart_apply (x : ExponentLattice r c) : projFreePart wt g q hM x = x - ∑ j ∈ zeroDirections g, x.2.1 j • adjustedY wt g q hM j := rfl

theorem projFreePart_coord_eq_zero (x : ExponentLattice r c) {i : Fin c} (hi : i ∈ zeroDirections g) : (projFreePart wt g q hM x).2.1 i = 0 := by
  rw [projFreePart_apply, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, sum_adjustedY_coord wt g q hM (fun j => x.2.1 j) hi, sub_self]

theorem projFreePart_of_coord_eq_zero {x : ExponentLattice r c} (hx : ∀ i ∈ zeroDirections g, x.2.1 i = 0) : projFreePart wt g q hM x = x := by
  rw [projFreePart_apply, Finset.sum_eq_zero fun j hj => by rw [hx j hj, zero_smul], sub_zero]

theorem projFreePart_add_sum (x : ExponentLattice r c) : projFreePart wt g q hM x + ∑ j ∈ zeroDirections g, x.2.1 j • adjustedY wt g q hM j = x := by
  rw [projFreePart_apply, sub_add_cancel]

theorem weight_projFreePart (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M) (x : ExponentLattice r c) :
    wt (projFreePart wt g q hM x) = wt x := by
  rw [projFreePart_apply, map_sub, map_sum,
    Finset.sum_eq_zero (fun j _ => by rw [map_zsmul, weight_adjustedY wt g q hM hg hq, smul_zero]), sub_zero]

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end FreePartProjection

section GeneratedMonoid

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {r c M : ℕ}

theorem yBasis_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) {F : Set (Fin c)} {j : Fin c} (hj : j ∉ F) :
    yBasis r j ∈ coneVanishingOn Q c F := by
  refine mem_coneVanishingOn.2 ⟨Q.zero_mem, fun j' => ?_, fun j' hj' => ?_⟩
  · simp only [yBasis, Pi.single_apply]; split_ifs <;> norm_num
  · have : j' ≠ j := fun h => hj (h ▸ hj')
    simp [yBasis, this]

theorem zsmul_nu_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin c)) (k : ℤ) : k • nu r c ∈ coneVanishingOn Q c F :=
  zsmul_mem_of_neg_mem (nu_mem_coneVanishingOn Q F) (neg_nu_mem_coneVanishingOn Q F) k

variable (Q : AddSubmonoid (Fin r → ℤ)) (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def generatedMonoid : AddSubmonoid (ExponentLattice r c) :=
  AddSubmonoid.closure (extendedMonoid Q c ∪ {z | ∃ l : Fin M, ∃ m ∈ extendedMonoid Q c, wt m = (l : ℕ) ∧ z = m - g l})

def generatedMonoidFree : AddSubmonoid (ExponentLattice r c) :=
  AddSubmonoid.closure ((coneVanishingOn Q c (zeroDirections g) : Set (ExponentLattice r c)) ∪
    {z | ∃ l : Fin M, ∃ m ∈ coneVanishingOn Q c (zeroDirections g), wt m = (l : ℕ) ∧ z = m - g l})

theorem generator_coord_eq_zero (l : Fin M) : ∀ i ∈ zeroDirections g, (g l).2.1 i = 0 := fun _ hi => mem_zeroDirections.1 hi l

theorem generator_mem_coneVanishingOn (hgQ : ∀ l, g l ∈ extendedMonoid Q c) (l : Fin M) : g l ∈ coneVanishingOn Q c (zeroDirections g) :=
  mem_coneVanishingOn.2 ⟨(hgQ l).1, (hgQ l).2, fun i hi => mem_zeroDirections.1 (Finset.mem_coe.1 hi) l⟩

theorem shiftedGenerator_mem_coneVanishingOn (hgQ : ∀ l, g l ∈ extendedMonoid Q c) (j : Fin c) : shiftedGenerator wt g q hM j ∈ coneVanishingOn Q c (zeroDirections g) :=
  add_mem (generator_mem_coneVanishingOn Q g hgQ _) (zsmul_nu_mem_coneVanishingOn Q _ _)

theorem projFreePart_mem_coneVanishingOn (hgQ : ∀ l, g l ∈ extendedMonoid Q c) {x : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c) :
    projFreePart wt g q hM x ∈ coneVanishingOn Q c (zeroDirections g) := by
  have heq : projFreePart wt g q hM x = (x - ∑ j ∈ zeroDirections g, x.2.1 j • yBasis r j) + ∑ j ∈ zeroDirections g, x.2.1 j • shiftedGenerator wt g q hM j := by
    simp only [projFreePart_apply, adjustedY, smul_sub, Finset.sum_sub_distrib]; abel
  rw [heq]
  refine add_mem ?_ (AddSubmonoid.sum_mem _ fun j _ => ?_)
  · refine mem_coneVanishingOn.2 ⟨?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, yBasis, smul_zero, Finset.sum_const_zero, sub_zero]
      exact hx.1
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd,
        Prod.smul_fst, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, yBasis, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs
      · simp
      · simpa using hx.2 i
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd,
        Prod.smul_fst, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, yBasis, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_coe.1 hi), sub_self]
  · have : x.2.1 j • shiftedGenerator wt g q hM j = (x.2.1 j).toNat • shiftedGenerator wt g q hM j := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hx.2 j)]
    rw [this]; exact AddSubmonoid.nsmul_mem _ (shiftedGenerator_mem_coneVanishingOn Q wt g q hM hgQ j) _

theorem adjustedY_mem_generatedMonoid (hq : q * wt (nu r c) = M) (j : Fin c) :
    adjustedY wt g q hM j ∈ generatedMonoid Q wt g := by
  refine AddSubmonoid.subset_closure (Or.inr ⟨weightResidue wt hM j, yBasis r j + (-((wt (yBasis r j) / M) * q)) • nu r c,
    mem_extendedMonoid_of_mem_coneVanishingOn (F := (∅ : Set (Fin c))) (add_mem (yBasis_mem_coneVanishingOn Q (Set.notMem_empty j)) (zsmul_nu_mem_coneVanishingOn Q _ _)), ?_, ?_⟩)
  · rw [coe_weightResidue, map_add, map_zsmul, smul_eq_mul]
    have := Int.emod_add_ediv_mul (wt (yBasis r j)) (M : ℤ)
    linear_combination (-1 : ℤ) * this - (wt (yBasis r j) / M) * hq
  · rw [adjustedY, shiftedGenerator, neg_smul]; abel

theorem generatedMonoidFree_le_generatedMonoid : generatedMonoidFree Q wt g ≤ generatedMonoid Q wt g := by
  rw [generatedMonoidFree, AddSubmonoid.closure_le]
  rintro x (hx | ⟨l, m, hm, hml, rfl⟩)
  · exact AddSubmonoid.subset_closure (Or.inl (mem_extendedMonoid_of_mem_coneVanishingOn hx))
  · exact AddSubmonoid.subset_closure (Or.inr ⟨l, m, mem_extendedMonoid_of_mem_coneVanishingOn hm, hml, rfl⟩)

theorem mem_generatedMonoid_iff (hgQ : ∀ l, g l ∈ extendedMonoid Q c) (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M)
    (x : ExponentLattice r c) : x ∈ generatedMonoid Q wt g ↔ projFreePart wt g q hM x ∈ generatedMonoidFree Q wt g ∧ ∀ i ∈ zeroDirections g, 0 ≤ x.2.1 i := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨l, m, hm, hml, rfl⟩
      · exact ⟨AddSubmonoid.subset_closure (Or.inl (projFreePart_mem_coneVanishingOn Q wt g q hM hgQ hx)), fun i _ => hx.2 i⟩
      · refine ⟨?_, fun i hi => ?_⟩
        · rw [map_sub, projFreePart_of_coord_eq_zero wt g q hM (generator_coord_eq_zero g l)]
          exact AddSubmonoid.subset_closure (Or.inr ⟨l, projFreePart wt g q hM m, projFreePart_mem_coneVanishingOn Q wt g q hM hgQ hm,
            by rw [weight_projFreePart wt g q hM hg hq, hml], rfl⟩)
        · rw [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, generator_coord_eq_zero g l i hi, sub_zero]; exact hm.2 i
    | zero => exact ⟨by rw [map_zero]; exact zero_mem _, fun _ _ => le_refl _⟩
    | add x y _ _ hx hy =>
      refine ⟨by rw [map_add]; exact add_mem hx.1 hy.1, fun i hi => ?_⟩
      show 0 ≤ x.2.1 i + y.2.1 i
      linarith [hx.2 i hi, hy.2 i hi]
  · rintro ⟨h1, h2⟩
    rw [← projFreePart_add_sum wt g q hM x]
    refine add_mem (generatedMonoidFree_le_generatedMonoid Q wt g h1) (AddSubmonoid.sum_mem _ fun j hj => ?_)
    have : x.2.1 j • adjustedY wt g q hM j = (x.2.1 j).toNat • adjustedY wt g q hM j := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (h2 j hj)]
    rw [this]; exact AddSubmonoid.nsmul_mem _ (adjustedY_mem_generatedMonoid Q wt g q hM hq j) _

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end GeneratedMonoid

section FreeLattice

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {r c M : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ)

def freeLattice : AddSubgroup (ExponentLattice r c) where
  carrier := {x | ∀ i ∈ zeroDirections g, x.2.1 i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    show a.2.1 i + b.2.1 i = 0
    rw [ha i hi, hb i hi, add_zero]
  neg_mem' := by
    intro a ha i hi
    show -a.2.1 i = 0
    rw [ha i hi, neg_zero]

theorem mem_freeLattice_of_mem_generatedMonoidFree : ∀ x ∈ generatedMonoidFree Q wt g, x ∈ freeLattice g := by
  intro x hx
  have hle : generatedMonoidFree Q wt g ≤ (freeLattice g).toAddSubmonoid := by
    rw [generatedMonoidFree, AddSubmonoid.closure_le]
    rintro y (hy | ⟨l, m, hm, hml, rfl⟩)
    · exact fun i hi => (mem_coneVanishingOn.1 hy).2.2 i (Finset.mem_coe.2 hi)
    · intro i hi
      show m.2.1 i - (g l).2.1 i = 0
      rw [(mem_coneVanishingOn.1 hm).2.2 i (Finset.mem_coe.2 hi), generator_coord_eq_zero g l i hi, sub_zero]
  exact hle hx

theorem mem_generatedMonoidFree_of_mem_coneVanishingOn {x : ExponentLattice r c} (hx : x ∈ coneVanishingOn Q c (zeroDirections g)) : x ∈ generatedMonoidFree Q wt g :=
  AddSubmonoid.subset_closure (Or.inl hx)

theorem exists_mem_generatedMonoidFree_sub_eq (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    ∀ x ∈ freeLattice g, ∃ a ∈ generatedMonoidFree Q wt g, ∃ b ∈ generatedMonoidFree Q wt g, x = a - b := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    exists_sub_eq_coneVanishingOn hgen (zeroDirections g : Set (Fin c)) x (fun i hi => hx i (Finset.mem_coe.1 hi))
  exact ⟨a, mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g ha, b, mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g hb, rfl⟩

theorem generatedMonoidFree_fg (hM : 0 < M) (hfg : Q.FG) (hq : q * wt (nu r c) = M) : (generatedMonoidFree Q wt g).FG := by
  obtain ⟨G, -, hG, hS⟩ :=
    exists_finite_residues_mod_closure_weight_zero (coneVanishingOn Q c (zeroDirections g)) (coneVanishingOn_fg hfg _) wt (nu r c) (nu_mem_coneVanishingOn Q _) (neg_nu_mem_coneVanishingOn Q _) q M hq hM
  choose S hSf hSP hSm using fun l : Fin M => hS ((l : ℕ) : ℤ)
  obtain ⟨s0, hs0⟩ := AddSubmonoid.isAddFG_iff.mp (coneVanishingOn_fg (c := c) hfg (zeroDirections g : Set (Fin c)))
  rw [AddSubmonoid.fg_iff]
  have hcl : (coneVanishingOn Q c (zeroDirections g) : Set (ExponentLattice r c)) ⊆
      AddSubmonoid.closure ((s0 : Set (ExponentLattice r c)) ∪ ⋃ l, (fun s => s - g l) '' S l) := by
    intro x hx
    rw [← hs0] at hx
    exact AddSubmonoid.closure_mono Set.subset_union_left hx
  refine ⟨(s0 : Set (ExponentLattice r c)) ∪ ⋃ l, (fun s => s - g l) '' S l, le_antisymm ?_ ?_, ?_⟩
  · rw [AddSubmonoid.closure_le]
    rintro x (hx | hx)
    · exact AddSubmonoid.subset_closure (Or.inl (hs0 ▸ AddSubmonoid.subset_closure hx))
    · obtain ⟨l, s, hs, rfl⟩ := Set.mem_iUnion.1 hx
      exact AddSubmonoid.subset_closure (Or.inr ⟨l, s, (hSP l s hs).1, (hSP l s hs).2, rfl⟩)
  · rw [generatedMonoidFree, AddSubmonoid.closure_le]
    rintro x (hx | ⟨l, m, hm, hml, rfl⟩)
    · exact hcl hx
    · obtain ⟨s, hs, hms⟩ := hSm l m hm hml
      have hGle : AddSubmonoid.closure G ≤ coneVanishingOn Q c (zeroDirections g) :=
        AddSubmonoid.closure_le.2 fun x hx => (hG x hx).1
      have e : m - g l = (m - s) + (s - g l) := by abel
      rw [e]
      exact add_mem (hcl (hGle hms))
        (AddSubmonoid.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨l, s, hs, rfl⟩)))
  · exact s0.finite_toSet.union (Set.finite_iUnion fun l => (hSf l).image _)

theorem exists_nsmul_sub_mem_generatedMonoidFree {a₀ : Fin r → ℤ} (hunit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q)
    (hgQ : ∀ l, g l ∈ extendedMonoid Q c) {m₁ : ExponentLattice r c} (hm₁ : m₁ ∈ extendedMonoid Q c) (hm₁2 : m₁.2.1 = 0)
    (hw₁ : wt m₁ = 1) :
    ∀ b ∈ generatedMonoidFree Q wt g, ∃ N : ℕ, N • ((a₀, 0, 0) : ExponentLattice r c) - b ∈ generatedMonoidFree Q wt g := by
  set A : ExponentLattice r c := (a₀, 0, 0) with hA
  let U : AddSubmonoid (ExponentLattice r c) :=
    { carrier := {b | ∃ N : ℕ, N • A - b ∈ generatedMonoidFree Q wt g}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨N', hN'⟩
        refine ⟨N + N', ?_⟩
        have e : (N + N') • A - (x + y) = (N • A - x) + (N' • A - y) := by rw [add_smul]; abel
        rw [e]
        exact add_mem hN hN' }
  have u1 : ∀ a ∈ Q, ((a, 0, 0) : ExponentLattice r c) ∈ U := by
    intro a ha
    obtain ⟨N, hN⟩ := hunit a ha
    refine ⟨N, mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (mem_coneVanishingOn.2 ⟨?_, fun j => ?_, fun j _ => ?_⟩)⟩
    · simpa [hA] using hN
    · simp [hA]
    · simp [hA]
  have u2 : ∀ k : ℤ, k • nu r c ∈ U := by
    intro k
    refine ⟨0, mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g ?_⟩
    rw [zero_smul, zero_sub, ← neg_smul]
    exact zsmul_nu_mem_coneVanishingOn Q _ _
  have u3 : ∀ j, j ∉ zeroDirections g → yBasis r j ∈ U := by
    intro j hj
    rw [mem_zeroDirections] at hj
    push Not at hj
    obtain ⟨l, hl⟩ := hj
    have hl1 : 1 ≤ (g l).2.1 j := by have := (hgQ l).2 j; omega
    obtain ⟨N, hN⟩ := hunit ((l : ℕ) • m₁.1) (Q.nsmul_mem hm₁.1 _)
    refine ⟨N, ?_⟩
    have e1 : N • A - yBasis r j =
        (N • A - (l : ℕ) • m₁) + ((l : ℕ) • m₁ - g l) + (g l - yBasis r j) := by abel
    rw [e1]
    refine add_mem (add_mem (mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (mem_coneVanishingOn.2 ⟨?_, fun i => ?_, fun i _ => ?_⟩)) ?_)
      (mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (mem_coneVanishingOn.2 ⟨?_, fun i => ?_, fun i hi => ?_⟩))
    · simpa [hA] using hN
    · simp [hA, hm₁2]
    · simp [hA, hm₁2]
    · refine AddSubmonoid.subset_closure (Or.inr ⟨l, (l : ℕ) • m₁, ?_, ?_, rfl⟩)
      · exact AddSubmonoid.nsmul_mem _ (mem_coneVanishingOn.2 ⟨hm₁.1, hm₁.2, fun i _ => by rw [hm₁2]; rfl⟩) _
      · rw [map_nsmul, hw₁]; simp
    · simpa [yBasis] using (hgQ l).1
    · simp only [yBasis, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.single_apply]
      split_ifs with h
      · subst h; omega
      · simpa using (hgQ l).2 i
    · have hgi := generator_coord_eq_zero g l i (Finset.mem_coe.1 hi)
      have hij : i ≠ j := by rintro rfl; exact hl hgi
      simp [yBasis, hij, hgi]
  have u4 : ∀ x ∈ coneVanishingOn Q c (zeroDirections g), x ∈ U := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_coneVanishingOn.1 hx
    rw [eq_add_sum_yBasis_add_nu x h2]
    refine add_mem (add_mem (u1 _ h1) (AddSubmonoid.sum_mem _ fun j _ => ?_)) (u2 _)
    by_cases hj : j ∈ zeroDirections g
    · rw [h3 j (Finset.mem_coe.2 hj)]
      simp only [Int.toNat_zero, zero_smul]
      exact zero_mem _
    · exact AddSubmonoid.nsmul_mem _ (u3 j hj) _
  have u5 : generatedMonoidFree Q wt g ≤ U := by
    rw [generatedMonoidFree, AddSubmonoid.closure_le]
    rintro x (hx | ⟨l, m, hm, hml, rfl⟩)
    · exact u4 x hx
    · obtain ⟨N, hN⟩ := u4 m hm
      refine ⟨N, ?_⟩
      have e : N • A - (m - g l) = (N • A - m) + g l := by abel
      rw [e]
      exact add_mem hN (mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (generator_mem_coneVanishingOn Q g hgQ l))
  intro b hb
  exact u5 hb

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end FreeLattice

section FreeProdEquiv

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {r c M : ℕ} (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def extendByZero (t : (zeroDirections g) → ℤ) (j : Fin c) : ℤ := if h : j ∈ zeroDirections g then t ⟨j, h⟩ else 0

theorem projFreePart_mem_freeLattice_inf (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, adjustedY wt g q hM j ∈ K) {x : ExponentLattice r c} (hx : x ∈ K) :
    projFreePart wt g q hM x ∈ freeLattice g ⊓ K :=
  AddSubgroup.mem_inf.2 ⟨fun _ hi => projFreePart_coord_eq_zero wt g q hM x hi,
    by rw [projFreePart_apply]; exact sub_mem hx (sum_mem fun j _ => AddSubgroup.zsmul_mem _ (hyK j) _)⟩

def equivFreeProd (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, adjustedY wt g q hM j ∈ K) : K ≃+ ↥(freeLattice g ⊓ K) × ((zeroDirections g) → ℤ) where
  toFun x := (⟨projFreePart wt g q hM x, projFreePart_mem_freeLattice_inf wt g q hM K hyK x.2⟩, fun j => (x : ExponentLattice r c).2.1 j)
  invFun p := ⟨(p.1 : ExponentLattice r c) + ∑ j ∈ zeroDirections g, extendByZero g p.2 j • adjustedY wt g q hM j,
    add_mem (AddSubgroup.mem_inf.1 p.1.2).2 (sum_mem fun j _ => AddSubgroup.zsmul_mem _ (hyK j) _)⟩
  left_inv x := by
    apply Subtype.ext
    show projFreePart wt g q hM x + ∑ j ∈ zeroDirections g, extendByZero g (fun j => (x : ExponentLattice r c).2.1 j) j • adjustedY wt g q hM j = x
    have : ∑ j ∈ zeroDirections g, extendByZero g (fun j => (x : ExponentLattice r c).2.1 j) j • adjustedY wt g q hM j =
        ∑ j ∈ zeroDirections g, (x : ExponentLattice r c).2.1 j • adjustedY wt g q hM j :=
      Finset.sum_congr rfl fun j hj => by rw [extendByZero, dif_pos hj]
    rw [this, projFreePart_add_sum]
  right_inv p := by
    have hc : ∀ i ∈ zeroDirections g, ((p.1 : ExponentLattice r c) + ∑ j ∈ zeroDirections g, extendByZero g p.2 j • adjustedY wt g q hM j).2.1 i = extendByZero g p.2 i := by
      intro i hi
      rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, sum_adjustedY_coord wt g q hM _ hi,
        (AddSubgroup.mem_inf.1 p.1.2).1 i hi, zero_add]
    refine Prod.ext (Subtype.ext ?_) (funext fun j => ?_)
    · show projFreePart wt g q hM _ = (p.1 : ExponentLattice r c)
      have : ∑ j ∈ zeroDirections g, ((p.1 : ExponentLattice r c) + ∑ j ∈ zeroDirections g, extendByZero g p.2 j • adjustedY wt g q hM j).2.1 j • adjustedY wt g q hM j =
          ∑ j ∈ zeroDirections g, extendByZero g p.2 j • adjustedY wt g q hM j :=
        Finset.sum_congr rfl fun j hj => by rw [hc j hj]
      rw [projFreePart_apply, this, add_sub_cancel_right]
    · show ((p.1 : ExponentLattice r c) + ∑ j ∈ zeroDirections g, extendByZero g p.2 j • adjustedY wt g q hM j).2.1 j = p.2 j
      rw [hc j j.2, extendByZero, dif_pos j.2]
  map_add' x y := Prod.ext (Subtype.ext (map_add _ _ _)) (funext fun _ => rfl)

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end FreeProdEquiv

section TorificChartMonoidSplitting

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {r c M : ℕ}

theorem isSplitWithOrderUnit_torificChartMonoid_and_ker {Q : AddSubmonoid (Fin r → ℤ)} {a₀ : Fin r → ℤ} {wt : ExponentLattice r c →+ ℤ} {q : ℤ} {m₁ : ExponentLattice r c}
    (hfg : Q.FG) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (ha₀ : a₀ ∈ Q)
    (hunit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (hM : 0 < M) (hq : q * wt (0, 0, 1) = M)
    (hm₁ : m₁ ∈ extendedMonoid Q c) (hm₁2 : m₁.2.1 = 0) (hw₁ : wt m₁ = 1)
    (g : Fin M → ExponentLattice r c) (hgl : ∀ l, g l ∈ extendedMonoid Q c ∧ wt (g l) = (l : ℕ)) :
    IsSplitWithOrderUnit (torificChartMonoid Q wt g) (a₀, 0, 0) ∧ ∀ a : wt.ker, (a : ExponentLattice r c) = (M • a₀, 0, -(q * wt (a₀, 0, 0))) →
      IsSplitWithOrderUnit {x : wt.ker | (x : ExponentLattice r c) ∈ torificChartMonoid Q wt g} a := by
  have hgQ : ∀ l, g l ∈ extendedMonoid Q c := fun l => (hgl l).1
  have hg : ∀ l, wt (g l) = (l : ℕ) := fun l => (hgl l).2
  have hq' : q * wt (nu r c) = M := hq
  have hQtor : ∀ x : ExponentLattice r c, x ∈ torificChartMonoid Q wt g ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ generatedMonoid Q wt g := fun _ => Iff.rfl
  have hAfree : ∀ i ∈ zeroDirections g, ((a₀, 0, 0) : ExponentLattice r c).2.1 i = 0 := fun _ _ => rfl
  have hAQ2 : ((a₀, 0, 0) : ExponentLattice r c) ∈ generatedMonoidFree Q wt g :=
    mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (mem_coneVanishingOn.2 ⟨ha₀, fun _ => le_refl _, fun _ _ => rfl⟩)
  have hunit2 := exists_nsmul_sub_mem_generatedMonoidFree Q wt g hunit hgQ hm₁ hm₁2 hw₁
  refine ⟨?_, ?_⟩
  · let e : ExponentLattice r c ≃+ ↥(freeLattice g ⊓ ⊤) × ((zeroDirections g) → ℤ) :=
      (AddSubgroup.topEquiv (G := ExponentLattice r c)).symm.trans (equivFreeProd wt g q hM ⊤ fun _ => trivial)
    have he1 : ∀ x, ((e x).1 : ExponentLattice r c) = projFreePart wt g q hM x := fun _ => rfl
    have he2 : ∀ x j, (e x).2 j = x.2.1 j := fun _ _ => rfl
    refine isSplitWithOrderUnit_of_addSubgroup_prod (freeLattice g ⊓ ⊤) e (generatedMonoidFree Q wt g) (fun x hx => AddSubgroup.mem_inf.2 ⟨mem_freeLattice_of_mem_generatedMonoidFree Q wt g x hx, trivial⟩)
      (generatedMonoidFree_fg Q wt g q hM hfg hq') (fun x hx => exists_mem_generatedMonoidFree_sub_eq Q wt g hgen x (AddSubgroup.mem_inf.1 hx).1) _ ?_ _ ?_ ?_ ?_
    · intro x
      rw [hQtor]
      refine exists_congr fun n => and_congr_right fun _ => ?_
      rw [mem_generatedMonoid_iff Q wt g q hM hgQ hg hq', he1]
      refine and_congr Iff.rfl ⟨fun h j => ?_, fun h i hi => ?_⟩
      · rw [he2]; exact h j j.2
      · have := h ⟨i, hi⟩; rwa [he2] at this
    · funext j; rw [he2]; rfl
    · rw [he1, projFreePart_of_coord_eq_zero wt g q hM hAfree]; exact hAQ2
    · intro b hb
      obtain ⟨N, hN⟩ := hunit2 b hb
      exact ⟨N, by rw [he1, projFreePart_of_coord_eq_zero wt g q hM hAfree]; exact hN⟩
  · intro a ha
    have hyK : ∀ j, adjustedY wt g q hM j ∈ wt.ker := fun j => AddMonoidHom.mem_ker.2 (weight_adjustedY wt g q hM hg hq' j)
    let e := equivFreeProd wt g q hM wt.ker hyK
    have he1 : ∀ x, ((e x).1 : ExponentLattice r c) = projFreePart wt g q hM x := fun _ => rfl
    have he2 : ∀ x j, (e x).2 j = (x : ExponentLattice r c).2.1 j := fun _ _ => rfl
    have hafree : ∀ i ∈ zeroDirections g, (a : ExponentLattice r c).2.1 i = 0 := by intro i _; rw [ha]; rfl
    let P := generatedMonoidFree Q wt g ⊓ wt.ker.toAddSubmonoid
    have hνQ2 : nu r c ∈ generatedMonoidFree Q wt g := mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (nu_mem_coneVanishingOn Q _)
    have hνQ2' : -nu r c ∈ generatedMonoidFree Q wt g := mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (neg_nu_mem_coneVanishingOn Q _)
    refine isSplitWithOrderUnit_of_addSubgroup_prod (freeLattice g ⊓ wt.ker) e P
      (fun x hx => AddSubgroup.mem_inf.2 ⟨mem_freeLattice_of_mem_generatedMonoidFree Q wt g x (AddSubmonoid.mem_inf.1 hx).1, (AddSubmonoid.mem_inf.1 hx).2⟩)
      (fg_inf_ker _ (generatedMonoidFree_fg Q wt g q hM hfg hq') wt (nu r c) hνQ2 hνQ2' q M hq' hM) ?_ _ ?_ _ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxH, hxK⟩ := AddSubgroup.mem_inf.1 hx
      have hxc : x ∈ AddSubgroup.closure ((generatedMonoidFree Q wt g : AddSubmonoid (ExponentLattice r c)) : Set (ExponentLattice r c)) := by
        obtain ⟨a, ha, b, hb, rfl⟩ := exists_mem_generatedMonoidFree_sub_eq Q wt g hgen x hxH
        exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
      obtain ⟨a, ha, b, hb, ha0, hb0, rfl⟩ := exists_weight_zero_sub_eq_of_mem_closure _ wt (nu r c) hνQ2 hνQ2' q M hq' hM hxc
        (AddMonoidHom.mem_ker.1 hxK)
      exact ⟨a, AddSubmonoid.mem_inf.2 ⟨ha, AddMonoidHom.mem_ker.2 ha0⟩, b,
        AddSubmonoid.mem_inf.2 ⟨hb, AddMonoidHom.mem_ker.2 hb0⟩, rfl⟩
    · intro x
      show ((x : ExponentLattice r c) ∈ torificChartMonoid Q wt g) ↔ _
      rw [hQtor]
      refine exists_congr fun n => and_congr_right fun _ => ?_
      rw [mem_generatedMonoid_iff Q wt g q hM hgQ hg hq']
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨AddSubmonoid.mem_inf.2 ⟨h1, (AddSubgroup.mem_inf.1 (e (n • x)).1.2).2⟩, fun j => ?_⟩
        rw [he2]; exact h2 j j.2
      · rintro ⟨h1, h2⟩
        refine ⟨(AddSubmonoid.mem_inf.1 h1).1, fun i hi => ?_⟩
        have := h2 ⟨i, hi⟩; rwa [he2] at this
    · funext j; rw [he2]; exact hafree j j.2
    · rw [he1, projFreePart_of_coord_eq_zero wt g q hM hafree]
      refine AddSubmonoid.mem_inf.2 ⟨mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (mem_coneVanishingOn.2 ⟨?_, fun j => ?_, fun j _ => ?_⟩), a.2⟩
      · rw [ha]; exact Q.nsmul_mem ha₀ M
      · rw [ha]; exact le_refl _
      · rw [ha]; rfl
    · intro b hb
      obtain ⟨hb1, hb2⟩ := AddSubmonoid.mem_inf.1 hb
      obtain ⟨N, hN⟩ := hunit2 b hb1
      refine ⟨N, ?_⟩
      rw [he1, projFreePart_of_coord_eq_zero wt g q hM hafree]
      have hk : N • (a : ExponentLattice r c) - b ∈ wt.ker := sub_mem (AddSubgroup.nsmul_mem _ a.2 N) hb2
      refine AddSubmonoid.mem_inf.2 ⟨?_, hk⟩
      have hMA : M • ((a₀, 0, 0) : ExponentLattice r c) = (a₀, 0, 0) + (M - 1) • ((a₀, 0, 0) : ExponentLattice r c) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, succ_nsmul']
      have ha' : (a : ExponentLattice r c) = M • ((a₀, 0, 0) : ExponentLattice r c) + (-(q * wt (a₀, 0, 0))) • nu r c := by
        rw [ha]; ext <;> simp [nu]
      have : N • (a : ExponentLattice r c) - b = (N • ((a₀, 0, 0) : ExponentLattice r c) - b) + N • ((M - 1) • ((a₀, 0, 0) : ExponentLattice r c)) +
          N • ((-(q * wt (a₀, 0, 0))) • nu r c) := by
        rw [ha', hMA, smul_add, smul_add]; abel
      rw [this]
      exact add_mem (add_mem hN (AddSubmonoid.nsmul_mem _ (AddSubmonoid.nsmul_mem _ hAQ2 _) _))
        (AddSubmonoid.nsmul_mem _ (mem_generatedMonoidFree_of_mem_coneVanishingOn Q wt g (zsmul_nu_mem_coneVanishingOn Q _ _)) _)

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting

end TorificChartMonoidSplitting
