import Desingularization.LogResolution.TorusFamilies.GeneratedMonoid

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
  obtain ⟨s0, hs0⟩ := coneVanishingOn_fg (c := c) hfg (zeroDirections g : Set (Fin c))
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

theorem equivFreeProd_fst (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, adjustedY wt g q hM j ∈ K) (x : K) :
    ((equivFreeProd wt g q hM K hyK x).1 : ExponentLattice r c) = projFreePart wt g q hM x := rfl

theorem equivFreeProd_snd (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, adjustedY wt g q hM j ∈ K) (x : K) (j : zeroDirections g) :
    (equivFreeProd wt g q hM K hyK x).2 j = (x : ExponentLattice r c).2.1 j := rfl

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
