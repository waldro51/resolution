import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan

section SaturatedAdjoinSubmonoid

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

variable {r : ℕ}

theorem mul_nsmul_add_mem {G : AddSubmonoid (Fin r → ℤ)} {a b : Fin r → ℤ} {n m : ℕ}
    (ha : n • a ∈ G) (hb : m • b ∈ G) : (n * m) • (a + b) ∈ G := by
  rw [smul_add]
  refine G.add_mem ?_ ?_
  · rw [mul_comm n m, mul_smul]; exact G.nsmul_mem ha m
  · rw [mul_smul]; exact G.nsmul_mem hb n

def saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) : AddSubmonoid (Fin r → ℤ) where
  carrier := saturationAdjoin Q Γ j
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨n * m, Nat.mul_pos hn hm, mul_nsmul_add_mem ha hb⟩

theorem coe_saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    (saturatedAdjoinSubmonoid Q Γ j : Set (Fin r → ℤ)) = saturationAdjoin Q Γ j := rfl

theorem le_saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    Q ≤ saturatedAdjoinSubmonoid Q Γ j := fun a ha =>
  ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure (Set.mem_union_left _ ha)⟩

theorem sub_mem_saturatedAdjoinSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) {Γ : Set (Fin r → ℤ)} (j : Fin r → ℤ) {g : Fin r → ℤ}
    (hg : g ∈ Γ) : g - j ∈ saturatedAdjoinSubmonoid Q Γ j :=
  ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_image_of_mem (fun g => g - j) hg))⟩

theorem mem_saturatedAdjoinSubmonoid_of_nsmul_mem (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ saturatedAdjoinSubmonoid Q Γ j → a ∈ saturatedAdjoinSubmonoid Q Γ j := by
  rintro a n hn ⟨m, hm, h⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_smul]; exact h

theorem saturatedAdjoinSubmonoid_fg (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ)
    (hQ : Q.FG) (hΓ : Γ.Finite) : (saturatedAdjoinSubmonoid Q Γ j).FG := by
  classical
  obtain ⟨S, hS⟩ := hQ
  have hT : ((S : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ).Finite := S.finite_toSet.union (hΓ.image _)
  set T := hT.toFinset with hTdef
  have hG : AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ) =
      AddSubmonoid.closure (T : Set (Fin r → ℤ)) := by
    rw [hTdef, hT.coe_toFinset, AddSubmonoid.closure_union, AddSubmonoid.closure_union, hS,
      AddSubmonoid.closure_eq]
  let Bd : Fin r → ℤ := fun c => ∑ i : T, |i.1 c|
  let P : Set (Fin r → ℤ) := {y | y ∈ saturationAdjoin Q Γ j ∧ y ∈ Set.Icc (-Bd) Bd}
  have hP : P.Finite := (Set.finite_Icc (-Bd) Bd).subset fun y hy => hy.2
  have hU : ((T : Set (Fin r → ℤ)) ∪ P).Finite := T.finite_toSet.union hP
  refine ⟨hU.toFinset, ?_⟩
  rw [hU.coe_toFinset]
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    refine Set.union_subset (fun t ht => ⟨1, one_pos, ?_⟩) (fun y hy => hy.1)
    rw [one_smul, hG]; exact AddSubmonoid.subset_closure ht
  · rintro a ⟨n, hn, ha⟩
    rw [hG] at ha
    obtain ⟨κ, hκ⟩ := AddSubmonoid.mem_closure_finset'.mp ha
    set q : T → ℕ := fun i => κ i / n
    set ρ : T → ℕ := fun i => κ i % n
    set y : Fin r → ℤ := a - ∑ i : T, q i • i.1 with hy
    have h1 : ∑ i : T, κ i • i.1 = n • ∑ i : T, q i • i.1 + ∑ i : T, ρ i • i.1 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, ← add_smul, Nat.div_add_mod]
    have hny : n • y = ∑ i : T, ρ i • i.1 := by
      rw [hy, smul_sub, hκ, h1, add_sub_cancel_left]
    have hya : a = ∑ i : T, q i • i.1 + y := by rw [hy, add_sub_cancel]
    rw [hya]
    refine AddSubmonoid.add_mem _ (AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_union_left _ i.2)) _) ?_
    refine AddSubmonoid.subset_closure (Set.mem_union_right _ ⟨⟨n, hn, ?_⟩, ?_⟩)
    · rw [hG, hny]
      exact AddSubmonoid.sum_mem _ fun i _ =>
        AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.2) _
    · have hb : ∀ c, |y c| ≤ Bd c := by
        intro c
        have hc : (n : ℤ) * y c = ∑ i : T, (ρ i : ℤ) * i.1 c := by
          have := congrFun hny c
          simpa [Finset.sum_apply, nsmul_eq_mul] using this
        have h2 : (n : ℤ) * |y c| ≤ (n : ℤ) * Bd c := by
          calc (n : ℤ) * |y c| = |∑ i : T, (ρ i : ℤ) * i.1 c| := by
                rw [← hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
            _ ≤ ∑ i : T, |(ρ i : ℤ) * i.1 c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : T, (n : ℤ) * |i.1 c| := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (ρ i : ℤ))]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact_mod_cast (Nat.mod_lt _ hn).le
            _ = (n : ℤ) * Bd c := by rw [← Finset.mul_sum]
        exact le_of_mul_le_mul_left h2 (by exact_mod_cast hn)
      exact ⟨fun c => by have := abs_le.mp (hb c); simpa using this.1, fun c => (abs_le.mp (hb c)).2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids

end SaturatedAdjoinSubmonoid

section BlowupChartSaturation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  have h : laurentMonomial e (a - b) * laurentMonomial e b = laurentMonomial e a := by rw [← laurentMonomial_add, sub_add_cancel]
  have hb : laurentMonomial e b ≠ 0 := by unfold laurentMonomial; exact Units.ne_zero _
  rw [eq_div_iff hb, h]

theorem laurentMonomial_nsmul (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem isIntegral_of_mem {S : Subalgebra k K} {x : K} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (A := K) (x := ⟨x, hx⟩)

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SaturatedSubmonoids
universe u

theorem blowupChartEqAdjoinSaturation (k : Type u) [Field k] (hCS : LogChartSaturatedBaseChange k) : BlowupChartEqAdjoinSaturation k := by
  intro K _ _ π A r c d e Q y W a₀ Γ j hlog hΓ hΓQ hj
  refine ⟨saturatedAdjoinSubmonoid Q Γ j, rfl, saturatedAdjoinSubmonoid_fg Q Γ j hlog.2.1 hΓ, ?_⟩
  set B0 : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / laurentMonomial e j) '' (laurentMonomial e '' Γ)) with hB0
  set B : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ saturatedAdjoinSubmonoid Q Γ j, f = laurentMonomial e a}) with hB
  have hN : IsNormal B := (hCS K π (fun _ => {laurentMonomial e a₀}) A r c d e Q (saturatedAdjoinSubmonoid Q Γ j) y W a₀ hlog (le_saturatedAdjoinSubmonoid _ _ _)
    (saturatedAdjoinSubmonoid_fg Q Γ j hlog.2.1 hΓ) (mem_saturatedAdjoinSubmonoid_of_nsmul_mem _ _ _) (fun _ _ => rfl)).1
  have hB0B : B0 ≤ B := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)) ?_)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨g - j, sub_mem_saturatedAdjoinSubmonoid Q j hg, (laurentMonomial_sub e g j).symm⟩)
  have hQA : ∀ a ∈ Q, laurentMonomial e a ∈ A := by
    intro a ha
    obtain ⟨-, hPA, -⟩ := hlog.2.2.2.2.1
    exact hPA (Set.mem_union_left _ (Set.mem_union_left _ ⟨a, ha, rfl⟩))
  have hclos : ∀ b ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ), laurentMonomial e b ∈ B0 := by
    intro b hb
    induction hb using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨g, hg, rfl⟩
      · exact Algebra.subset_adjoin (Set.mem_union_left _ (hQA x hx))
      · rw [laurentMonomial_sub]
        exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨laurentMonomial e g, Set.mem_image_of_mem _ hg, rfl⟩)
    | zero => rw [laurentMonomial_zero]; exact one_mem _
    | add x y _ _ hx hy => rw [laurentMonomial_add]; exact mul_mem hx hy
  show GlobalPresentations.normalization B0 = B
  apply le_antisymm
  · exact Algebra.adjoin_le fun x hx => hN x (isIntegral_of_le hB0B hx)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx
      exact Algebra.subset_adjoin (isIntegral_of_mem (Algebra.subset_adjoin (Set.mem_union_left _ hx)))
    · rintro _ ⟨a, haM, rfl⟩
      obtain ⟨n, hn, ha⟩ : a ∈ saturationAdjoin Q Γ j := haM
      apply Algebra.subset_adjoin
      have h1 : laurentMonomial e a ^ n ∈ B0 := by rw [← laurentMonomial_nsmul]; exact hclos _ ha
      exact IsIntegral.of_pow hn (isIntegral_of_mem h1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end BlowupChartSaturation
