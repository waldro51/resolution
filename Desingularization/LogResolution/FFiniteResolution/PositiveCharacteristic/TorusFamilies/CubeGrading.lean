import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions

section GradedFractionField

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization

section
variable {L K' : Type*} [Field L] [Field K'] [Algebra L K'] {ι : Type*} [Fintype ι]

theorem eq_zero_of_sum_mul_prod_zpow_eq_zero (v : ι → K') (hv : AlgebraicIndependent L v) (T : Finset (ι → ℤ))
    (c : (ι → ℤ) → L) (h : ∑ e ∈ T, algebraMap L K' (c e) * ∏ a, v a ^ e a = 0) :
    ∀ e ∈ T, c e = 0 := by
  classical
  set m : ι → ℕ := fun a => ∑ e ∈ T, (e a).natAbs with hm
  have hle : ∀ e ∈ T, ∀ a, 0 ≤ e a + m a := by
    intro e he a
    have h1 : (e a).natAbs ≤ m a :=
      Finset.single_le_sum (f := fun e : ι → ℤ => (e a).natAbs) (fun _ _ => Nat.zero_le _) he
    have h2 : ((e a).natAbs : ℤ) ≤ (m a : ℤ) := by exact_mod_cast h1
    have h3 : -e a ≤ ((e a).natAbs : ℤ) := by omega
    omega
  let d : (ι → ℤ) → (ι →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (fun a => (e a + m a).toNat)
  have hdapp : ∀ e a, d e a = (e a + m a).toNat := fun e a => rfl
  have hd : ∀ e ∈ T, ∀ e' ∈ T, d e = d e' → e = e' := by
    intro e he e' he' hde
    funext a
    have h0 := congrArg (fun f => f a) hde
    simp only [hdapp] at h0
    have h1 := hle e he a
    have h2 := hle e' he' a
    omega
  have hv0 : ∀ a, v a ≠ 0 := fun a => hv.ne_zero a
  have hmono : ∀ e ∈ T, (∏ a, v a ^ e a) * ∏ a, v a ^ (m a) = (d e).prod fun a n => v a ^ n := by
    intro e he
    rw [Finsupp.prod_fintype _ _ (fun a => pow_zero _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hdapp, ← zpow_natCast, ← zpow_natCast (v a), ← zpow_add₀ (hv0 a)]
    congr 1
    have := hle e he a
    omega
  let p : MvPolynomial ι L := ∑ e ∈ T, MvPolynomial.monomial (d e) (c e)
  have hp : MvPolynomial.aeval v p = 0 := by
    simp only [p, map_sum, MvPolynomial.aeval_monomial]
    rw [Finset.sum_congr rfl (fun e he => by rw [← hmono e he, ← mul_assoc]), ← Finset.sum_mul, h,
      zero_mul]
  have hinj : Function.Injective (MvPolynomial.aeval v : MvPolynomial ι L →ₐ[L] K') := hv
  have hp0 : p = 0 := hinj (by rw [hp, map_zero])
  intro e he
  have h0 := congrArg (MvPolynomial.coeff (d e)) hp0
  rw [MvPolynomial.coeff_zero] at h0
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h0
  rw [Finset.sum_eq_single e (fun e' he' hne => if_neg (fun h => hne (hd e' he' e he h)))
    (fun h => absurd he h), if_pos rfl] at h0
  exact h0
end

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {M : Type*} [AddCommGroup M]

theorem le_of_exists_eq_div (P Q : M → Submodule k L)
    (hPmul : ∀ u u' x y, x ∈ P u → y ∈ P u' → x * y ∈ P (u + u'))
    (hPind : iSupIndep P) (hle : ∀ u, Q u ≤ P u)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u'))
    (hQinv : ∀ u x, x ∈ Q u → x⁻¹ ∈ Q (-u))
    (hfrac : ∀ x : L, ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ x = a / b) (w : M) :
    P w ≤ Q w := by
  classical
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, hxab⟩ := hfrac x
  obtain ⟨α, hα, hαs⟩ := (Submodule.mem_iSup_iff_exists_finsupp Q a).mp ha
  obtain ⟨β, hβ, hβs⟩ := (Submodule.mem_iSup_iff_exists_finsupp Q b).mp hb
  have hex : ∃ u0, β u0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb0
    rw [← hβs, Finsupp.sum]
    exact Finset.sum_eq_zero fun u _ => hcon u
  obtain ⟨u0, hu0⟩ := hex
  have hxb : x * b = a := by rw [hxab, div_mul_cancel₀ _ hb0]
  let s : Finset M := β.support.image (· + w) ∪ α.support
  let g : M → L := fun u => x * β (u - w)
  have hg : ∀ u, g u ∈ P u := fun u => by
    have := hPmul w (u - w) x (β (u - w)) hx (hle _ (hβ _))
    rwa [add_sub_cancel] at this
  have hsum_g : ∑ u ∈ s, g u = x * b := by
    rw [← hβs, Finsupp.sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_union_left) ?_]
    · rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [g, add_sub_cancel_right]
    · intro u _ hu
      have h0 : β (u - w) = 0 := by
        by_contra h
        exact hu (Finset.mem_image.mpr ⟨u - w, Finsupp.mem_support_iff.mpr h, sub_add_cancel u w⟩)
      simp only [g, h0, mul_zero]
  have hsum_a : ∑ u ∈ s, α u = a := by
    rw [← hαs, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_right
      (fun u _ hu => Finsupp.notMem_support_iff.mp hu)).symm
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq P).mp hPind s g α
    (fun u _ => ⟨hg u, hle _ (hα u)⟩) (by rw [hsum_g, hsum_a, hxb])
  have hmem : u0 + w ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u0, Finsupp.mem_support_iff.mpr hu0, rfl⟩)
  have h1 := heq _ hmem
  simp only [g, add_sub_cancel_right] at h1
  have hx' : x = α (u0 + w) * (β u0)⁻¹ := by rw [← h1, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rw [hx']
  have h2 := hQmul _ _ _ _ (hα (u0 + w)) (hQinv _ _ (hβ u0))
  have e : u0 + w + -u0 = w := by abel
  rwa [e] at h2
end

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {M : Type*} [AddCommGroup M]

theorem mul_mem_iSup (Q : M → Submodule k L)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u')) {a b : L}
    (ha : a ∈ ⨆ u, Q u) (hb : b ∈ ⨆ u, Q u) : a * b ∈ ⨆ u, Q u := by
  refine Submodule.iSup_induction Q (motive := fun a => a * b ∈ ⨆ u, Q u) ha ?_ (by simp) ?_
  · intro u a hau
    refine Submodule.iSup_induction Q (motive := fun b => a * b ∈ ⨆ u, Q u) hb ?_ (by simp) ?_
    · intro u' b hbu'
      exact Submodule.mem_iSup_of_mem _ (hQmul _ _ _ _ hau hbu')
    · intro x y hx hy
      rw [mul_add]
      exact add_mem hx hy
  · intro x y hx hy
    rw [add_mul]
    exact add_mem hx hy

def gradedFracField (Q : M → Submodule k L)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u')) (hone : (1 : L) ∈ Q 0) :
    IntermediateField k L where
  carrier := {x | ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, mul_mem_iSup Q hQmul ha hc, b * d, mul_mem_iSup Q hQmul hb hd,
      mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, Submodule.mem_iSup_of_mem 0 hone, 1, Submodule.mem_iSup_of_mem 0 hone,
    one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, add_mem (mul_mem_iSup Q hQmul ha hd) (mul_mem_iSup Q hQmul hb hc),
      b * d, mul_mem_iSup Q hQmul hb hd, mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  zero_mem' := ⟨0, zero_mem _, 1, Submodule.mem_iSup_of_mem 0 hone, one_ne_zero, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨r • 1, Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 hone), 1,
      Submodule.mem_iSup_of_mem 0 hone, one_ne_zero, ?_⟩
    rw [div_one, Algebra.algebraMap_eq_smul_one]
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, zero_mem _, 1, Submodule.mem_iSup_of_mem 0 hone, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem exists_eq_div_iSup_of_adjoin_eq_top (Q : M → Submodule k L)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u')) (hone : (1 : L) ∈ Q 0)
    (T : Set L) (hT : IntermediateField.adjoin k T = ⊤)
    (hTf : ∀ t ∈ T, ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ t = a / b) :
    ∀ x : L, ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ x = a / b := by
  intro x
  have hle : IntermediateField.adjoin k T ≤ gradedFracField Q hQmul hone :=
    IntermediateField.adjoin_le_iff.mpr hTf
  rw [hT] at hle
  exact hle (IntermediateField.mem_top (x := x))
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization

end GradedFractionField

section CubeWeightSubmodules

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j : ℕ}

def cubeSubmodule (i : K →ₐ[k] K') (G : TorusGrading k K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) :
    Submodule k K' where
  carrier := cubeGradedPiece i G v l e
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (G.pc l).add_mem hf hg, by rw [map_add, add_mul]⟩
  zero_mem' := ⟨0, (G.pc l).zero_mem, by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, (G.pc l).smul_mem c hf, by rw [map_smul, smul_mul_assoc]⟩

variable (i : K →ₐ[k] K') (G : TorusGrading k K j) (v : ι → K')

theorem coe_cubeSubmodule (l : Fin j → ℤ) (e : ι → ℤ) : (cubeSubmodule i G v l e : Set K') = cubeGradedPiece i G v l e := rfl

theorem mem_cubeSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} :
    x ∈ cubeSubmodule i G v l e ↔ ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a := Iff.rfl

theorem prod_zpow_add (hv0 : ∀ a, v a ≠ 0) (e e' : ι → ℤ) :
    ∏ a, v a ^ (e + e') a = (∏ a, v a ^ e a) * ∏ a, v a ^ e' a := by
  simp_rw [Pi.add_apply, zpow_add₀ (hv0 _), Finset.prod_mul_distrib]

theorem mul_mem_cubeSubmodule (hv0 : ∀ a, v a ≠ 0) {l l' : Fin j → ℤ} {e e' : ι → ℤ} {x y : K'}
    (hx : x ∈ cubeSubmodule i G v l e) (hy : y ∈ cubeSubmodule i G v l' e') :
    x * y ∈ cubeSubmodule i G v (l + l') (e + e') := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨f * g, G.mul _ _ _ _ hf hg, by rw [map_mul, prod_zpow_add v hv0]; ring⟩

theorem inv_mem_cubeSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} (hx : x ∈ cubeSubmodule i G v l e) :
    x⁻¹ ∈ cubeSubmodule i G v (-l) (-e) := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨f⁻¹, G.inv _ _ hf, ?_⟩
  rw [mul_inv, map_inv₀, ← Finset.prod_inv_distrib]
  simp only [Pi.neg_apply, zpow_neg]

theorem one_mem_cubeSubmodule : (1 : K') ∈ cubeSubmodule i G v 0 0 := ⟨1, G.one, by simp⟩

theorem map_mem_cubeSubmodule {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) : i f ∈ cubeSubmodule i G v l 0 :=
  ⟨f, hf, by simp⟩

theorem mem_cubeSubmodule_single [DecidableEq ι] (a : ι) : v a ∈ cubeSubmodule i G v 0 (Pi.single a 1) := by
  refine ⟨1, G.one, ?_⟩
  rw [map_one, one_mul, Fintype.prod_eq_single a (fun a' h => by simp [h])]
  simp

section
variable {j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)

def combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : Fin j' → ℤ := fun b => Sum.elim l e (σ b)

def splitWeight (w : Fin j' → ℤ) : (Fin j → ℤ) × (ι → ℤ) :=
  (fun b => w (σ.symm (Sum.inl b)), fun a => w (σ.symm (Sum.inr a)))

theorem combineWeight_splitWeight (w : Fin j' → ℤ) : combineWeight σ (splitWeight σ w).1 (splitWeight σ w).2 = w := by
  funext b
  simp only [combineWeight, splitWeight]
  rcases h : σ b with c | c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    rw [← h, Equiv.symm_apply_apply]

theorem splitWeight_combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : splitWeight σ (combineWeight σ l e) = (l, e) := by
  simp only [splitWeight, combineWeight, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]

theorem splitWeight_injective : Function.Injective (splitWeight (ι := ι) (j := j) σ) := by
  intro w w' h
  rw [← combineWeight_splitWeight σ w, ← combineWeight_splitWeight σ w', h]

theorem combineWeight_eq_zero_iff {l : Fin j → ℤ} {e : ι → ℤ} : combineWeight σ l e = 0 ↔ l = 0 ∧ e = 0 := by
  constructor
  · intro h
    have := splitWeight_combineWeight σ l e
    rw [h] at this
    simp only [splitWeight, Pi.zero_apply, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    funext b
    simp only [combineWeight, Pi.zero_apply]
    rcases σ b <;> rfl

def weightPiece (w : Fin j' → ℤ) : Submodule k K' := cubeSubmodule i G v (splitWeight σ w).1 (splitWeight σ w).2

theorem weightPiece_combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : weightPiece i G v σ (combineWeight σ l e) = cubeSubmodule i G v l e := by
  simp only [weightPiece, splitWeight_combineWeight]

theorem mul_mem_weightPiece (hv0 : ∀ a, v a ≠ 0) (w w' : Fin j' → ℤ) (x y : K')
    (hx : x ∈ weightPiece i G v σ w) (hy : y ∈ weightPiece i G v σ w') : x * y ∈ weightPiece i G v σ (w + w') :=
  mul_mem_cubeSubmodule i G v hv0 hx hy

theorem inv_mem_weightPiece (w : Fin j' → ℤ) (x : K') (hx : x ∈ weightPiece i G v σ w) : x⁻¹ ∈ weightPiece i G v σ (-w) :=
  inv_mem_cubeSubmodule i G v hx

theorem one_mem_weightPiece : (1 : K') ∈ weightPiece i G v σ 0 := one_mem_cubeSubmodule i G v

theorem cubeSubmodule_le_iSup_weightPiece (l : Fin j → ℤ) (e : ι → ℤ) : cubeSubmodule i G v l e ≤ ⨆ w, weightPiece i G v σ w := by
  rw [← weightPiece_combineWeight i G v σ l e]
  exact le_iSup (weightPiece i G v σ) _

theorem map_mem_iSup_weightPiece {a : K} (ha : a ∈ ⨆ l, G.pc l) : i a ∈ ⨆ w, weightPiece i G v σ w := by
  refine Submodule.iSup_induction G.pc (motive := fun a => i a ∈ ⨆ w, weightPiece i G v σ w) ha ?_
    (by simp) ?_
  · intro l x hx
    exact cubeSubmodule_le_iSup_weightPiece i G v σ l 0 (map_mem_cubeSubmodule i G v hx)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

theorem exists_eq_div_iSup_weightPiece {N : ι → ℕ} (hq : IsCubeVariables i v N) :
    ∀ x : K', ∃ a ∈ ⨆ w, weightPiece i G v σ w, ∃ b ∈ ⨆ w, weightPiece i G v σ w, b ≠ 0 ∧ x = a / b := by
  classical
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  refine exists_eq_div_iSup_of_adjoin_eq_top _ (mul_mem_weightPiece i G v σ hv0) (one_mem_weightPiece i G v σ) _ hq.2.2 ?_
  have h1 : (1 : K') ∈ ⨆ w, weightPiece i G v σ w := Submodule.mem_iSup_of_mem 0 (one_mem_weightPiece i G v σ)
  rintro t (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac f
    exact ⟨i a, map_mem_iSup_weightPiece i G v σ ha, i b, map_mem_iSup_weightPiece i G v σ hb, (map_ne_zero i).mpr hb0,
      map_div₀ i a b⟩
  · exact ⟨v a, cubeSubmodule_le_iSup_weightPiece i G v σ 0 _ (mem_cubeSubmodule_single i G v a), 1, h1, one_ne_zero, (div_one _).symm⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization

end CubeWeightSubmodules

section CubeGradingRank

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j : ℕ}
variable (i : K →ₐ[k] K') (G : TorusGrading k K j) (v : ι → K')

theorem iSupIndep_cubeSubmodule {N : ι → ℕ} (hq : IsCubeVariables i v N) :
    iSupIndep (fun p : (Fin j → ℤ) × (ι → ℤ) => cubeSubmodule i G v p.1 p.2) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s x hx hsum
  have hx' : ∀ p ∈ s, ∃ f ∈ G.pc p.1, x p = i f * ∏ a, v a ^ p.2 a :=
    fun p hp => (mem_cubeSubmodule i G v).mp (hx p hp)
  choose! f hf hxf using hx'
  let T := s.image Prod.snd
  let F : (ι → ℤ) → K := fun e => ∑ p ∈ s.filter (fun p => p.2 = e), f p
  let c : (ι → ℤ) → i.fieldRange := fun e => ⟨i (F e), F e, rfl⟩
  have hgroup : ∑ p ∈ s, x p =
      ∑ e ∈ T, algebraMap i.fieldRange K' (c e) * ∏ a, v a ^ e a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [IntermediateField.algebraMap_apply]
    show _ = i (F e) * _
    simp only [F, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [hxf p hp.1, hp.2]
  have hc := eq_zero_of_sum_mul_prod_zpow_eq_zero v hq.2.1 T c (by rw [← hgroup]; exact hsum)
  intro p hp
  have hFe : F p.2 = 0 := by
    have h1 := hc p.2 (Finset.mem_image_of_mem _ hp)
    have h2 : i (F p.2) = 0 := congrArg Subtype.val h1
    exact (map_eq_zero i).mp h2
  let t := (s.filter (fun q => q.2 = p.2)).image Prod.fst
  have hsumt : ∑ l ∈ t, f (l, p.2) = 0 := by
    rw [Finset.sum_image]
    · rw [← hFe]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨q1, q2⟩ := q
      have h2 : q2 = p.2 := (Finset.mem_filter.mp hq).2
      subst h2
      rfl
    · intro q hq q' hq' h
      exact Prod.ext h (((Finset.mem_filter.mp hq).2).trans ((Finset.mem_filter.mp hq').2).symm)
  have hmemt : ∀ l ∈ t, f (l, p.2) ∈ G.pc l := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨q1, q2⟩ := q
    have h2 : q2 = p.2 := (Finset.mem_filter.mp hq).2
    subst h2
    exact hf _ (Finset.mem_filter.mp hq).1
  have hp1 : p.1 ∈ t := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
  have hf0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).mp G.indep t _ hmemt hsumt p.1 hp1
  rw [hxf p hp, show f p = f (p.1, p.2) from rfl, hf0, map_zero, zero_mul]

theorem cubeSubmodule_ne_bot_iff (hv0 : ∀ a, v a ≠ 0) (l : Fin j → ℤ) (e : ι → ℤ) :
    cubeSubmodule i G v l e ≠ ⊥ ↔ G.pc l ≠ ⊥ := by
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hx⟩
    exact ⟨f, hf, fun h => hx (by rw [h, map_zero, zero_mul])⟩
  · rintro ⟨f, hf, hf0⟩
    exact ⟨_, ⟨f, hf, rfl⟩, mul_ne_zero ((map_ne_zero i).mpr hf0)
      (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hv0 a))⟩

theorem cubeGradedPiece_zero : cubeGradedPiece i G v 0 0 = i '' (G.pc 0 : Set K) := by
  ext x
  simp only [cubeGradedPiece, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, Set.mem_ofPred_eq,
    Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩

theorem effectiveDimension_eq {j' : ℕ} (G' : TorusGrading k K' j') (h : (G'.pc 0 : Set K') = i '' (G.pc 0 : Set K)) :
    G'.effectiveDimension = G.effectiveDimension := by
  unfold TorusGrading.effectiveDimension
  rw [h, ← IntermediateField.adjoin_map]
  exact (IntermediateField.equivMap _ i).trdeg_eq.symm

section
variable {j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)

def weightEquiv : ((Fin j → ℤ) × (ι → ℤ)) ≃ₗ[ℤ] (Fin j' → ℤ) where
  toFun p := combineWeight σ p.1 p.2
  invFun := splitWeight σ
  map_add' p q := by
    funext b
    simp only [combineWeight, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rcases σ b with c | c <;> rfl
  map_smul' r p := by
    funext b
    simp only [combineWeight, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rcases σ b with c | c <;> rfl
  left_inv p := splitWeight_combineWeight σ p.1 p.2
  right_inv w := combineWeight_splitWeight σ w

theorem span_prod_univ {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (S : Set A) (h0 : (0 : A) ∈ S) :
    Submodule.span R (S ×ˢ (Set.univ : Set B)) = (Submodule.span R S).prod ⊤ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro ⟨a, b⟩ ⟨ha, -⟩
    exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ha, Submodule.mem_top⟩
  · rintro ⟨a, b⟩ hab
    have ha := (Submodule.mem_prod.mp hab).1
    have h1 : (a, (0 : B)) ∈ Submodule.span R (S ×ˢ (Set.univ : Set B)) := by
      have h3 : LinearMap.inl R A B a ∈ (Submodule.span R S).map (LinearMap.inl R A B) :=
        Submodule.mem_map_of_mem ha
      rw [← Submodule.span_image] at h3
      refine Submodule.span_mono ?_ h3
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hs, Set.mem_univ _⟩
    have h2 : ((0 : A), b) ∈ Submodule.span R (S ×ˢ (Set.univ : Set B)) :=
      Submodule.subset_span ⟨h0, Set.mem_univ _⟩
    have h4 := add_mem h1 h2
    simpa using h4

theorem rank_eq_add_card (G' : TorusGrading k K' j') (hpc : ∀ w, G'.pc w ≠ ⊥ ↔ G.pc (splitWeight σ w).1 ≠ ⊥) :
    G'.rank = G.rank + Fintype.card ι := by
  classical
  have h0 : (0 : Fin j → ℤ) ∈ {l | G.pc l ≠ ⊥} := by
    show G.pc 0 ≠ ⊥
    rw [Submodule.ne_bot_iff]
    exact ⟨1, G.one, one_ne_zero⟩
  have hset : {w | G'.pc w ≠ ⊥} =
      (weightEquiv σ) '' ({l | G.pc l ≠ ⊥} ×ˢ (Set.univ : Set (ι → ℤ))) := by
    rw [LinearEquiv.image_eq_preimage_symm]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    exact hpc w
  unfold TorusGrading.rank
  rw [hset, Submodule.span_image_linearEquiv, LinearEquiv.finrank_map_eq, span_prod_univ _ h0]
  set p := Submodule.span ℤ {l | G.pc l ≠ ⊥}
  have hr : LinearMap.range (LinearMap.prodMap p.subtype
      (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))) = p.prod ⊤ := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, LinearMap.range_id]
  have hinj : Function.Injective (LinearMap.prodMap p.subtype
      (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq, Submodule.subtype_apply,
      LinearMap.id_coe, id] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization

end CubeGradingRank

section CubeGrading

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization
universe u
variable (k : Type u) [Field k]

theorem cubeGradingCharacterization : CubeGradingCharacterization k := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ hq hwt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  have hle : ∀ w, weightPiece i G v σ w ≤ G'.pc w := by
    intro w x hx
    obtain ⟨f, hf, rfl⟩ := (mem_cubeSubmodule i G v).mp hx
    have h := hwt (splitWeight σ w).1 (splitWeight σ w).2 f hf
    rwa [show (fun b => Sum.elim (splitWeight σ w).1 (splitWeight σ w).2 (σ b)) = w from combineWeight_splitWeight σ w] at h
  have heq : ∀ w, G'.pc w = weightPiece i G v σ w := fun w =>
    le_antisymm (le_of_exists_eq_div G'.pc (weightPiece i G v σ) G'.mul G'.indep hle (mul_mem_weightPiece i G v σ hv0)
      (inv_mem_weightPiece i G v σ) (exists_eq_div_iSup_weightPiece i G v σ hq) w) (hle w)
  have h1 : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e := by
    intro l e
    rw [show (fun b => Sum.elim l e (σ b)) = combineWeight σ l e from rfl, heq, weightPiece_combineWeight]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · apply effectiveDimension_eq i G G'
    have h := h1 0 0
    rw [show (fun b => Sum.elim (0 : Fin j → ℤ) (0 : ι → ℤ) (σ b)) = 0 from
      (combineWeight_eq_zero_iff σ).mpr ⟨rfl, rfl⟩] at h
    rw [h, cubeGradedPiece_zero]
  · apply rank_eq_add_card G σ G'
    intro w
    rw [heq, weightPiece, cubeSubmodule_ne_bot_iff i G v hv0]

theorem cubeGradingExists : CubeGradingExists k := by
  intro K K' _ _ _ _ i ι _ v N j G hq
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  let σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm)
  let G' : TorusGrading k K' (j + Fintype.card ι) :=
    { pc := weightPiece i G v σ
      one := one_mem_weightPiece i G v σ
      mul := mul_mem_weightPiece i G v σ hv0
      inv := inv_mem_weightPiece i G v σ
      indep := (iSupIndep_cubeSubmodule i G v hq).comp (splitWeight_injective σ)
      frac := exists_eq_div_iSup_weightPiece i G v σ hq }
  refine ⟨G', σ, fun l e => ?_⟩
  show ((weightPiece i G v σ (combineWeight σ l e)) : Set K') = _
  rw [weightPiece_combineWeight]
  rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeGrading
