module

public import Desingularization.LogResolution.ThickLocalUniformization.GaussTupleDefs
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents

@[expose] public section

section PMonomialExpansionOfFG

open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {κ K : Type u} [Field κ] [CharP κ p] [Field K] [CharP K p] [Algebra κ K]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_pow_mul_eq_sum_pMonomial_of_fg (hκ : IsFrobeniusFinite p κ) (t : ι → K) (A : Subalgebra κ K) (hA : A.FG)
    (hfr : ∀ f : K, ∃ g ∈ A, ∃ h ∈ A, f = g / h) (hsp : ∀ f ∈ A, ∃ a : (ι → Fin p) → K, f = ∑ I, pMonomial p t I * a I ^ p) :
    ∃ j ∈ A, j ≠ 0 ∧ ∀ a ∈ A, ∃ b : (ι → Fin p) → K, (∀ I, b I ∈ A) ∧ j ^ p * a = ∑ I, pMonomial p t I * b I ^ p := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite hκ
  obtain ⟨g0, hg0⟩ := hA
  let G : Finset K := g0 ∪ s.image (algebraMap κ K)
  let g : Fin G.card → K := fun i => (G.equivFin.symm i : K)
  have hgA : ∀ i, g i ∈ A := fun i => by
    rcases Finset.mem_union.1 (G.equivFin.symm i).2 with h | h
    · exact hg0 ▸ Algebra.subset_adjoin h
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
      show (G.equivFin.symm i : K) ∈ A
      rw [← hu]; exact A.algebraMap_mem u
  have hvar : ∀ x ∈ G, HasPBasisComponentsIn p g A x := fun x hx => by
    have := hasPBasisComponentsIn_prod_pow (p := p) g A hgA (Pi.single (G.equivFin ⟨x, hx⟩) 1)
    rw [Finset.prod_eq_single (G.equivFin ⟨x, hx⟩) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same, pow_one] at this
    simpa [g] using this
  have hall : ∀ x ∈ Algebra.adjoin κ (g0 : Set K), HasPBasisComponentsIn p g A x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hvar x (Finset.mem_union_left _ hx)
    | algebraMap c =>
      obtain ⟨f, hf⟩ := hs c
      rw [hf, map_sum]
      refine hasPBasisComponentsIn_sum g A _ _ fun u hu => ?_
      rw [map_mul, map_pow, mul_comm]
      exact hasPBasisComponentsIn_mul_pow g A (hvar _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) (A.algebraMap_mem _)
    | add x y _ _ hx hy => exact hasPBasisComponentsIn_add g A hx hy
    | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul g A hgA hx hy
  have hfr' : ∀ x : K, ∃ d ∈ A, d ≠ 0 ∧ x * d ∈ A := fun x => by
    obtain ⟨n, hn, d, hd, rfl⟩ := hfr x
    by_cases h0 : d = 0
    · exact ⟨1, A.one_mem, one_ne_zero, by simp [h0]⟩
    · exact ⟨d, hd, h0, by rwa [div_mul_cancel₀ _ h0]⟩
  choose d hdA hd0 hdx using hfr'
  have hm : ∀ J, pMonomial p g J ∈ A := fun J => Subalgebra.prod_mem _ fun i _ => A.pow_mem (hgA i) _
  choose c hc using fun J => hsp _ (hm J)
  let j : K := ∏ z : (Fin G.card → Fin p) × (ι → Fin p), d (c z.1 z.2)
  have hj : ∀ J I, c J I * j ∈ A := fun J I => by
    rw [show j = d (c J I) * ∏ z ∈ Finset.univ.erase (J, I), d (c z.1 z.2) from
      (Finset.mul_prod_erase Finset.univ (fun z : (Fin G.card → Fin p) × (ι → Fin p) => d (c z.1 z.2))
        (Finset.mem_univ (J, I))).symm, ← mul_assoc]
    exact A.mul_mem (hdx _) (Subalgebra.prod_mem _ fun z _ => hdA _)
  refine ⟨j, Subalgebra.prod_mem _ fun z _ => hdA _, Finset.prod_ne_zero_iff.2 fun z _ => hd0 _, fun a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hall a (hg0.symm ▸ ha)
  rw [Finset.mul_sum]
  refine hasPBasisComponentsIn_sum t A _ _ fun J _ => ?_
  rw [← mul_assoc]
  refine hasPBasisComponentsIn_mul_pow t A ⟨fun I => c J I * j, hj J, ?_⟩ (hy J)
  rw [hc J, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem exists_mem_eq_mul_of_mul_eq_sum_pMonomial {t : ι → K} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) (R : Subalgebra κ K) (hR : PSpansWithin p (R : Set K) t) (i₀ : ι)
    (c : K) (hc : c ∈ R) (b : (ι → Fin p) → K) (hb : t i₀ * c = ∑ I, pMonomial p t I * b I ^ p) (I : ι → Fin p)
    (h0 : (I i₀ : ℕ) = 0) : ∃ y ∈ R, b I = t i₀ * y := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, ha, rfl⟩ := hR c hc
  let sh : (ι → Fin p) ≃ (ι → Fin p) := Equiv.addRight (Pi.single i₀ 1)
  let b' : (ι → Fin p) → K := fun J => if (J i₀ : ℕ) = 0 then t i₀ * a (sh.symm J) else a (sh.symm J)
  have key : t i₀ * ∑ I, pMonomial p t I * a I ^ p = ∑ J, pMonomial p t J * b' J ^ p := by
    rw [← sh.sum_comp (fun J => pMonomial p t J * b' J ^ p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hs : ∀ i, i ≠ i₀ → sh J i = J i := fun i hi => by simp [sh, Pi.single_eq_of_ne hi]
    have hs0 : ((sh J i₀ : Fin p) : ℕ) = (J i₀ + 1) % p := by
      simp [sh, Fin.val_add, Nat.mod_eq_of_lt hp.out.one_lt]
    have e1 : ∀ L : ι → Fin p, pMonomial p t L = t i₀ ^ (L i₀ : ℕ) * ∏ i ∈ Finset.univ.erase i₀, t i ^ (L i : ℕ) := fun L =>
      (Finset.mul_prod_erase Finset.univ (fun i => t i ^ (L i : ℕ)) (Finset.mem_univ i₀)).symm
    have e2 : ∏ i ∈ Finset.univ.erase i₀, t i ^ (sh J i : ℕ) = ∏ i ∈ Finset.univ.erase i₀, t i ^ (J i : ℕ) :=
      Finset.prod_congr rfl fun i hi => by rw [hs i (Finset.ne_of_mem_erase hi)]
    simp only [b', Equiv.symm_apply_apply]
    rw [e1 (sh J), e1 J, e2, hs0]
    rcases (Nat.succ_le_of_lt (J i₀).2).lt_or_eq with h | h
    · have h' : (J i₀ : ℕ) + 1 < p := h
      rw [Nat.mod_eq_of_lt h', if_neg (Nat.succ_ne_zero _), pow_succ]; ring
    · have h' : (J i₀ : ℕ) + 1 = p := h
      rw [h', Nat.mod_self, if_pos rfl, mul_pow]
      have : t i₀ ^ p = t i₀ * t i₀ ^ (J i₀ : ℕ) := by rw [← pow_succ', h']
      rw [this]; ring
  have := congrFun (eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hI b b' (hb.symm.trans key)) I
  exact ⟨a (sh.symm I), ha _, by rw [this]; simp only [b', h0, if_true]⟩

end Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents

end PMonomialExpansionOfFG

section FGClosedUnderComponents

open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents

theorem GaussTupleExponents.exists_valuation_eq_one_mul_eq_mul_of_fg {p : ℕ} [hp : Fact p.Prime] {κ K : Type u} [Field κ] [CharP κ p] [Field K] [CharP K p] [Algebra κ K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : Valuation K ℝ≥0) {t : ι → K} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) (A' R : Subalgebra κ K)
    (hfg : A'.FG) (hle : A' ≤ R) (ht : ∀ i, t i ∈ A') (hA : PSpansWithin p (A' : Set K) t) (hR : PSpansWithin p (R : Set K) t)
    (hv : ∀ f ∈ R, v f ≤ 1) (i₀ : ι) (hx : v (t i₀) < 1) :
    ∃ s ∈ A', v s = 1 ∧ ∀ a ∈ A', (∃ y ∈ R, a = t i₀ * y) → ∃ y ∈ A', s * a = t i₀ * y := by
  classical
  have : Algebra.FiniteType κ A' := (Subalgebra.fg_iff_finiteType A').mp hfg
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing κ A'
  let q : Ideal A' :=
    { carrier := {a | ∃ y ∈ R, (a : K) = t i₀ * y}
      add_mem' := by
        rintro a b ⟨y, hy, ha⟩ ⟨z, hz, hb⟩
        exact ⟨y + z, R.add_mem hy hz, by rw [Subalgebra.coe_add, ha, hb, mul_add]⟩
      zero_mem' := ⟨0, R.zero_mem, by simp⟩
      smul_mem' := by
        rintro c a ⟨y, hy, ha⟩
        exact ⟨c * y, R.mul_mem (hle c.2) hy, by rw [smul_eq_mul, Subalgebra.coe_mul, ha]; ring⟩ }
  let x : A' := ⟨t i₀, ht i₀⟩
  have hsub : q ≤ Ideal.span {x} ⊔ q • q := by
    rintro a ⟨c, hc, ha⟩
    obtain ⟨b, hb, e⟩ := hA a a.2
    let mon : (ι → Fin p) → A' := fun I => ∏ i, (⟨t i, ht i⟩ : A') ^ (I i : ℕ)
    have e' : a = ∑ I, mon I * (⟨b I, hb I⟩ : A') ^ p := Subtype.ext (by
      rw [e]; simp [mon, pMonomial])
    rw [e']
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases h0 : (I i₀ : ℕ) = 0
    · refine Submodule.mem_sup_right (Ideal.mul_mem_left _ _ ?_)
      have hq : (⟨b I, hb I⟩ : A') ∈ q := exists_mem_eq_mul_of_mul_eq_sum_pMonomial hI R hR i₀ c hc b (ha.symm.trans e) I h0
      obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
      have e2 : (⟨b I, hb I⟩ : A') ^ p = ⟨b I, hb I⟩ ^ m * (⟨b I, hb I⟩ * ⟨b I, hb I⟩) := by
        conv_lhs => rw [hm]
        ring
      rw [e2]
      exact Ideal.mul_mem_left _ _ (Submodule.smul_mem_smul hq hq)
    · refine Submodule.mem_sup_left (Ideal.mul_mem_right _ _ ?_)
      refine Ideal.mem_span_singleton.2 (dvd_trans (dvd_pow_self x h0) ?_)
      exact Finset.dvd_prod_of_mem (fun i => (⟨t i, ht i⟩ : A') ^ (I i : ℕ)) (Finset.mem_univ i₀)
  obtain ⟨s, hs1, hs⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (IsNoetherian.noetherian q) le_rfl hsub
  refine ⟨s, s.2, ?_, fun a ha hq => ?_⟩
  · obtain ⟨y, hy, e⟩ := hs1
    have h1 : v ((s : K) - 1) < 1 := by
      have e' : (s : K) - 1 = t i₀ * y := by simpa using e
      rw [e', map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hv y hy)) hx
    have := v.map_one_add_of_lt h1
    simpa using this
  · have h1 : s • (⟨a, ha⟩ : A') ∈ Ideal.span {x} := hs (Submodule.smul_mem_pointwise_smul _ s q hq)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h1
    exact ⟨y, y.2, by simpa [x] using congrArg Subtype.val hy⟩

theorem existsFGClosedUnderComponents : ExistsFGClosedUnderComponents.{u} := by
  intro p hp κ K _ _ _ _ _ hκ v ι _ _ t r σ A R hI htR hR hv hinv hx hfg hfr hAR hden
  classical
  let A₁ : Subalgebra κ K := A ⊔ Algebra.adjoin κ (Set.range t)
  have hA₁ : A₁.FG := hfg.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range t, rfl⟩)
  have hA₁R : A₁ ≤ R := sup_le hAR (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact htR i))
  have ht₁ : ∀ i, t i ∈ A₁ := fun i => (le_sup_right : _ ≤ A₁) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hfr₁ : ∀ f : K, ∃ g ∈ A₁, ∃ h ∈ A₁, f = g / h := fun f => by
    obtain ⟨g, hg, h, hh, e⟩ := hfr f
    exact ⟨g, (le_sup_left : A ≤ A₁) hg, h, (le_sup_left : A ≤ A₁) hh, e⟩
  obtain ⟨j, hj, hj0, hcond⟩ := exists_pow_mul_eq_sum_pMonomial_of_fg (p := p) hκ t A₁ hA₁ hfr₁ fun f hf => by
    obtain ⟨a, -, e⟩ := hR f (hA₁R hf); exact ⟨a, e⟩
  have htop : ∀ f : K, f ∈ IntermediateField.adjoin κ (A₁ : Set K) := fun f => by
    obtain ⟨g, hg, h, hh, rfl⟩ := hfr₁ f
    exact div_mem (IntermediateField.subset_adjoin _ _ hg) (IntermediateField.subset_adjoin _ _ hh)
  have hL : PSpansWithin p (IntermediateField.adjoin κ (A₁ : Set K) : Set K) t := fun f _ => by
    obtain ⟨g, hg, h, hh, rfl⟩ := hfr₁ f
    obtain ⟨a, -, e⟩ := hR (g * h ^ (p - 1)) (R.mul_mem (hA₁R hg) (R.pow_mem (hA₁R hh) _))
    obtain ⟨b, -, e'⟩ := hasPBasisComponentsIn_mul_pow t (⊤ : Subalgebra κ K) ⟨a, fun _ => trivial, e⟩ (c := h⁻¹) trivial
    refine ⟨b, fun _ => htop _, Eq.trans ?_ e'⟩
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    by_cases h0 : h = 0
    · simp [h0, hp.out.ne_zero]
    · rw [inv_pow, hm, Nat.add_sub_cancel, pow_succ]; field_simp
  obtain ⟨A', hA'fg, h1, hle, -, hsp⟩ := existsFGPBasisSubalgebraBetween (p := p) κ K t A₁ R j hκ hA₁ hI ht₁ hL hj hj0 hcond hA₁R hR
  have hAA : A ≤ A' := le_sup_left.trans h1
  have ht' : ∀ i, t i ∈ A' := fun i => h1 (ht₁ i)
  refine ⟨A', hA'fg, hAA, hle, ht', hsp, fun f => ⟨fun hf => ?_, ?_⟩⟩
  swap
  · rintro ⟨g, hg, h, hh, hh1, rfl⟩
    rw [div_eq_mul_inv]
    exact R.mul_mem (hle hg) (hinv h (hle hh) hh1)
  let P : K → Prop := fun f => ∃ g ∈ A', ∃ h ∈ A', v h = 1 ∧ f = g / h
  let S : K → Prop := fun m => m ∈ A' ∧ ∀ y ∈ R, P (m * y) → m ≠ 0 → P y
  have hne : ∀ h : K, v h = 1 → h ≠ 0 := fun h h1 h0 => by simp [h0] at h1
  have hS1 : S 1 := ⟨A'.one_mem, fun y _ h _ => by simpa using h⟩
  have hSm : ∀ m n, S m → S n → S (m * n) := fun m n hm hn => ⟨A'.mul_mem hm.1 hn.1, fun y hy h h0 =>
    hn.2 y hy (hm.2 (n * y) (R.mul_mem (hle hn.1) hy) (by rwa [← mul_assoc]) (left_ne_zero_of_mul h0))
      (right_ne_zero_of_mul h0)⟩
  have hSx : ∀ i, S (t (σ i)) := fun i => ⟨ht' _, fun y hy ⟨g, hg, h, hh, hh1, e⟩ h0 => by
    obtain ⟨s, hs, hs1, hdiv⟩ := GaussTupleExponents.exists_valuation_eq_one_mul_eq_mul_of_fg v hI A' R hA'fg hle ht' hsp hR hv (σ i) (hx i)
    have e1 : g = t (σ i) * (y * h) := by rw [← mul_assoc, e, div_mul_cancel₀ _ (hne h hh1)]
    obtain ⟨z, hz, e2⟩ := hdiv g hg ⟨y * h, R.mul_mem hy (hle hh), e1⟩
    refine ⟨z, hz, s * h, A'.mul_mem hs hh, by rw [map_mul, hs1, hh1, one_mul], ?_⟩
    rw [eq_div_iff (mul_ne_zero (hne s hs1) (hne h hh1))]
    apply mul_left_cancel₀ h0
    rw [← e2, e1]; ring⟩
  have hSn : ∀ n : Fin r → ℕ, S (∏ i, t (σ i) ^ n i) := fun n =>
    Finset.prod_induction _ S hSm hS1 fun i _ => by
      induction n i with
      | zero => simpa using hS1
      | succ k ih => rw [pow_succ]; exact hSm _ _ ih (hSx i)
  have ht0 : ∀ i, t i ≠ 0 := fun i h0 => by
    have := hI (fun I => if I = (fun _ => ⟨1, hp.out.one_lt⟩) then 1 else 0) (by
      rw [Finset.sum_eq_single (fun _ => ⟨1, hp.out.one_lt⟩) (fun J _ hJ => by simp [hJ, hp.out.ne_zero]) (by simp)]
      rw [show pMonomial p t (fun _ => ⟨1, hp.out.one_lt⟩) = 0 from Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]),
        zero_mul]) (fun _ => ⟨1, hp.out.one_lt⟩)
    simp at this
  obtain ⟨b, hb, ⟨e, he, he1, α, hbe⟩, hfb⟩ := hden f hf
  let Mp : K := ∏ i, t (σ i) ^ (α i).toNat
  let Mm : K := ∏ i, t (σ i) ^ (-α i).toNat
  have hM : b * Mm = Mp * e := by
    rw [hbe, mul_assoc, mul_comm Mp, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ht0 _)]
    congr 1
    omega
  have hMp0 : Mp ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht0 _)
  have hPA : ∀ g ∈ A', P g := fun g hg => ⟨g, hg, 1, A'.one_mem, map_one v, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hh1, e1⟩ := (hSn _).2 e he (hM ▸ hPA _ (A'.mul_mem (hAA hb) (hSn _).1)) hMp0
  obtain ⟨g', hg', h', hh', hh1', e2⟩ := (hSn fun i => (α i).toNat).2 (f * e) (R.mul_mem hf he) (by
    have : (∏ i, t (σ i) ^ (α i).toNat) * (f * e) = f * b * Mm := by rw [mul_assoc f b, hM]; ring
    rw [this]
    exact hPA _ (A'.mul_mem (hAA hfb) (hSn _).1)) hMp0
  have hg1 : v g = 1 := by
    have : g = e * h := by rw [e1, div_mul_cancel₀ _ (hne h hh1)]
    rw [this, map_mul, he1, hh1, one_mul]
  refine ⟨g' * h, A'.mul_mem hg' hh, h' * g, A'.mul_mem hh' hg, by rw [map_mul, hh1', hg1, one_mul], ?_⟩
  have := hne h hh1; have := hne h' hh1'; have := hne g hg1
  rw [e1] at e2
  field_simp at e2 ⊢
  linear_combination e2

end Desingularization.LogResolution.ThickLocalUniformization

end FGClosedUnderComponents
