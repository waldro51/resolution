module

public import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower

@[expose] public section

section LeadingTermPreservation

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

noncomputable def revLex (m : ℕ) : MonomialOrder (Fin m) :=
  (MonomialOrder.lex : MonomialOrder (Fin m)ᵒᵈ)

theorem isVariableOrderMonotone_revLex (m : ℕ) : IsVariableOrderMonotone (revLex m) := by
  intro l a hla
  show toLex (Finsupp.single (OrderDual.toDual l) 1) < toLex (Finsupp.single (OrderDual.toDual a) 1)
  refine ⟨OrderDual.toDual a, fun k hk => ?_, ?_⟩
  · have hk' : a < OrderDual.ofDual k := hk
    have h1 : OrderDual.ofDual k ≠ l := fun h => by subst h; exact absurd (hla.trans hk') (lt_irrefl _)
    have h2 : OrderDual.ofDual k ≠ a := fun h => by rw [h] at hk'; exact lt_irrefl _ hk'
    simp only [ofLex_toLex]
    rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
    · exact fun h => h2 (congrArg OrderDual.ofDual h)
    · exact fun h => h1 (congrArg OrderDual.ofDual h)
  · simp only [ofLex_toLex]
    rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_same]
    · exact Nat.zero_lt_one
    · exact fun h => (ne_of_lt hla) (congrArg OrderDual.ofDual h).symm

section
variable {m : ℕ} (mo : MonomialOrder (Fin m)) {R : Type u} [Field R]

def IsBelowDegree (h : MvPolynomial (Fin m) R) (δ : Fin m →₀ ℕ) : Prop :=
  ∀ d ∈ h.support, mo.toSyn d < mo.toSyn δ

variable {mo}

theorem degree_lt_of_isBelowDegree {h : MvPolynomial (Fin m) R} {δ : Fin m →₀ ℕ} (hl : IsBelowDegree mo h δ)
    (h0 : h ≠ 0) : mo.toSyn (mo.degree h) < mo.toSyn δ :=
  hl _ ((mo.degree_mem_support_iff h).mpr h0)

theorem degree_add_and_leadingCoeff_add_of_isBelowDegree {f h : MvPolynomial (Fin m) R} (hl : IsBelowDegree mo h (mo.degree f)) :
    mo.degree (f + h) = mo.degree f ∧ mo.leadingCoeff (f + h) = mo.leadingCoeff f := by
  by_cases h0 : h = 0
  · simp [h0]
  have := degree_lt_of_isBelowDegree hl h0
  exact ⟨mo.degree_add_of_lt this, mo.leadingCoeff_add_of_lt this⟩

theorem isBelowDegree_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin m) R) (δ : Fin m →₀ ℕ)
    (hF : ∀ i ∈ s, IsBelowDegree mo (F i) δ) : IsBelowDegree mo (∑ i ∈ s, F i) δ := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hF i hi d hd'

theorem isBelowDegree_smul {h : MvPolynomial (Fin m) R} {δ : Fin m →₀ ℕ} (c : R) (hl : IsBelowDegree mo h δ) :
    IsBelowDegree mo (c • h) δ := fun d hd => hl d (support_smul hd)

theorem isBelowDegree_mono {h : MvPolynomial (Fin m) R} {δ δ' : Fin m →₀ ℕ} (hl : IsBelowDegree mo h δ)
    (hδ : mo.toSyn δ ≤ mo.toSyn δ') : IsBelowDegree mo h δ' := fun d hd => (hl d hd).trans_le hδ

variable (g : Matrix (Fin m) (Fin m) R)

theorem isBelowDegree_linearSubst_X_sub (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (a : Fin m) :
    IsBelowDegree mo (linearSubst g (X a) - X a) (Finsupp.single a 1) := by
  classical
  have e : linearSubst g (X a) - X a =
      ∑ l, monomial (Finsupp.single l 1) (g a l - if l = a then 1 else 0) := by
    simp only [map_sub, Finset.sum_sub_distrib, linearSubst, aeval_X]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [C_mul_X_eq_monomial]
    · rw [Finset.sum_eq_single a]
      · simp [X]
      · intro b _ hb; simp [hb]
      · simp
  rw [e]
  intro d hd
  classical
  obtain ⟨l, -, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [support_monomial] at hd'
  by_cases hc : (g a l - if l = a then 1 else 0) = 0
  · rw [if_pos hc] at hd'; simp at hd'
  rw [if_neg hc, Finset.mem_singleton] at hd'
  subst hd'
  rcases lt_trichotomy l a with h | h | h
  · exact hmo l a h
  · subst h; exact absurd (by simp [hg.1]) hc
  · exfalso; apply hc; rw [hg.2 a l h, if_neg (ne_of_gt h)]; simp

variable (mo) in
def PreservesLeading (f : MvPolynomial (Fin m) R) : Prop :=
  mo.degree (linearSubst g f) = mo.degree f ∧ mo.leadingCoeff (linearSubst g f) = mo.leadingCoeff f

variable {g}

theorem linearSubst_ne_zero_of_preservesLeading {f : MvPolynomial (Fin m) R} (hf : f ≠ 0) (k : PreservesLeading mo g f) : linearSubst g f ≠ 0 := by
  intro h
  have := k.2
  rw [h, MonomialOrder.leadingCoeff_zero] at this
  exact (mo.leadingCoeff_ne_zero_iff.mpr hf) this.symm

theorem preservesLeading_mul {f q : MvPolynomial (Fin m) R} (hf : f ≠ 0) (hq : q ≠ 0) (kf : PreservesLeading mo g f)
    (kq : PreservesLeading mo g q) : PreservesLeading mo g (f * q) := by
  have hf' := linearSubst_ne_zero_of_preservesLeading hf kf
  have hq' := linearSubst_ne_zero_of_preservesLeading hq kq
  unfold PreservesLeading
  rw [map_mul, mo.degree_mul hf' hq', mo.degree_mul hf hq, MonomialOrder.leadingCoeff_mul,
    MonomialOrder.leadingCoeff_mul, kf.1, kq.1, kf.2, kq.2]
  exact ⟨rfl, rfl⟩

theorem preservesLeading_X (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (a : Fin m) : PreservesLeading mo g (X a) := by
  have h := isBelowDegree_linearSubst_X_sub g hmo hg a
  have hX : mo.degree (X a : MvPolynomial (Fin m) R) = Finsupp.single a 1 := mo.degree_X
  rw [← hX] at h
  have := degree_add_and_leadingCoeff_add_of_isBelowDegree h
  have e : X a + (linearSubst g (X a) - X a) = linearSubst g (X a) := by abel
  rwa [e] at this

theorem preservesLeading_one : PreservesLeading mo g (1 : MvPolynomial (Fin m) R) := by
  unfold PreservesLeading; rw [map_one]; exact ⟨rfl, rfl⟩

theorem preservesLeading_X_pow (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (a : Fin m) (k : ℕ) :
    PreservesLeading mo g (X a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact preservesLeading_one
  | succ k ih =>
    rw [pow_succ]
    exact preservesLeading_mul (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _) ih (preservesLeading_X hmo hg a)

theorem preservesLeading_monomial (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (β : Fin m →₀ ℕ) :
    PreservesLeading mo g (monomial β (1 : R)) := by
  induction β using Finsupp.induction with
  | zero => rw [show monomial (0 : Fin m →₀ ℕ) (1 : R) = 1 by simp]; exact preservesLeading_one
  | single_add a b f _ _ ih =>
    have e : monomial (Finsupp.single a b + f) (1 : R) = X a ^ b * monomial f 1 := by
      rw [X_pow_eq_monomial, monomial_mul, mul_one]
    rw [e]
    exact preservesLeading_mul (pow_ne_zero _ (X_ne_zero _)) (by simp) (preservesLeading_X_pow hmo hg a b) ih

theorem isBelowDegree_linearSubst_monomial_sub (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (β : Fin m →₀ ℕ) :
    IsBelowDegree mo (linearSubst g (monomial β 1) - monomial β 1) β := by
  classical
  have k := preservesLeading_monomial hmo hg β
  have hdeg : mo.degree (monomial β (1 : R)) = β := by simp [mo.degree_monomial]
  have hlc : mo.leadingCoeff (monomial β (1 : R)) = 1 := mo.leadingCoeff_monomial 1
  intro d hd
  rw [mem_support_iff, coeff_sub, coeff_monomial] at hd
  by_cases hdb : d = β
  · subst hdb
    exfalso; apply hd
    have h2 := k.2
    rw [hlc] at h2
    unfold MonomialOrder.leadingCoeff at h2
    rw [k.1, hdeg] at h2
    simp [h2]
  · rw [if_neg (Ne.symm hdb), sub_zero] at hd
    have := mo.le_degree (mem_support_iff.mpr hd)
    rw [k.1, hdeg] at this
    exact lt_of_le_of_ne this (fun h => hdb (mo.toSyn.injective h))

theorem isBelowDegree_linearSubst_sub (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (f : MvPolynomial (Fin m) R) :
    IsBelowDegree mo (linearSubst g f - f) (mo.degree f) := by
  have e : linearSubst g f - f = ∑ β ∈ f.support, coeff β f • (linearSubst g (monomial β 1) - monomial β 1) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_sub, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  exact isBelowDegree_sum _ _ _ fun β hβ => isBelowDegree_smul _ (isBelowDegree_mono (isBelowDegree_linearSubst_monomial_sub hmo hg β) (mo.le_degree hβ))

theorem preservesLeading_of_isLowerUnitriangular (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (f : MvPolynomial (Fin m) R) : PreservesLeading mo g f := by
  have := degree_add_and_leadingCoeff_add_of_isBelowDegree (isBelowDegree_linearSubst_sub hmo hg f)
  have e : f + (linearSubst g f - f) = linearSubst g f := by abel
  rwa [e] at this

end

section
variable {m : ℕ} {R : Type u} [Field R]

def polyWithCoeffsIn (O : Subring R) : Subring (MvPolynomial (Fin m) R) where
  carrier := {f | ∀ β, f.coeff β ∈ O}
  mul_mem' {f q} hf hq β := by
    classical
    rw [coeff_mul]; exact O.sum_mem fun x _ => O.mul_mem (hf _) (hq _)
  one_mem' β := by
    classical
    rw [coeff_one]; split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' hf hq β := by rw [coeff_add]; exact O.add_mem (hf β) (hq β)
  zero_mem' β := by rw [coeff_zero]; exact O.zero_mem
  neg_mem' hf β := by rw [coeff_neg]; exact O.neg_mem (hf β)

theorem mem_polyWithCoeffsIn_iff {O : Subring R} {f : MvPolynomial (Fin m) R} : f ∈ polyWithCoeffsIn O ↔ ∀ β, f.coeff β ∈ O :=
  Iff.rfl

theorem C_mem_polyWithCoeffsIn {O : Subring R} {c : R} (hc : c ∈ O) :
    (C c : MvPolynomial (Fin m) R) ∈ polyWithCoeffsIn O := by
  rw [mem_polyWithCoeffsIn_iff]; intro β; classical
  rw [coeff_C]; split_ifs
  · exact hc
  · exact O.zero_mem

theorem X_mem_polyWithCoeffsIn (O : Subring R) (a : Fin m) : (X a : MvPolynomial (Fin m) R) ∈ polyWithCoeffsIn O := by
  rw [mem_polyWithCoeffsIn_iff]; intro β; classical
  rw [coeff_X']; split_ifs
  · exact O.one_mem
  · exact O.zero_mem

theorem linearSubst_mem_polyWithCoeffsIn {O : Subring R} {g : Matrix (Fin m) (Fin m) R} (hgO : ∀ a l, g a l ∈ O)
    {f : MvPolynomial (Fin m) R} (hf : f ∈ polyWithCoeffsIn O) : linearSubst g f ∈ polyWithCoeffsIn O := by
  rw [f.as_sum, map_sum]
  refine Subring.sum_mem _ fun β _ => ?_
  rw [linearSubst, aeval_monomial]
  refine Subring.mul_mem _ ?_ ?_
  · rw [algebraMap_eq]; exact C_mem_polyWithCoeffsIn (hf β)
  · unfold Finsupp.prod
    refine Subring.prod_mem _ fun a _ => Subring.pow_mem _ ?_ _
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_polyWithCoeffsIn (hgO a l)) (X_mem_polyWithCoeffsIn O l)

theorem hasIntegralMonicTriangularBasis_map_linearSubst {mo : MonomialOrder (Fin m)} (hmo : IsVariableOrderMonotone mo) (O : Subring R)
    (V : Submodule R (MvPolynomial (Fin m) R)) (g : Matrix (Fin m) (Fin m) R) (hg : IsLowerUnitriangular g)
    (hgO : ∀ a l, g a l ∈ O) (h : HasIntegralMonicTriangularBasis mo O V) : HasIntegralMonicTriangularBasis mo O (V.map (linearSubst g).toLinearMap) := by
  obtain ⟨r, G, hspan, hO, hmon, hinj⟩ := h
  refine ⟨r, fun s => linearSubst g (G s), ?_, ?_, ?_, ?_⟩
  · rw [← hspan, Submodule.map_span, ← Set.range_comp]; rfl
  · intro s β; exact (linearSubst_mem_polyWithCoeffsIn hgO (mem_polyWithCoeffsIn_iff.mpr fun β => hO s β)) β
  · intro s
    have k := preservesLeading_of_isLowerUnitriangular hmo hg (G s)
    unfold MonomialOrder.Monic; rw [k.2]; exact hmon s
  · intro s t hst
    apply hinj
    simp only at hst ⊢
    rwa [(preservesLeading_of_isLowerUnitriangular hmo hg (G s)).1, (preservesLeading_of_isLowerUnitriangular hmo hg (G t)).1] at hst

end

end Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

end LeadingTermPreservation

section MonicTriangularBasis

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

section
variable {m : ℕ} (mo : MonomialOrder (Fin m)) {κ : Type u} [Field κ]

theorem exists_span_eq_monic_injective_degree : ∀ (k : ℕ) (W : Submodule κ (MvPolynomial (Fin m) κ)), FiniteDimensional κ W →
    Module.finrank κ W = k → ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) κ),
      Submodule.span κ (Set.range G) = W ∧ (∀ s, mo.Monic (G s)) ∧
      Function.Injective fun s => mo.degree (G s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hW hk
  by_cases hbot : W = ⊥
  · exact ⟨0, Fin.elim0, by simp [hbot], fun s => s.elim0, fun s => s.elim0⟩
  classical
  have hne : ∃ f ∈ W, f ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let D : Set mo.syn := {x | ∃ f ∈ W, f ≠ 0 ∧ mo.toSyn (mo.degree f) = x}
  have hD : D.Nonempty := by
    obtain ⟨f, hf, h0⟩ := hne
    exact ⟨mo.toSyn (mo.degree f), by simp only [D, Set.mem_ofPred_eq]; exact ⟨f, hf, h0, rfl⟩⟩
  have := mo.wellFoundedLT_syn
  have hm := WellFounded.min_mem wellFounded_lt D hD
  simp only [D, Set.mem_ofPred_eq] at hm
  obtain ⟨f₀, hf₀W, hf₀, hmin⟩ := hm
  have hle : ∀ f ∈ W, f ≠ 0 → mo.toSyn (mo.degree f₀) ≤ mo.toSyn (mo.degree f) := by
    intro f hf h0
    rw [hmin]
    exact WellFounded.min_le wellFounded_lt
      (show mo.toSyn (mo.degree f) ∈ D by simp only [D, Set.mem_ofPred_eq]; exact ⟨f, hf, h0, rfl⟩)
  set δ := mo.degree f₀ with hδ
  let W' : Submodule κ (MvPolynomial (Fin m) κ) := W ⊓ LinearMap.ker (lcoeff κ δ)
  have memW' : ∀ f, f ∈ W' ↔ f ∈ W ∧ coeff δ f = 0 := fun f => by
    simp only [W', Submodule.mem_inf, LinearMap.mem_ker, lcoeff_apply]
  have hW'lt : W' < W := by
    refine lt_of_le_of_ne inf_le_left (fun h => ?_)
    have : f₀ ∈ W' := h ▸ hf₀W
    exact (mo.coeff_degree_ne_zero_iff.mpr hf₀) ((memW' _).mp this).2
  have : FiniteDimensional κ W' := Submodule.finiteDimensional_of_le inf_le_left
  have hlt := Submodule.finrank_lt_finrank_of_lt hW'lt
  obtain ⟨r, G', hspan, hmon, hinj⟩ := ih _ (hk ▸ hlt) W' inferInstance rfl
  have hG'W' : ∀ s, G' s ∈ W' := fun s => hspan ▸ Submodule.subset_span ⟨s, rfl⟩
  have hG'deg : ∀ s, mo.toSyn δ < mo.toSyn (mo.degree (G' s)) := by
    intro s
    have hm := (memW' _).mp (hG'W' s)
    refine lt_of_le_of_ne (hle _ hm.1 (hmon s).ne_zero) (fun h => ?_)
    have e : mo.degree (G' s) = δ := mo.toSyn.injective h.symm
    have h1 := (hmon s).coeff_degree
    rw [e, hm.2] at h1
    exact zero_ne_one h1
  have hc : (mo.leadingCoeff f₀)⁻¹ ≠ 0 := inv_ne_zero (mo.leadingCoeff_ne_zero_iff.mpr hf₀)
  set f₁ := (mo.leadingCoeff f₀)⁻¹ • f₀ with hf₁
  have hsupp : f₁.support = f₀.support := support_smul_eq hc f₀
  have hdeg1 : mo.degree f₁ = δ := by unfold MonomialOrder.degree; rw [hsupp]; rfl
  have hcoef1 : coeff δ f₁ = 1 := by
    rw [hf₁, coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (mo.leadingCoeff_ne_zero_iff.mpr hf₀)
  have hmon1 : mo.Monic f₁ := by
    unfold MonomialOrder.Monic MonomialOrder.leadingCoeff; rw [hdeg1]; exact hcoef1
  have hf₁W : f₁ ∈ W := W.smul_mem _ hf₀W
  refine ⟨r + 1, Fin.cons f₁ G', ?_, ?_, ?_⟩
  · rw [Fin.range_cons, Submodule.span_insert]
    apply le_antisymm
    · refine sup_le ?_ (hspan ▸ inf_le_left)
      rw [Submodule.span_singleton_le_iff_mem]; exact hf₁W
    · intro w hw
      rw [hspan, Submodule.mem_sup]
      refine ⟨coeff δ w • f₁, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, w - coeff δ w • f₁, ?_,
        by abel⟩
      rw [memW']
      refine ⟨W.sub_mem hw (W.smul_mem _ hf₁W), ?_⟩
      rw [coeff_sub, coeff_smul, smul_eq_mul, hcoef1, mul_one, sub_self]
  · intro s
    refine Fin.cases ?_ (fun s => ?_) s
    · simpa using hmon1
    · simpa using hmon s
  · intro s t
    refine Fin.cases (Fin.cases (fun _ => rfl) (fun t h => ?_) t) (fun s => Fin.cases (fun h => ?_)
      (fun t h => ?_) t) s
    · simp only [Fin.cons_zero, Fin.cons_succ, hdeg1] at h
      exact absurd (congrArg mo.toSyn h) (hG'deg t).ne
    · simp only [Fin.cons_zero, Fin.cons_succ, hdeg1] at h
      exact absurd (congrArg mo.toSyn h.symm) (hG'deg s).ne
    · simp only [Fin.cons_succ] at h
      rw [hinj h]

end

section
variable {m : ℕ} {κ R : Type u} [Field κ] [Field R] (φ : κ →+* R)

theorem degree_map_of_injective (mo : MonomialOrder (Fin m)) (f : MvPolynomial (Fin m) κ) :
    mo.degree (map φ f) = mo.degree f := by
  classical
  unfold MonomialOrder.degree; rw [support_map_of_injective _ φ.injective]

theorem map_mem_span_image {A : Set (MvPolynomial (Fin m) κ)} {x : MvPolynomial (Fin m) κ}
    (hx : x ∈ Submodule.span κ A) : map φ x ∈ Submodule.span R (map φ '' A) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

theorem hasIntegralMonicTriangularBasis_spanMap (mo : MonomialOrder (Fin m)) (O : Subring R) (J : Set (MvPolynomial (Fin m) κ))
    (hJ : TotalDegreeBounded J) (hφ : ∀ x, φ x ∈ O) : HasIntegralMonicTriangularBasis mo O (spanMap φ J) := by
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span κ J ≤ restrictTotalDegree (Fin m) κ N :=
    Submodule.span_le.mpr fun G hG => (mem_restrictTotalDegree _ _ _).mpr (hN G hG)
  have : FiniteDimensional κ (Submodule.span κ J) := Submodule.finiteDimensional_of_le hle
  obtain ⟨r, G, hspan, hmon, hinj⟩ := exists_span_eq_monic_injective_degree mo _ _ this rfl
  refine ⟨r, fun s => map φ (G s), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      exact map_mem_span_image φ (hspan ▸ Submodule.subset_span ⟨s, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := map_mem_span_image φ (A := Set.range G) (hspan.symm ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
  · intro s β; rw [coeff_map]; exact hφ _
  · intro s
    unfold MonomialOrder.Monic MonomialOrder.leadingCoeff
    rw [degree_map_of_injective, coeff_map, (hmon s).coeff_degree, map_one]
  · intro s t h
    apply hinj
    simpa only [degree_map_of_injective] using h

end

end Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

end MonicTriangularBasis
