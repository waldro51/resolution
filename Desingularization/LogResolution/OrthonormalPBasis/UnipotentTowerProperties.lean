module

public import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower

@[expose] public section

section MonicTriangularBasis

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
  rw [mem_support_iff, MvPolynomial.coeff_sub, coeff_monomial] at hd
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
  have e : linearSubst g f - f = ∑ β ∈ f.support, AddMonoidAlgebra.coeff f β • (linearSubst g (monomial β 1) - monomial β 1) := by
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
  add_mem' hf hq β := by rw [MvPolynomial.coeff_add]; exact O.add_mem (hf β) (hq β)
  zero_mem' β := by rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]; exact O.zero_mem
  neg_mem' hf β := by rw [MvPolynomial.coeff_neg]; exact O.neg_mem (hf β)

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
  have memW' : ∀ f, f ∈ W' ↔ f ∈ W ∧ AddMonoidAlgebra.coeff f δ = 0 := fun f => by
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
  have hcoef1 : AddMonoidAlgebra.coeff f₁ δ = 1 := by
    rw [hf₁, MvPolynomial.coeff_smul, smul_eq_mul]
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
      refine ⟨AddMonoidAlgebra.coeff w δ • f₁, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, w - AddMonoidAlgebra.coeff w δ • f₁, ?_,
        by abel⟩
      rw [memW']
      refine ⟨W.sub_mem hw (W.smul_mem _ hf₁W), ?_⟩
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul, hcoef1, mul_one, sub_self]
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

end MonicTriangularBasis

section GenericUnitriangular

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

def BelowDiagPlace (m : ℕ) : Type := {z : Fin m × Fin m // z.2 < z.1}

def diagonalDistanceRank {m : ℕ} (z : BelowDiagPlace m) : ℕ := ((z.1.1 : ℕ) - z.1.2) * m + z.1.2

theorem diagonalDistanceRank_lt_of_sub_lt {m : ℕ} {z w : BelowDiagPlace m} (h : (z.1.1 : ℕ) - z.1.2 < (w.1.1 : ℕ) - w.1.2) :
    diagonalDistanceRank z < diagonalDistanceRank w := by
  unfold diagonalDistanceRank
  have hl : (z.1.2 : ℕ) < m := z.1.2.2
  calc ((z.1.1 : ℕ) - z.1.2) * m + z.1.2 < ((z.1.1 : ℕ) - z.1.2) * m + m := by omega
    _ = ((z.1.1 : ℕ) - z.1.2 + 1) * m := by ring
    _ ≤ ((w.1.1 : ℕ) - w.1.2) * m := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem eq_and_eq_of_mul_add_eq_mul_add {m d1 d2 l1 l2 : ℕ} (h1 : l1 < m) (h2 : l2 < m) (h : d1 * m + l1 = d2 * m + l2) :
    d1 = d2 ∧ l1 = l2 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h1
  have e1 : l1 = l2 := by
    have := congrArg (· % m) h
    rwa [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2] at this
  subst e1
  exact ⟨Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h), rfl⟩

theorem diagonalDistanceRank_injective (m : ℕ) : Function.Injective (diagonalDistanceRank (m := m)) := by
  rintro ⟨⟨a, l⟩, hz⟩ ⟨⟨a', l'⟩, hw⟩ h
  have hz' : (l : ℕ) < a := hz
  have hw' : (l' : ℕ) < a' := hw
  obtain ⟨e1, e2⟩ : (a : ℕ) - l = (a' : ℕ) - l' ∧ (l : ℕ) = l' := eq_and_eq_of_mul_add_eq_mul_add l.2 l'.2 h
  show (⟨(a, l), hz⟩ : {z : Fin m × Fin m // z.2 < z.1}) = ⟨(a', l'), hw⟩
  have ea : a = a' := Fin.ext (by omega)
  have el : l = l' := Fin.ext e2
  subst ea el
  rfl

def BelowDiagPlace.ofLt {m : ℕ} (a l : Fin m) (h : l < a) : BelowDiagPlace m := ⟨(a, l), h⟩

instance instLinearOrderBelowDiagPlace (m : ℕ) : LinearOrder (BelowDiagPlace m) := LinearOrder.lift' diagonalDistanceRank (diagonalDistanceRank_injective m)

instance instFintypeBelowDiagPlace (m : ℕ) : Fintype (BelowDiagPlace m) :=
  inferInstanceAs (Fintype {z : Fin m × Fin m // z.2 < z.1})

noncomputable def numBelowDiag (m : ℕ) : ℕ := Fintype.card (BelowDiagPlace m)

noncomputable def belowDiagEquiv (m : ℕ) : Fin (numBelowDiag m) ≃o BelowDiagPlace m := Fintype.orderIsoFinOfCardEq (BelowDiagPlace m) rfl

theorem belowDiagEquiv_symm_lt_of_sub_lt {m : ℕ} {z w : BelowDiagPlace m} (h : (z.1.1 : ℕ) - z.1.2 < (w.1.1 : ℕ) - w.1.2) :
    (belowDiagEquiv m).symm z < (belowDiagEquiv m).symm w := by
  rw [OrderIso.lt_iff_lt]
  exact diagonalDistanceRank_lt_of_sub_lt h

section
variable {m : ℕ} {R : Type u} [CommRing R]

theorem isLowerUnitriangular_map {S : Type u} [CommRing S] (f : R → S) (f0 : f 0 = 0) (f1 : f 1 = 1)
    {M : Matrix (Fin m) (Fin m) R} (hM : IsLowerUnitriangular M) : IsLowerUnitriangular (M.map f) :=
  ⟨fun a => by rw [Matrix.map_apply, hM.1, f1], fun a l h => by rw [Matrix.map_apply, hM.2 a l h, f0]⟩

theorem isLowerUnitriangular_one : IsLowerUnitriangular (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨fun a => Matrix.one_apply_eq a, fun _ _ h => Matrix.one_apply_ne (ne_of_lt h)⟩

theorem isLowerUnitriangular_mul {A B : Matrix (Fin m) (Fin m) R} (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) : IsLowerUnitriangular (A * B) := by
  constructor
  · intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hA.1, hB.1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hB.2 k a h, mul_zero]
      · rw [hA.2 a k h, zero_mul]
    · simp
  · intro a l hal
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge a k with h | h
    · rw [hA.2 a k h, zero_mul]
    · rw [hB.2 k l (lt_of_le_of_lt h hal), mul_zero]

theorem mul_apply_eq_add_of_isLowerUnitriangular {A B : Matrix (Fin m) (Fin m) R} (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) {a l : Fin m}
    (hla : l < a) (h0 : ∀ k, l < k → k < a → A a k = 0) : (A * B) a l = A a l + B a l := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add l a (ne_of_lt hla)]
  · rw [hB.1, hA.1, mul_one, one_mul]
  · rintro k ⟨hkl, hka⟩
    rcases lt_or_gt_of_ne hkl with h | h
    · rw [hB.2 k l h, mul_zero]
    · rcases lt_or_gt_of_ne hka with h' | h'
      · rw [h0 k h h', zero_mul]
      · rw [hA.2 a k h', zero_mul]

theorem isLowerUnitriangular_inv_and_mul_inv {A : Matrix (Fin m) (Fin m) R} (hA : IsLowerUnitriangular A) : IsLowerUnitriangular A⁻¹ ∧ A * A⁻¹ = 1 := by
  have hlt : A.BlockTriangular OrderDual.toDual := fun i j h => hA.2 i j h
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hlt]
    simp [hA.1]
  have hu : IsUnit A.det := hdet ▸ isUnit_one
  have hmul := Matrix.mul_nonsing_inv A hu
  let _ := Matrix.invertibleOfIsUnitDet A hu
  have hN : A⁻¹.BlockTriangular OrderDual.toDual :=
    Matrix.blockTriangular_inv_of_blockTriangular hlt
  refine ⟨⟨fun a => ?_, fun a l h => hN h⟩, hmul⟩
  have := congrFun (congrFun hmul a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
  · rwa [hA.1, one_mul] at this
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hN h, mul_zero]
    · rw [hA.2 a k h, zero_mul]
  · simp

end

section
variable (κ : Type u) [Field κ] (m : ℕ)

noncomputable def genericUnitriangular : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (numBelowDiag m)) κ) := fun a l =>
  if h : l < a then X ((belowDiagEquiv m).symm (BelowDiagPlace.ofLt a l h)) else if a = l then 1 else 0

noncomputable def unitriangularCoord : Fin (numBelowDiag m) → MvPolynomial (Fin m × Fin m) κ := fun i => X ((belowDiagEquiv m) i).1

variable {κ m}

noncomputable def belowDiagCoords {R : Type u} (M : Matrix (Fin m) (Fin m) R) : Fin (numBelowDiag m) → R :=
  fun i => M ((belowDiagEquiv m) i).1.1 ((belowDiagEquiv m) i).1.2

theorem genericUnitriangular_eq_X_of_gt {a l : Fin m} (h : l < a) : genericUnitriangular κ m a l = X ((belowDiagEquiv m).symm (BelowDiagPlace.ofLt a l h)) :=
  dif_pos h

theorem genericUnitriangular_diag (a : Fin m) : genericUnitriangular κ m a a = 1 := by
  unfold genericUnitriangular; rw [dif_neg (lt_irrefl a), if_pos rfl]

theorem genericUnitriangular_eq_zero_of_lt {a l : Fin m} (h : a < l) : genericUnitriangular κ m a l = 0 := by
  unfold genericUnitriangular; rw [dif_neg (not_lt.mpr h.le), if_neg (ne_of_lt h)]

theorem genericUnitriangular_belowDiagEquiv (i : Fin (numBelowDiag m)) : genericUnitriangular κ m ((belowDiagEquiv m) i).1.1 ((belowDiagEquiv m) i).1.2 = X i := by
  rw [genericUnitriangular_eq_X_of_gt ((belowDiagEquiv m) i).2]
  have e : BelowDiagPlace.ofLt ((belowDiagEquiv m) i).1.1 ((belowDiagEquiv m) i).1.2 ((belowDiagEquiv m) i).2 = (belowDiagEquiv m) i := rfl
  rw [e, OrderIso.symm_apply_apply]

theorem isLowerUnitriangular_genericUnitriangular : IsLowerUnitriangular (genericUnitriangular κ m) := ⟨genericUnitriangular_diag, fun _ _ h => genericUnitriangular_eq_zero_of_lt h⟩

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem isLowerUnitriangular_genericUnitriangular_map_aeval (x : Fin (numBelowDiag m) → R) : IsLowerUnitriangular ((genericUnitriangular κ m).map (aeval x)) :=
  isLowerUnitriangular_map _ (map_zero _) (map_one _) isLowerUnitriangular_genericUnitriangular

theorem genericUnitriangular_map_aeval_belowDiagCoords {M : Matrix (Fin m) (Fin m) R} (hM : IsLowerUnitriangular M) :
    (genericUnitriangular κ m).map (aeval (belowDiagCoords M)) = M := by
  ext a l
  rw [Matrix.map_apply]
  rcases lt_trichotomy l a with h | h | h
  · rw [genericUnitriangular_eq_X_of_gt h, aeval_X]; unfold belowDiagCoords; rw [OrderIso.apply_symm_apply]; rfl
  · subst h; rw [genericUnitriangular_diag, map_one, hM.1]
  · rw [genericUnitriangular_eq_zero_of_lt h, map_zero, hM.2 a l h]

theorem belowDiagCoords_map_aeval (x : Fin (numBelowDiag m) → R) : belowDiagCoords ((genericUnitriangular κ m).map (aeval x)) = x :=
  funext fun i => by unfold belowDiagCoords; rw [Matrix.map_apply, genericUnitriangular_belowDiagEquiv, aeval_X]

theorem belowDiagCoords_map_aeval_mul_of_forall_lt_eq_zero (x : Fin (numBelowDiag m) → R) {B : Matrix (Fin m) (Fin m) R} (hB : IsLowerUnitriangular B) (j : Fin (numBelowDiag m))
    (h0 : ∀ j' < j, x j' = 0) : belowDiagCoords ((genericUnitriangular κ m).map (aeval x) * B) j = x j + belowDiagCoords B j := by
  unfold belowDiagCoords
  rw [mul_apply_eq_add_of_isLowerUnitriangular (isLowerUnitriangular_genericUnitriangular_map_aeval x) hB ((belowDiagEquiv m) j).2]
  · rw [Matrix.map_apply, genericUnitriangular_belowDiagEquiv, aeval_X]
  · intro k hlk hka
    rw [Matrix.map_apply, genericUnitriangular_eq_X_of_gt hka, aeval_X]
    apply h0
    have h1 := Fin.lt_def.mp hlk
    have h2 := Fin.lt_def.mp hka
    have : (belowDiagEquiv m).symm (BelowDiagPlace.ofLt ((belowDiagEquiv m) j).1.1 k hka) < (belowDiagEquiv m).symm ((belowDiagEquiv m) j) :=
      belowDiagEquiv_symm_lt_of_sub_lt (show (((belowDiagEquiv m) j).1.1 : ℕ) - (k : ℕ) < (((belowDiagEquiv m) j).1.1 : ℕ) - (((belowDiagEquiv m) j).1.2 : ℕ) by
        omega)
    rwa [OrderIso.symm_apply_apply] at this

end

section
variable (κ : Type u) [Field κ] (m : ℕ)

noncomputable def unitriangularTower : UnipotentCoordinateTower κ m (numBelowDiag m) where
  S := genericUnitriangular κ m
  ξ := unitriangularCoord κ m
  ut := isLowerUnitriangular_genericUnitriangular
  zero := by
    have e : (0 : Fin (numBelowDiag m) → κ) = belowDiagCoords (1 : Matrix (Fin m) (Fin m) κ) := funext fun i => by
      unfold belowDiagCoords; rw [Matrix.one_apply_ne (ne_of_gt ((belowDiagEquiv m) i).2)]; rfl
    rw [e]; exact genericUnitriangular_map_aeval_belowDiagCoords isLowerUnitriangular_one
  retr i := by
    unfold unitriangularCoord entries; rw [aeval_X]; exact genericUnitriangular_belowDiagEquiv i
  mul R _ _ x x' := by
    refine ⟨belowDiagCoords ((genericUnitriangular κ m).map (aeval x) * (genericUnitriangular κ m).map (aeval x')),
      (genericUnitriangular_map_aeval_belowDiagCoords (isLowerUnitriangular_mul (isLowerUnitriangular_genericUnitriangular_map_aeval x) (isLowerUnitriangular_genericUnitriangular_map_aeval x'))).symm,
      fun i hi => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [belowDiagCoords_map_aeval_mul_of_forall_lt_eq_zero x (isLowerUnitriangular_genericUnitriangular_map_aeval x') l (fun j' hj' => (hi j' (hj'.trans hl)).1), belowDiagCoords_map_aeval,
        (hi l hl).1, (hi l hl).2, add_zero]
    · rw [belowDiagCoords_map_aeval_mul_of_forall_lt_eq_zero x (isLowerUnitriangular_genericUnitriangular_map_aeval x') i (fun j' hj' => (hi j' hj').1), belowDiagCoords_map_aeval]
  inv R _ _ x := by
    obtain ⟨hN, hmul⟩ := isLowerUnitriangular_inv_and_mul_inv (isLowerUnitriangular_genericUnitriangular_map_aeval (κ := κ) x)
    refine ⟨belowDiagCoords ((genericUnitriangular κ m).map (aeval x))⁻¹, by rw [genericUnitriangular_map_aeval_belowDiagCoords hN]; exact hmul,
      fun i hi l hl => ?_⟩
    have := belowDiagCoords_map_aeval_mul_of_forall_lt_eq_zero (κ := κ) x hN l (fun j' hj' => hi j' (hj'.trans hl))
    rw [hmul, hi l hl, zero_add] at this
    rw [← this]; unfold belowDiagCoords; exact Matrix.one_apply_ne (ne_of_gt ((belowDiagEquiv m) l).2)

theorem unitriangularTower_points (R : Type u) [CommRing R] [Algebra κ R] :
    (unitriangularTower κ m).points R = {g | IsLowerUnitriangular g} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩; exact isLowerUnitriangular_genericUnitriangular_map_aeval x
  · intro hg; exact ⟨belowDiagCoords g, genericUnitriangular_map_aeval_belowDiagCoords hg⟩

end

end Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

end GenericUnitriangular

section ZeroPrefixSubstitution

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

section
variable {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]

theorem aeval_entries_matrix_map_aeval_coord (x : Fin n → R) (i : Fin n) : aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have e : entries (T.S.map (aeval x)) = fun z => aeval x (entries T.S z) := rfl
  rw [e, ← comp_aeval_apply, T.retr, aeval_X]

theorem eq_of_matrix_map_aeval_eq {x x' : Fin n → R} (h : T.S.map (aeval x) = T.S.map (aeval x')) : x = x' :=
  funext fun i => by rw [← aeval_entries_matrix_map_aeval_coord T x i, ← aeval_entries_matrix_map_aeval_coord T x' i, h]

theorem matrix_map_aeval_zero : T.S.map (aeval (0 : Fin n → R)) = 1 := by
  ext a l
  rw [Matrix.map_apply]
  have h := congrFun (congrFun T.zero a) l
  rw [Matrix.map_apply] at h
  have e : aeval (0 : Fin n → R) (T.S a l) = Algebra.ofId κ R (aeval (0 : Fin n → κ) (T.S a l)) := by
    have h0 : (fun i => Algebra.ofId κ R ((0 : Fin n → κ) i)) = (0 : Fin n → R) := by
      funext i; simp
    rw [comp_aeval_apply, h0]
  rw [e, h]
  by_cases hal : a = l
  · subst hal; simp
  · simp [Matrix.one_apply_ne hal]

end

section
variable {κ : Type u} [Field κ] {m r e : ℕ} (T : UnipotentCoordinateTower κ m (r + e))

def prependZeros {R : Type u} [Zero R] (x : Fin e → R) : Fin (r + e) → R := Fin.append (fun _ : Fin r => 0) x

theorem prependZeros_apply_of_lt {R : Type u} [Zero R] (x : Fin e → R) (l : Fin (r + e)) (h : (l : ℕ) < r) :
    prependZeros (r := r) x l = 0 := by
  have : l = Fin.castAdd e ⟨l, h⟩ := Fin.ext rfl
  rw [this, prependZeros, Fin.append_left]

theorem prependZeros_natAdd {R : Type u} [Zero R] (x : Fin e → R) (j : Fin e) :
    prependZeros (r := r) x (Fin.natAdd r j) = x j := by
  rw [prependZeros, Fin.append_right]

theorem prependZeros_zero {R : Type u} [Zero R] : prependZeros (r := r) (0 : Fin e → R) = 0 := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [prependZeros, Fin.append_left]; rfl
  · rw [prependZeros_natAdd]; rfl

theorem prependZeros_eq_zero_of_lt_natAdd {R : Type u} [Zero R] (x : Fin e → R) (j : Fin e) (h : ∀ l < j, x l = 0) :
    ∀ l < Fin.natAdd r j, prependZeros (r := r) x l = 0 := by
  intro l hl
  by_cases hr : (l : ℕ) < r
  · exact prependZeros_apply_of_lt x l hr
  · have hl' := Fin.lt_def.mp hl
    simp only [Fin.val_natAdd] at hl'
    have hle : (l : ℕ) - r < e := by have := l.2; omega
    have e1 : l = Fin.natAdd r ⟨(l : ℕ) - r, hle⟩ := Fin.ext (by simp; omega)
    rw [e1, prependZeros_natAdd]
    exact h _ (Fin.lt_def.mpr (by simp; omega))

theorem eq_prependZeros_of_forall_lt_eq_zero {R : Type u} [Zero R] (x : Fin (r + e) → R) (h : ∀ l : Fin (r + e), (l : ℕ) < r → x l = 0) :
    x = prependZeros (fun j => x (Fin.natAdd r j)) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [prependZeros, Fin.append_left]; exact h _ l.2
  · rw [prependZeros_natAdd]

noncomputable def zeroPrefixSubstitution : Fin (r + e) → MvPolynomial (Fin e) κ := prependZeros X

theorem map_aeval_zeroPrefixSubstitution {R : Type u} [CommRing R] [Algebra κ R] (x : Fin e → R) :
    (T.S.map (aeval (zeroPrefixSubstitution (κ := κ) (r := r)))).map (aeval x) = T.S.map (aeval (prependZeros x)) := by
  ext a l
  simp only [Matrix.map_apply]
  have h : (fun i => aeval x (zeroPrefixSubstitution (κ := κ) (r := r) i)) = prependZeros x := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [zeroPrefixSubstitution, prependZeros, prependZeros, Fin.append_left, Fin.append_left, map_zero]
    · rw [zeroPrefixSubstitution, prependZeros_natAdd, prependZeros_natAdd, aeval_X]
  rw [comp_aeval_apply, h]

end

section
variable {κ : Type u} [Field κ] {m r e : ℕ} (T : UnipotentCoordinateTower κ m (r + e))

theorem eq_zero_of_lt_of_matrix_map_aeval_eq_one {R : Type u} [CommRing R] [Algebra κ R] (Q : Fin (r + e) → Prop) (x3 : Fin (r + e) → R)
    (hQ : ∀ l : Fin (r + e), (l : ℕ) < r → Q l)
    (h0 : (∀ i, Q i) → T.S.map (aeval x3) = 1)
    (hfil : ∀ i : Fin (r + e), (∀ l, l < i → Q l) → ∀ l, l < i → x3 l = 0) :
    ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
  intro l hl
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    have h1 := h0 (fun i => hQ i i.2)
    rw [← matrix_map_aeval_zero T] at h1
    rw [eq_of_matrix_map_aeval_eq T h1]; rfl
  · refine hfil (Fin.natAdd r ⟨0, he⟩) (fun l' hl' => hQ l' ?_) l (Fin.lt_def.mpr (by simp; omega))
    have := Fin.lt_def.mp hl'
    simp at this; omega

noncomputable def restrictZeroPrefix : UnipotentCoordinateTower κ m e where
  S := T.S.map (aeval (zeroPrefixSubstitution (κ := κ) (r := r)))
  ξ j := T.ξ (Fin.natAdd r j)
  ut := isLowerUnitriangular_map _ (map_zero _) (map_one _) T.ut
  zero := by rw [map_aeval_zeroPrefixSubstitution, prependZeros_zero]; exact T.zero
  retr j := by rw [aeval_entries_matrix_map_aeval_coord T zeroPrefixSubstitution (Fin.natAdd r j), zeroPrefixSubstitution, prependZeros_natAdd]
  mul R _ _ x x' := by
    obtain ⟨x3, hx3, hfil⟩ := T.mul R (prependZeros x) (prependZeros x')
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
      refine eq_zero_of_lt_of_matrix_map_aeval_eq_one T (fun l => prependZeros x l = 0 ∧ prependZeros x' l = 0) x3
        (fun l hl => ⟨prependZeros_apply_of_lt x l hl, prependZeros_apply_of_lt x' l hl⟩) (fun h => ?_) (fun i hi => (hfil i hi).1)
      have e1 : prependZeros (r := r) x = 0 := funext fun i => (h i).1
      have e2 : prependZeros (r := r) x' = 0 := funext fun i => (h i).2
      rw [← hx3, e1, e2, matrix_map_aeval_zero, one_mul]
    have hx3e := eq_prependZeros_of_forall_lt_eq_zero x3 hlow
    have hfil' : ∀ j : Fin e, (∀ l, l < j → x l = 0 ∧ x' l = 0) →
        (∀ l, l < Fin.natAdd r j → x3 l = 0) ∧ x3 (Fin.natAdd r j) = prependZeros x (Fin.natAdd r j) + prependZeros x' (Fin.natAdd r j) :=
      fun j hj => hfil _ (fun l' hl' => ⟨prependZeros_eq_zero_of_lt_natAdd x j (fun l hl => (hj l hl).1) l' hl',
        prependZeros_eq_zero_of_lt_natAdd x' j (fun l hl => (hj l hl).2) l' hl'⟩)
    refine ⟨fun j => x3 (Fin.natAdd r j), ?_, fun j hj => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [map_aeval_zeroPrefixSubstitution, map_aeval_zeroPrefixSubstitution, map_aeval_zeroPrefixSubstitution, hx3, ← hx3e]
    · exact (hfil' j hj).1 _ (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hl]))
    · simp only
      rw [(hfil' j hj).2, prependZeros_natAdd, prependZeros_natAdd]
  inv R _ _ x := by
    obtain ⟨x3, hx3, hfil⟩ := T.inv R (prependZeros x)
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
      refine eq_zero_of_lt_of_matrix_map_aeval_eq_one T (fun l => prependZeros x l = 0) x3 (fun l hl => prependZeros_apply_of_lt x l hl) (fun h => ?_) hfil
      have e1 : prependZeros (r := r) x = 0 := funext fun i => h i
      rw [e1, matrix_map_aeval_zero, one_mul] at hx3
      exact hx3
    have hx3e := eq_prependZeros_of_forall_lt_eq_zero x3 hlow
    refine ⟨fun j => x3 (Fin.natAdd r j), ?_, fun j hj l hl => ?_⟩
    · rw [map_aeval_zeroPrefixSubstitution, map_aeval_zeroPrefixSubstitution, ← hx3e]; exact hx3
    · exact hfil _ (prependZeros_eq_zero_of_lt_natAdd x j hj) _ (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hl]))

theorem restrictZeroPrefix_points (R : Type u) [CommRing R] [Algebra κ R] :
    (restrictZeroPrefix T).points R = {g ∈ T.points R | ∀ l, aeval (entries g) (T.ξ (Fin.castAdd e l)) = 0} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    have hS : (restrictZeroPrefix T).S.map (aeval x) = T.S.map (aeval (prependZeros x)) := map_aeval_zeroPrefixSubstitution T x
    refine ⟨⟨prependZeros x, hS.symm⟩, fun l => ?_⟩
    beta_reduce
    rw [hS, aeval_entries_matrix_map_aeval_coord, prependZeros, Fin.append_left]
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x l = 0 := fun l hl => by
      have := hx ⟨l, hl⟩
      beta_reduce at this
      rwa [aeval_entries_matrix_map_aeval_coord, show Fin.castAdd e ⟨(l : ℕ), hl⟩ = l from Fin.ext rfl] at this
    refine ⟨fun j => x (Fin.natAdd r j), ?_⟩
    have hS : (restrictZeroPrefix T).S.map (aeval (fun j => x (Fin.natAdd r j))) =
        T.S.map (aeval (prependZeros (fun j => x (Fin.natAdd r j)))) := map_aeval_zeroPrefixSubstitution T _
    beta_reduce
    rw [hS, ← eq_prependZeros_of_forall_lt_eq_zero x hlow]

end

end Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

end ZeroPrefixSubstitution

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

universe u

namespace Desingularization.LogResolution.AdditivePolynomials

theorem unipotentCoordinateTower_properties : UnipotentTowerIntegralBasisProperties.{u} :=
  ⟨fun m => ⟨revLex m, isVariableOrderMonotone_revLex m⟩,
   fun κ _ m => ⟨numBelowDiag m, unitriangularTower κ m, fun R _ _ => unitriangularTower_points κ m R⟩,
   fun _ _ _ _ _ T => ⟨restrictZeroPrefix T, fun R _ _ => restrictZeroPrefix_points T R⟩,
   fun _ _ hmo _ _ O V g hg hgO h => hasIntegralMonicTriangularBasis_map_linearSubst hmo O V g hg hgO h,
   fun _ mo _ _ _ _ φ O J hJ hφ => hasIntegralMonicTriangularBasis_spanMap φ mo O J hJ hφ⟩

end Desingularization.LogResolution.AdditivePolynomials
