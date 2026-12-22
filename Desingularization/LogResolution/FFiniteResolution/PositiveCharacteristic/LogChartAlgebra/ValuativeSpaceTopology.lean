module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNormSeparation

@[expose] public section

section BoundedNonarchimedeanAbsValue

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}

structure IsBoundedNonarchimedeanAbsValue (v : A → ℝ) : Prop where
  one : v 1 = 1
  zero : v 0 = 0
  mul : ∀ a b, v (a * b) = v a * v b
  add : ∀ a b, v (a + b) ≤ max (v a) (v b)
  nonneg : ∀ a, 0 ≤ v a
  le_one : ∀ a, v a ≤ 1

variable {v : A → ℝ}

def ker (hv : IsBoundedNonarchimedeanAbsValue v) : Ideal A where
  carrier := {a | v a = 0}
  zero_mem' := hv.zero
  add_mem' := by
    intro a b ha hb
    have := hv.add a b
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [ha, hb, max_self] at this
    exact le_antisymm this (hv.nonneg _)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [hv.mul, ha, mul_zero]

theorem mem_ker (hv : IsBoundedNonarchimedeanAbsValue v) {a : A} : a ∈ ker hv ↔ v a = 0 := Iff.rfl

theorem ker_isPrime (hv : IsBoundedNonarchimedeanAbsValue v) : (ker hv).IsPrime := by
  refine ⟨?_, fun {a b} h => ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_ker, hv.one]; exact one_ne_zero
  · rw [mem_ker, hv.mul] at h; exact mul_eq_zero.1 h

theorem coe_ne_zero_of_ne_zero (hv : IsBoundedNonarchimedeanAbsValue v) {b : A} (hb : v b ≠ 0) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact hv.zero)

noncomputable def extendToFractionField (v : A → ℝ) (x : K) : ℝ := by
  classical
  exact if h : ∃ a b : A, v b ≠ 0 ∧ x = a / b then v h.choose / v h.choose_spec.choose else 0

theorem extendToFractionField_div (hv : IsBoundedNonarchimedeanAbsValue v) (a b : A) (hb : v b ≠ 0) : extendToFractionField v ((a : K) / b) = v a / v b := by
  have h : ∃ a' b' : A, v b' ≠ 0 ∧ (a : K) / b = a' / b' := ⟨a, b, hb, rfl⟩
  unfold extendToFractionField
  rw [dif_pos h]
  obtain ⟨hb', e⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff (coe_ne_zero_of_ne_zero hv hb) (coe_ne_zero_of_ne_zero hv hb')] at e
  have e' : a * h.choose_spec.choose = h.choose * b := Subtype.ext (by push_cast; exact e)
  have e'' := congrArg v e'
  rw [hv.mul, hv.mul] at e''
  rw [div_eq_div_iff hb' hb]
  linarith

theorem extendToFractionField_coe (hv : IsBoundedNonarchimedeanAbsValue v) (a : A) : extendToFractionField v a = v a := by
  have := extendToFractionField_div hv a 1 (by rw [hv.one]; exact one_ne_zero)
  simpa [hv.one] using this

theorem extendToFractionField_one (hv : IsBoundedNonarchimedeanAbsValue v) : extendToFractionField v 1 = 1 := by
  have := extendToFractionField_coe hv 1
  simpa [hv.one] using this

theorem mem_localizationAt_ker_iff (hv : IsBoundedNonarchimedeanAbsValue v) {x : K} : x ∈ localizationAt A (ker hv) ↔ ∃ a b : A, v b ≠ 0 ∧ x = a / b :=
  mem_localizationAt (ker_isPrime hv)

theorem extendToFractionField_nonneg (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) : 0 ≤ extendToFractionField v x := by
  unfold extendToFractionField; split_ifs
  · exact div_nonneg (hv.nonneg _) (hv.nonneg _)
  · exact le_rfl

theorem extendToFractionField_eq_zero_iff (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) (hx : x ∈ localizationAt A (ker hv)) :
    extendToFractionField v x = 0 ↔ ¬ IsUnitIn (localizationAt A (ker hv)) x := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  rw [extendToFractionField_div hv a b hb, div_eq_zero_iff]
  constructor
  · rintro (h | h) hu
    · obtain ⟨-, hne, hinv⟩ := hu
      obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_ker_iff hv).1 hinv
      have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
      have e1 : (1 : K) = ((a * c : A) : K) / ((b * d : A) : K) := by
        push_cast; rw [← div_mul_div_comm, ← e, mul_inv_cancel₀ hne]
      have := extendToFractionField_div hv (a * c) (b * d) hbd
      rw [← e1, hv.mul, h, zero_mul, zero_div, extendToFractionField_one hv] at this
      exact one_ne_zero this
    · exact hb h
  · intro hn; left; by_contra ha; apply hn
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_ne_zero hv ha) (coe_ne_zero_of_ne_zero hv hb), ?_⟩
    rw [inv_div]; exact (mem_localizationAt_ker_iff hv).2 ⟨b, a, ha, rfl⟩

theorem extendToFractionField_mul (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) (hx : x ∈ localizationAt A (ker hv)) (y : K) (hy : y ∈ localizationAt A (ker hv)) :
    extendToFractionField v (x * y) = extendToFractionField v x * extendToFractionField v y := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b * ((c : K) / d) = ((a * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_mul_div_comm]
  rw [e, extendToFractionField_div hv _ _ hbd, extendToFractionField_div hv _ _ hb, extendToFractionField_div hv _ _ hd, hv.mul, hv.mul, div_mul_div_comm]

theorem extendToFractionField_add_le (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) (hx : x ∈ localizationAt A (ker hv)) (y : K) (hy : y ∈ localizationAt A (ker hv)) :
    extendToFractionField v (x + y) ≤ max (extendToFractionField v x) (extendToFractionField v y) := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b + (c : K) / d = ((a * d + b * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_ne_zero hv hb) (coe_ne_zero_of_ne_zero hv hd)]
  have hpos : 0 < v b * v d :=
    mul_pos ((hv.nonneg b).lt_of_ne' hb) ((hv.nonneg d).lt_of_ne' hd)
  rw [e, extendToFractionField_div hv _ _ hbd, extendToFractionField_div hv _ _ hb, extendToFractionField_div hv _ _ hd, hv.mul b d, div_le_iff₀ hpos]
  calc v (a * d + b * c) ≤ max (v (a * d)) (v (b * c)) := hv.add _ _
    _ = max (v a / v b) (v c / v d) * (v b * v d) := by
      rw [hv.mul, hv.mul, max_mul_of_nonneg _ _ hpos.le]
      congr 1 <;> field_simp

noncomputable def toPoint (hv : IsBoundedNonarchimedeanAbsValue v) : SeminormPoint k K where
  R := localizationAt A (ker hv)
  v := extendToFractionField v
  junk := fun x hx => by
    unfold extendToFractionField; rw [dif_neg]; exact fun h => hx ((mem_localizationAt_ker_iff hv).2 h)
  nonneg := extendToFractionField_nonneg hv
  one := extendToFractionField_one hv
  mul := extendToFractionField_mul hv
  add := extendToFractionField_add_le hv
  triv := fun c => by
    calc extendToFractionField v (algebraMap k K c) = v ⟨_, A.algebraMap_mem c⟩ := extendToFractionField_coe hv ⟨_, A.algebraMap_mem c⟩
      _ ≤ 1 := hv.le_one _
  supp := extendToFractionField_eq_zero_iff hv

theorem toPoint_toFun_coe (hv : IsBoundedNonarchimedeanAbsValue v) (a : A) : (toPoint hv).v a = v a := extendToFractionField_coe hv a
theorem toPoint_support_mem_spec (hv : IsBoundedNonarchimedeanAbsValue v) : (toPoint hv).R ∈ spec A := ⟨ker hv, ker_isPrime hv, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube

end BoundedNonarchimedeanAbsValue

section NormalizedSeminormsCompact

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}

noncomputable def extendByZero (v : A → ℝ) (t : K) : ℝ := by
  classical
  exact if h : t ∈ A then v ⟨t, h⟩ else 0

theorem extendByZero_of_mem (v : A → ℝ) {t : K} (ht : t ∈ A) : extendByZero v t = v ⟨t, ht⟩ := by
  unfold extendByZero; rw [dif_pos ht]

theorem continuous_extendByZero (t : K) : Continuous fun v : A → ℝ => extendByZero v t := by
  unfold extendByZero; split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem isClosed_setOf_isBoundedNonarchimedeanAbsValue : IsClosed {v : A → ℝ | IsBoundedNonarchimedeanAbsValue v} := by
  have e : {v : A → ℝ | IsBoundedNonarchimedeanAbsValue v} = {v | v 1 = 1} ∩ {v | v 0 = 0} ∩ (⋂ a, ⋂ b, {v | v (a * b) = v a * v b}) ∩
      (⋂ a, ⋂ b, {v | v (a + b) ≤ max (v a) (v b)}) ∩ (⋂ a, {v | 0 ≤ v a}) ∩ (⋂ a, {v | v a ≤ 1}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  have c1 : IsClosed {v : A → ℝ | v 1 = 1} := isClosed_eq (continuous_apply (1 : A)) continuous_const
  have c2 : IsClosed {v : A → ℝ | v 0 = 0} := isClosed_eq (continuous_apply (0 : A)) continuous_const
  have c3 : IsClosed (⋂ a : A, ⋂ b : A, {v : A → ℝ | v (a * b) = v a * v b}) :=
    isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))
  have c4 : IsClosed (⋂ a : A, ⋂ b : A, {v : A → ℝ | v (a + b) ≤ max (v a) (v b)}) :=
    isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le (continuous_apply (a + b)) ((continuous_apply a).max (continuous_apply b))
  have c5 : IsClosed (⋂ a : A, {v : A → ℝ | 0 ≤ v a}) :=
    isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have c6 : IsClosed (⋂ a : A, {v : A → ℝ | v a ≤ 1}) :=
    isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const
  rw [e]
  exact ((((c1.inter c2).inter c3).inter c4).inter c5).inter c6

def normalizedSeminorms (A : Subalgebra k K) (S : Set K) : Set (A → ℝ) :=
  {v | IsBoundedNonarchimedeanAbsValue v ∧ (∀ s ∈ S, extendByZero v s ≤ Real.exp (-1)) ∧ ∃ s ∈ S, extendByZero v s = Real.exp (-1)}

theorem isCompact_normalizedSeminorms {S : Set K} (hS : S.Finite) : IsCompact (normalizedSeminorms A S) := by
  have e : normalizedSeminorms A S = {v : A → ℝ | IsBoundedNonarchimedeanAbsValue v} ∩ (⋂ s ∈ S, {v | extendByZero v s ≤ Real.exp (-1)}) ∩
      (⋃ s ∈ S, {v | extendByZero v s = Real.exp (-1)}) := by
    ext v
    simp only [normalizedSeminorms, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hc : IsClosed (normalizedSeminorms A S) := by
    rw [e]
    exact (isClosed_setOf_isBoundedNonarchimedeanAbsValue.inter (isClosed_biInter fun s _ => isClosed_le (continuous_extendByZero s) continuous_const)).inter
      (hS.isClosed_biUnion fun s _ => isClosed_eq (continuous_extendByZero s) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro v hv a _
  exact ⟨hv.1.nonneg a, hv.1.le_one a⟩

theorem toPoint_toFun_eq_extendByZero {v : A → ℝ} (hv : IsBoundedNonarchimedeanAbsValue v) {t : K} (ht : t ∈ A) : (toPoint hv).v t = extendByZero v t := by
  rw [extendByZero_of_mem v ht]; exact toPoint_toFun_coe hv ⟨t, ht⟩

theorem exists_mem_spec_toPoint_hasCenter (hp : ValuativePointProperties k) {v : A → ℝ} (hv : IsBoundedNonarchimedeanAbsValue v) : ∃ R ∈ spec A, (toPoint hv).HasCenterOn R :=
  hp.cen_ex (le_localizationAt A _) fun f hf => by rw [toPoint_toFun_eq_extendByZero hv hf, extendByZero_of_mem v hf]; exact hv.le_one _

theorem idealNorm_eq_max_toFun_of_spanIn_eq (hp : ValuativePointProperties k) {X W : BirationalSpace k K} {J : IdealSheaf k K} (hXv : IsNormalSeparatedVariety X) (hWv : IsNormalSeparatedVariety W)
    (hOver : LiesOver W X) (hJ : IsCoherentIdeal X J) (hAW : spec A ⊆ W) {T : Set K} (hT : T.Finite) (hTA : T ⊆ A)
    (hTne : T.Nonempty) (hTe : ∀ R ∈ spec A, pullback X J R = spanIn R T) {u : SeminormPoint k K} {R'}
    (hR' : R' ∈ spec A) (cu : u.HasCenterOn R') :
    (∃ g ∈ T, idealNorm X J u = u.v g) ∧ ∀ t ∈ T, u.v t ≤ idealNorm X J u := by
  rw [← hp.norm_pull hXv hWv hOver hJ ⟨R', hAW hR', cu⟩]
  obtain ⟨h1, h2⟩ := hp.norm (J := pullback X J) hWv (hAW hR') cu hT hTne (hTA.trans (le_of_mem_spec hR'))
    (hTe R' hR')
  exact ⟨h1, fun t ht => h2 t (by rw [hTe R' hR']; exact Submodule.subset_span ht)⟩

theorem exists_finite_spanIn_eq_pullback (hv : VarietyProperties k) (hi : IdealSheafProperties k) {X W : BirationalSpace k K} {J : IdealSheaf k K} (hXv : IsNormalSeparatedVariety X)
    (hWv : IsNormalSeparatedVariety W) (hOver : LiesOver W X) (hJ : IsCoherentIdeal X J) (hA : IsAffineChart A) (hAW : spec A ⊆ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ T.Nonempty ∧ ∀ R ∈ spec A, pullback X J R = spanIn R T := by
  have hWW : IsOpenIn W W := ⟨subset_rfl, fun R hR => hv.pt hWv hR⟩
  obtain ⟨T, hT, hTA, ⟨f, hf, -⟩, hTe⟩ := (hi.pull_idl hXv hWW hOver hJ).1 A hA hAW
  exact ⟨T, hT, hTA, ⟨f, hf⟩, hTe⟩

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (hu : IsUnitIn R s) :
    (1 : K) ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hs)
  rw [Subalgebra.smul_def] at this
  show (1 : K) ∈ Submodule.span R S
  convert this using 1
  exact (inv_mul_cancel₀ hu.2.1).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube

end NormalizedSeminormsCompact

section ChartTubeCompactness

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
universe u
variable (k : Type u) [Field k]

theorem isCompactOnChartTubes_of_modelProperties (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) : IsCompactOnChartTubes k := by
  intro K _ _ j F W A hM hA hAW
  obtain ⟨hWv, -, hMod, -, htube, hZ⟩ := hm.var hM
  have hOver : LiesOver W F.X := hMod.1
  obtain ⟨S, hS, hSA, hSne, hSe⟩ := exists_finite_spanIn_eq_pullback hv hi F.var hWv hOver F.idl hA hAW
  have : CompactSpace (normalizedSeminorms A S) := isCompact_iff_compactSpace.1 (isCompact_normalizedSeminorms hS)
  let Φ : normalizedSeminorms A S → SeminormPoint k K := fun v => toPoint v.2.1
  have hcont : @Continuous (normalizedSeminorms A S) (SeminormPoint k K) _ F.normTopology Φ := by
    refine continuous_iInf_rng.2 fun J => continuous_induced_rng.2 ?_
    obtain ⟨T, hT, hTA, hTne, hTe⟩ := exists_finite_spanIn_eq_pullback hv hi F.var hWv hOver J.2.1 hA hAW
    have hne : hT.toFinset.Nonempty := by simpa using hTne
    have key : ∀ v : normalizedSeminorms A S, idealNorm F.X J.1 (Φ v) = hT.toFinset.sup' hne (fun t => extendByZero v.1 t) := by
      intro v
      obtain ⟨R', hR', cR'⟩ := exists_mem_spec_toPoint_hasCenter hp v.2.1
      obtain ⟨⟨g, hg, e⟩, hle⟩ := idealNorm_eq_max_toFun_of_spanIn_eq hp F.var hWv hOver J.2.1 hAW hT hTA hTne hTe hR' cR'
      apply le_antisymm
      · rw [e, toPoint_toFun_eq_extendByZero v.2.1 (hTA hg)]
        exact Finset.le_sup' (fun t => extendByZero v.1 t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => ?_
        have ht' := hT.mem_toFinset.1 ht
        rw [← toPoint_toFun_eq_extendByZero v.2.1 (hTA ht')]
        exact hle t ht'
    have e : (idealNorm F.X J.1 ∘ Φ) = fun v : normalizedSeminorms A S => hT.toFinset.sup' hne (fun t => extendByZero v.1 t) :=
      funext key
    rw [e]
    exact Continuous.finset_sup'_apply (f := fun t (v : normalizedSeminorms A S) => extendByZero v.1 t) hne
      fun t _ => (continuous_extendByZero t).comp continuous_subtype_val
  have hrange : Set.range Φ = F.normalizedTube ∩ F.tube (spec A) := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hg, hle, s, hs, hse⟩ := v.2
      have hRA : (Φ v).R ∈ spec A := toPoint_support_mem_spec _
      obtain ⟨R', hR', cR'⟩ := exists_mem_spec_toPoint_hasCenter hp v.2.1
      have hb : v.1 ⟨s, hSA hs⟩ ≠ 0 := by
        rw [← extendByZero_of_mem v.1 (hSA hs), hse]
        exact (Real.exp_pos _).ne'
      have h1 : (1 : K) ∈ pullback F.X F.π (Φ v).R := by
        rw [hSe _ hRA]
        exact one_mem_spanIn_of_isUnitIn hs (isUnitIn_localizationAt (p := ker v.2.1) (b := ⟨s, hSA hs⟩) hb)
      have hX := (hZ _).1 ⟨hAW hRA, h1⟩
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := idealNorm_eq_max_toFun_of_spanIn_eq hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      refine ⟨⟨?_, ?_⟩, hX.1, hX.2, R', hR', cR'⟩
      · rw [← htube]
        exact ⟨hX.1, hX.2, R', hAW hR', cR'⟩
      · apply le_antisymm
        · rw [e, toPoint_toFun_eq_extendByZero v.2.1 (hSA hg')]
          exact hle g hg'
        · have := hle' s hs
          rwa [toPoint_toFun_eq_extendByZero v.2.1 (hSA hs), hse] at this
    · rintro ⟨hL, hRX, h1, R', hR', cR'⟩
      have hAR : A ≤ u.R := (le_of_mem_spec hR').trans cR'.1
      have hg : IsBoundedNonarchimedeanAbsValue (fun a : A => u.v a) :=
        { one := by simpa using u.one
          zero := by simpa using toFun_zero cR'
          mul := fun a b => by simpa using u.mul a (hAR a.2) b (hAR b.2)
          add := fun a b => by simpa using u.add a (hAR a.2) b (hAR b.2)
          nonneg := fun a => u.nonneg _
          le_one := fun a => (cR'.2 a ((le_of_mem_spec hR') a.2)).1 }
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := idealNorm_eq_max_toFun_of_spanIn_eq hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      have hn : idealNorm F.X F.π u = Real.exp (-1) := hL.2
      have hvM : (fun a : A => u.v a) ∈ normalizedSeminorms A S :=
        ⟨hg, fun s hs => by rw [extendByZero_of_mem _ (hSA hs), ← hn]; exact hle' s hs,
          g, hg', by rw [extendByZero_of_mem _ (hSA hg'), ← hn, e]⟩
      refine ⟨⟨_, hvM⟩, ?_⟩
      apply hp.ext (A := A) (toPoint_support_mem_spec _) (hv.chart_mem hWv hAW ((hZ _).2 ⟨hRX, h1⟩).1 hAR)
      intro f hf
      exact toPoint_toFun_coe hg ⟨f, hf⟩
  rw [← hrange]
  exact @isCompact_range _ _ _ F.normTopology _ _ hcont
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end ChartTubeCompactness

section CompactParametrization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_compact_parametrization_normalizedTube_inter_tube (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K}
    {A : Subalgebra k K} (hM : F.IsNormalizedBlowup W) (hA : IsAffineChart A) (hAW : spec A ⊆ W) :
    ∃ S : Set K, IsCompact (normalizedSeminorms A S) ∧
      @Continuous (normalizedSeminorms A S) (SeminormPoint k K) _ F.normTopology (fun v => toPoint v.2.1) ∧
      Set.range (fun v : normalizedSeminorms A S => toPoint v.2.1) = F.normalizedTube ∩ F.tube (spec A) := by
  obtain ⟨hWv, -, hMod, -, htube, hZ⟩ := hm.var hM
  have hOver : LiesOver W F.X := hMod.1
  obtain ⟨S, hS, hSA, hSne, hSe⟩ := exists_finite_spanIn_eq_pullback hv hi F.var hWv hOver F.idl hA hAW
  let Φ : normalizedSeminorms A S → SeminormPoint k K := fun v => toPoint v.2.1
  have hcont : @Continuous (normalizedSeminorms A S) (SeminormPoint k K) _ F.normTopology Φ := by
    refine continuous_iInf_rng.2 fun J => continuous_induced_rng.2 ?_
    obtain ⟨T, hT, hTA, hTne, hTe⟩ := exists_finite_spanIn_eq_pullback hv hi F.var hWv hOver J.2.1 hA hAW
    have hne : hT.toFinset.Nonempty := by simpa using hTne
    have key : ∀ v : normalizedSeminorms A S, idealNorm F.X J.1 (Φ v) = hT.toFinset.sup' hne (fun t => extendByZero v.1 t) := by
      intro v
      obtain ⟨R', hR', cR'⟩ := exists_mem_spec_toPoint_hasCenter hp v.2.1
      obtain ⟨⟨g, hg, e⟩, hle⟩ := idealNorm_eq_max_toFun_of_spanIn_eq hp F.var hWv hOver J.2.1 hAW hT hTA hTne hTe hR' cR'
      apply le_antisymm
      · rw [e, toPoint_toFun_eq_extendByZero v.2.1 (hTA hg)]
        exact Finset.le_sup' (fun t => extendByZero v.1 t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => ?_
        have ht' := hT.mem_toFinset.1 ht
        rw [← toPoint_toFun_eq_extendByZero v.2.1 (hTA ht')]
        exact hle t ht'
    have e : (idealNorm F.X J.1 ∘ Φ) = fun v : normalizedSeminorms A S => hT.toFinset.sup' hne (fun t => extendByZero v.1 t) := funext key
    rw [e]
    exact Continuous.finset_sup'_apply (f := fun t (v : normalizedSeminorms A S) => extendByZero v.1 t) hne
      fun t _ => (continuous_extendByZero t).comp continuous_subtype_val
  have hrange : Set.range Φ = F.normalizedTube ∩ F.tube (spec A) := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hg, hle, s, hs, hse⟩ := v.2
      have hRA : (Φ v).R ∈ spec A := toPoint_support_mem_spec _
      obtain ⟨R', hR', cR'⟩ := exists_mem_spec_toPoint_hasCenter hp v.2.1
      have hb : v.1 ⟨s, hSA hs⟩ ≠ 0 := by
        rw [← extendByZero_of_mem v.1 (hSA hs), hse]; exact (Real.exp_pos _).ne'
      have h1 : (1 : K) ∈ pullback F.X F.π (Φ v).R := by
        rw [hSe _ hRA]
        exact one_mem_spanIn_of_isUnitIn hs (isUnitIn_localizationAt (p := ker v.2.1) (b := ⟨s, hSA hs⟩) hb)
      have hX := (hZ _).1 ⟨hAW hRA, h1⟩
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := idealNorm_eq_max_toFun_of_spanIn_eq hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      refine ⟨⟨?_, ?_⟩, hX.1, hX.2, R', hR', cR'⟩
      · rw [← htube]; exact ⟨hX.1, hX.2, R', hAW hR', cR'⟩
      · apply le_antisymm
        · rw [e, toPoint_toFun_eq_extendByZero v.2.1 (hSA hg')]; exact hle g hg'
        · have := hle' s hs
          rwa [toPoint_toFun_eq_extendByZero v.2.1 (hSA hs), hse] at this
    · rintro ⟨hL, hRX, h1, R', hR', cR'⟩
      have hAR : A ≤ u.R := (le_of_mem_spec hR').trans cR'.1
      have hg : IdealNormsSeparateTube.IsBoundedNonarchimedeanAbsValue (fun a : A => u.v a) :=
        { one := by simpa using u.one
          zero := by simpa using toFun_zero cR'
          mul := fun a b => by simpa using u.mul a (hAR a.2) b (hAR b.2)
          add := fun a b => by simpa using u.add a (hAR a.2) b (hAR b.2)
          nonneg := fun a => u.nonneg _
          le_one := fun a => (cR'.2 a ((le_of_mem_spec hR') a.2)).1 }
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := idealNorm_eq_max_toFun_of_spanIn_eq hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      have hn : idealNorm F.X F.π u = Real.exp (-1) := hL.2
      have hvM : (fun a : A => u.v a) ∈ normalizedSeminorms A S :=
        ⟨hg, fun s hs => by rw [extendByZero_of_mem _ (hSA hs), ← hn]; exact hle' s hs,
          g, hg', by rw [extendByZero_of_mem _ (hSA hg'), ← hn, e]⟩
      refine ⟨⟨_, hvM⟩, ?_⟩
      apply hp.ext (A := A) (toPoint_support_mem_spec _) (hv.chart_mem hWv hAW ((hZ _).2 ⟨hRX, h1⟩).1 hAR)
      intro f hf
      exact toPoint_toFun_coe hg ⟨f, hf⟩
  exact ⟨S, isCompact_normalizedSeminorms hS, hcont, hrange⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology

end CompactParametrization

section NormFamily

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

abbrev TopologyIndex {j} (F : TorusVarietyWithBoundary k K j) := {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π}

noncomputable def normFamily {j} (F : TorusVarietyWithBoundary k K j) (w : SeminormPoint k K) : TopologyIndex F → ℝ := fun J => idealNorm F.X J.1 w

theorem continuous_normFamily {j} (F : TorusVarietyWithBoundary k K j) : @Continuous _ _ F.normTopology _ (normFamily F) := by
  letI := F.normTopology
  refine continuous_pi fun J => ?_
  exact continuous_iInf_dom (i := J) continuous_induced_dom

theorem isOpenIn_self (hv : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem eq_of_normFamily_eq (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) (hs : IdealNormsSeparateTube k) {j} {F : TorusVarietyWithBoundary k K j}
    {w w' : SeminormPoint k K} (hw : w ∈ F.normalizedTube) (hw' : w' ∈ F.normalizedTube) (h : normFamily F w = normFamily F w') : w = w' := by
  refine hs (hm.self F).1 (isOpenIn_self hv F.var) hw.1 hw'.1 ?_ ?_
  · rw [hw.2]
    exact (Real.exp_lt_exp.2 (by norm_num : (-1:ℝ) < 0)).trans_eq Real.exp_zero
  · intro J hJ hc
    have hc' : IsCosupportedIn F.X J F.π := fun R hR => by
      have := hc R hR
      rwa [hi.pull_self F.var F.idl hR] at this
    exact congrFun h ⟨J, hJ, hc'⟩

theorem hausdorff_of_subset_normalizedTube (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) (hs : IdealNormsSeparateTube k) {j} {F : TorusVarietyWithBoundary k K j} {S : Set (SeminormPoint k K)}
    (hS : S ⊆ F.normalizedTube) : @T2Space S (@instTopologicalSpaceSubtype _ _ F.normTopology) := by
  letI := F.normTopology
  exact T2Space.of_injective_continuous (f := fun x : S => normFamily F x.1)
    (fun x y h => Subtype.ext (eq_of_normFamily_eq hv hi hm hs (hS x.2) (hS y.2) h))
    ((continuous_normFamily F).comp continuous_subtype_val)

theorem continuousOn_of_continuous_comp_compact (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) (hs : IdealNormsSeparateTube k) {j} {F : TorusVarietyWithBoundary k K j} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] {Φ : M → SeminormPoint k K} (hΦ : @Continuous _ _ _ F.normTopology Φ) {P : Set (SeminormPoint k K)}
    (hP : Set.range Φ = P) (hPL : P ⊆ F.normalizedTube) {g : SeminormPoint k K → ℝ} (hg : Continuous (g ∘ Φ)) :
    @ContinuousOn _ _ F.normTopology _ g P := by
  letI := F.normTopology
  haveI := hausdorff_of_subset_normalizedTube hv hi hm hs hPL
  let Ψ : M → P := fun m => ⟨Φ m, hP ▸ Set.mem_range_self m⟩
  have hc : Continuous Ψ := hΦ.subtype_mk _
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨x, hx⟩
    rw [← hP] at hx
    obtain ⟨m, rfl⟩ := hx
    exact ⟨m, rfl⟩
  have hq := hc.isClosedMap.isQuotientMap hc hsurj
  rw [continuousOn_iff_continuous_domRestrict]
  exact hq.continuous_iff.2 hg

theorem continuousOn_of_finite_compact_cover (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) (hs : IdealNormsSeparateTube k) {j} {F : TorusVarietyWithBoundary k K j} {S : Set (SeminormPoint k K)}
    (hSL : S ⊆ F.normalizedTube) {ι : Type*} [Finite ι] (P : ι → Set (SeminormPoint k K)) (hP : ∀ i, P i ⊆ S) (hcov : S ⊆ ⋃ i, P i)
    (hc : ∀ i, @IsCompact _ F.normTopology (P i)) {g : SeminormPoint k K → ℝ} (hg : ∀ i, @ContinuousOn _ _ F.normTopology _ g (P i)) :
    @ContinuousOn _ _ F.normTopology _ g S := by
  letI := F.normTopology
  haveI := hausdorff_of_subset_normalizedTube hv hi hm hs hSL
  rw [continuousOn_iff_continuous_domRestrict]
  refine (locallyFinite_of_finite (fun i => ((↑) : S → SeminormPoint k K) ⁻¹' P i)).continuous ?_ (fun i => ?_)
    (fun i => ?_)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hcov x.2)
    exact Set.mem_iUnion.2 ⟨i, hx⟩
  · refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 (hP i)]
    exact hc i
  · exact (hg i).comp continuous_subtype_val.continuousOn (fun x hx => hx)

theorem continuousOn_toFun_apply (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hs : IdealNormsSeparateTube k) {j} {F : TorusVarietyWithBoundary k K j}
    {W : BirationalSpace k K} {A : Subalgebra k K} {f : K} (hM : F.IsNormalizedBlowup W) (hA : IsAffineChart A) (hAW : spec A ⊆ W)
    (hf : f ∈ A) : @ContinuousOn _ _ F.normTopology _ (fun w : SeminormPoint k K => w.v f) (F.normalizedTube ∩ F.tube (spec A)) := by
  obtain ⟨S, hS, hc, hr⟩ := exists_compact_parametrization_normalizedTube_inter_tube hv hi hp hm hM hA hAW
  haveI : CompactSpace (normalizedSeminorms A S) := isCompact_iff_compactSpace.1 hS
  refine continuousOn_of_continuous_comp_compact hv hi hm hs hc hr Set.inter_subset_left ?_
  have e : ((fun w : SeminormPoint k K => w.v f) ∘ fun v : normalizedSeminorms A S => toPoint v.2.1) = fun v => extendByZero v.1 f :=
    funext fun v => toPoint_toFun_eq_extendByZero v.2.1 hf
  rw [e]
  exact (continuous_extendByZero f).comp continuous_subtype_val

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology

end NormFamily

section NormalizedTubeCompact

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem tube_mono {j} {F : TorusVarietyWithBoundary k K j} {V V' : BirationalSpace k K} (h : V ⊆ V') : F.tube V ⊆ F.tube V' := by
  rintro w ⟨hX, h1, R, hR, c⟩
  exact ⟨hX, h1, R, h hR, c⟩

theorem normalizedTube_inter_tube_empty {j} (F : TorusVarietyWithBoundary k K j) : F.normalizedTube ∩ F.tube (∅ : BirationalSpace k K) = ∅ := by
  ext w
  simp [TorusVarietyWithBoundary.tube]

theorem isCompact_normalizedTube_inter_tube (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {W V : BirationalSpace k K} (hM : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) : @IsCompact _ F.normTopology (F.normalizedTube ∩ F.tube V) := by
  letI := F.normTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [normalizedTube_inter_tube_empty]
    exact isCompact_empty
  obtain ⟨hWv, -⟩ := hm.var hM
  obtain ⟨s, hs, -, hsc, hVe⟩ := (hv.openVar K V W hWv hVW hne).1
  have hsub : ∀ A ∈ s, spec A ⊆ V := fun A hA => by
    rw [hVe]
    exact Set.subset_biUnion_of_mem (u := spec) hA
  have e : F.normalizedTube ∩ F.tube V = ⋃ A ∈ s, F.normalizedTube ∩ F.tube (spec A) := by
    ext w
    constructor
    · rintro ⟨hL, hX, h1, R, hR, c⟩
      rw [hVe] at hR
      simp only [Set.mem_iUnion] at hR
      obtain ⟨A, hA, hRA⟩ := hR
      exact Set.mem_biUnion hA ⟨hL, hX, h1, R, hRA, c⟩
    · intro hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨A, hA, hL, hX, h1, R, hRA, c⟩ := hw
      exact ⟨hL, hX, h1, R, hsub A hA hRA, c⟩
  rw [e]
  exact hs.isCompact_biUnion fun A hA =>
    isCompactOnChartTubes_of_modelProperties k hv hi hp hm hM (hsc A hA) ((hsub A hA).trans hVW.1)

theorem continuousOn_idealNorm_inter_tube_of_isOpenIn (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hsep : IdealNormsSeparateTube k) {j}
    {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} {J : IdealSheaf k K} (hM : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W)
    (hJ : IsCoherentIdeal V J) : @ContinuousOn _ _ F.normTopology _ (idealNorm V J) (F.normalizedTube ∩ F.tube V) := by
  letI := F.normTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [normalizedTube_inter_tube_empty]
    exact continuousOn_empty _
  obtain ⟨hWv, -⟩ := hm.var hM
  have hVv := hv.openVar K V W hWv hVW hne
  obtain ⟨s, hs, -, hsc, hVe⟩ := hVv.1
  have hsub : ∀ A ∈ s, spec A ⊆ V := fun A hA => by
    rw [hVe]
    exact Set.subset_biUnion_of_mem (u := spec) hA
  haveI : Finite s := hs.to_subtype
  refine continuousOn_of_finite_compact_cover hv hi hm hsep Set.inter_subset_left (fun A : s => F.normalizedTube ∩ F.tube (spec A.1))
    (fun A => Set.inter_subset_inter_right _ (tube_mono (hsub A.1 A.2))) ?_
    (fun A => isCompactOnChartTubes_of_modelProperties k hv hi hp hm hM (hsc A.1 A.2) ((hsub A.1 A.2).trans hVW.1))
    (fun A => ?_)
  · rintro w ⟨hL, hX, h1, R, hR, c⟩
    rw [hVe] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, hA, hRA⟩ := hR
    exact Set.mem_iUnion.2 ⟨⟨A, hA⟩, hL, hX, h1, R, hRA, c⟩
  · obtain ⟨T, hT, hTA, ⟨f0, hf0, -⟩, hTe⟩ := hJ A.1 (hsc A.1 A.2) (hsub A.1 A.2)
    have hne' : hT.toFinset.Nonempty := ⟨f0, hT.mem_toFinset.2 hf0⟩
    have key : ∀ w ∈ F.normalizedTube ∩ F.tube (spec A.1),
        idealNorm V J w = hT.toFinset.sup' hne' (fun t => w.v t) := by
      rintro w ⟨-, -, -, R, hR, c⟩
      obtain ⟨⟨g, hg, e⟩, hle⟩ := hp.norm (J := J) hVv (hsub A.1 A.2 hR) c hT ⟨f0, hf0⟩
        (fun x hx => le_of_mem_spec hR (hTA hx)) (hTe R hR)
      apply le_antisymm
      · rw [e]
        exact Finset.le_sup' (fun t => w.v t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => hle t ?_
        rw [hTe R hR]
        exact Submodule.subset_span (hT.mem_toFinset.1 ht)
    refine ContinuousOn.congr ?_ key
    exact ContinuousOn.finset_sup'_apply (f := fun t (w : SeminormPoint k K) => w.v t) hne' fun t ht =>
      continuousOn_toFun_apply hv hi hp hm hsep hM (hsc A.1 A.2) ((hsub A.1 A.2).trans hVW.1)
        (hTA (hT.mem_toFinset.1 ht))

theorem continuousOn_idealNorm_normalizedTube_of_isCoherentIdeal (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hsep : IdealNormsSeparateTube k) {j}
    {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {J : IdealSheaf k K} (hM : F.IsNormalizedBlowup W) (hJ : IsCoherentIdeal W J) :
    @ContinuousOn _ _ F.normTopology _ (idealNorm W J) F.normalizedTube := by
  obtain ⟨hWv, -, -, -, htube, -⟩ := hm.var hM
  have h := continuousOn_idealNorm_inter_tube_of_isOpenIn hv hi hp hm hsep hM (isOpenIn_self hv hWv) hJ
  have e : F.normalizedTube ∩ F.tube W = F.normalizedTube := Set.inter_eq_left.2 fun w hw => htube ▸ hw.1
  rwa [e] at h

theorem valuationLocusCompact (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hsep : IdealNormsSeparateTube k) :
    ValuationLocusCompact k := by
  intro K _ _ j F
  letI := F.normTopology
  have hX : F.IsNormalizedBlowup F.X := (hm.self F).1
  have hXX := isOpenIn_self hv F.var
  refine ⟨?_, ?_, ?_⟩
  · have := isCompact_normalizedTube_inter_tube hv hi hp hm hX hXX
    rwa [Set.inter_eq_left.2 (show F.normalizedTube ⊆ F.tube F.X from fun w hw => hw.1)] at this
  · intro w hw w' hw' h
    exact eq_of_normFamily_eq hv hi hm hsep hw hw' (h.map (continuous_normFamily F)).eq
  · intro W V hM hVW
    haveI := hausdorff_of_subset_normalizedTube hv hi hm hsep (F := F) (S := F.normalizedTube) subset_rfl
    refine IsCompact.isClosed (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe]
    exact isCompact_normalizedTube_inter_tube hv hi hp hm hM hVW

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology

end NormalizedTubeCompact

section ValuativeSpaceTopology

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology
universe u
variable (k : Type u) [Field k]

theorem valuativeSpaceTopology (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hsep : IdealNormsSeparateTube k) : ValuativeSpaceTopology k where
  cont := fun hM hJ => continuousOn_idealNorm_normalizedTube_of_isCoherentIdeal hv hi hp hm hsep hM hJ
  cont_open := fun hM hVW hJ => continuousOn_idealNorm_inter_tube_of_isOpenIn hv hi hp hm hsep hM hVW hJ
  cont_fun := fun hM hA hAW hf => continuousOn_toFun_apply hv hi hp hm hsep hM hA hAW hf
  compact := fun hM hVW => isCompact_normalizedTube_inter_tube hv hi hp hm hM hVW
  lcompact := valuationLocusCompact hv hi hp hm hsep

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end ValuativeSpaceTopology
