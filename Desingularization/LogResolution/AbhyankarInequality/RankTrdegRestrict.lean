import Desingularization.LogResolution.AbhyankarInequality.ResidueImage

section IndependentValuesApproximation

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

theorem ne_zero_and_pow_sub_eq_div_of_mul_pow_eq {a b c : ℝ≥0} {i j : ℕ} (hij : i < j) (hc : c ≠ 0) (ha : a ≠ 0)
    (h : a * c ^ i = b * c ^ j) : b ≠ 0 ∧ c ^ (j - i) = a / b := by
  have hj : c ^ j = c ^ i * c ^ (j - i) := by rw [← pow_add]; congr 1; omega
  have h' : a * c ^ i = (b * c ^ (j - i)) * c ^ i := by rw [h, hj]; ring
  have h2 := mul_right_cancel₀ (pow_ne_zero _ hc) h'
  have hb : b ≠ 0 := fun hb => ha (by rw [h2, hb, zero_mul])
  exact ⟨hb, (eq_div_iff hb).mpr (by rw [h2]; ring)⟩

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_pow_valuation_eq_of_pow_eq_div (l : IntermediateField k Ω) (c x y : Ω) (hx : x ∈ l) (hy : y ∈ l) {n : ℕ}
    (hn : 0 < n) (hxw : w x ≠ 0) (hyw : w y ≠ 0) (h : w c ^ n = w x / w y) :
    ∃ n : ℕ, 0 < n ∧ ∃ e ∈ l, e ≠ 0 ∧ w c ^ n = w e := by
  refine ⟨n, hn, x / y, div_mem hx hy, ?_, by rw [map_div₀]; exact h⟩
  have hx0 : x ≠ 0 := fun h0 => hxw (by rw [h0, map_zero])
  have hy0 : y ≠ 0 := fun h0 => hyw (by rw [h0, map_zero])
  exact div_ne_zero hx0 hy0

theorem exists_pow_valuation_eq_of_isIntegral (l : IntermediateField k Ω) (c : Ω) (hc : IsIntegral l c) (hc0 : c ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ e ∈ l, e ≠ 0 ∧ w c ^ n = w e := by
  classical
  set q := minpoly l c
  have hmon : q.Monic := minpoly.monic hc
  have hq0 : Polynomial.aeval c q = 0 := minpoly.aeval l c
  set d := q.natDegree
  let t : ℕ → Ω := fun j => (q.coeff j : Ω) * c ^ j
  have hsum : ∑ j ∈ Finset.range (d+1), t j = 0 := by
    rw [← hq0, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [t, Algebra.smul_def, IntermediateField.algebraMap_apply]
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (d+1)) (fun j => w (t j))
    ⟨d, Finset.self_mem_range_succ d⟩
  have htd : w (t d) ≠ 0 := by
    have hd1 : q.coeff d = 1 := hmon.coeff_natDegree
    simp only [t, hd1]; simp [hc0]
  have ht0 : w (t j0) ≠ 0 := by
    intro h
    have := hmax d (Finset.self_mem_range_succ d)
    rw [h] at this
    exact htd (le_antisymm this (by positivity))
  obtain ⟨j1, hj1, hne, hge⟩ : ∃ j1 ∈ Finset.range (d+1), j1 ≠ j0 ∧ w (t j0) ≤ w (t j1) := by
    by_contra hcon
    push Not at hcon
    have := Valuation.map_sum_eq_of_lt w hj0 (fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact hcon i hi.1 hi.2)
    rw [hsum, map_zero] at this
    exact ht0 this.symm
  have heq : w (t j0) = w (t j1) := le_antisymm hge (hmax j1 hj1)
  have ht1 : w (t j1) ≠ 0 := heq ▸ ht0
  simp only [t, map_mul, map_pow] at heq ht0 ht1
  have hcw : w c ≠ 0 := by simpa using hc0
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨hb, hp⟩ := ne_zero_and_pow_sub_eq_div_of_mul_pow_eq h hcw (left_ne_zero_of_mul ht1) heq.symm
    exact exists_pow_valuation_eq_of_pow_eq_div l c _ _ (q.coeff j1).2 (q.coeff j0).2 (by omega) (left_ne_zero_of_mul ht1) hb hp
  · obtain ⟨hb, hp⟩ := ne_zero_and_pow_sub_eq_div_of_mul_pow_eq h hcw (left_ne_zero_of_mul ht0) heq
    exact exists_pow_valuation_eq_of_pow_eq_div l c _ _ (q.coeff j0).2 (q.coeff j1).2 (by omega) (left_ne_zero_of_mul ht0) hb hp

theorem exists_multiplicativelyIndependentValues_mem_of_approx (l : IntermediateField k Ω) {m : ℕ} (x : Fin m → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (happ : ∀ i, ∃ c, IsIntegral l c ∧ w (x i - c) < w (x i)) :
    ∃ e : Fin m → Ω, (∀ i, e i ∈ l) ∧ Desingularization.MultiplicativelyIndependentValues w e := by
  choose c hci hc using happ
  have hcx : ∀ i, w (c i) = w (x i) := fun i => by
    apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap]; exact hc i
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have := hcx i; rw [h, map_zero] at this
    exact hx.1 i ((Valuation.zero_iff w).mp this.symm)
  choose n hn e hel he0 hpow using fun i => exists_pow_valuation_eq_of_isIntegral (w := w) l (c i) (hci i) (hc0 i)
  refine ⟨e, hel, he0, fun a ha => ?_⟩
  have h2 : ∏ i, w (x i) ^ ((n i : ℤ) * a i) = 1 := by
    rw [← ha]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hpow i, hcx i, zpow_mul, zpow_natCast]
  have h3 := hx.2 (fun i => (n i : ℤ) * a i) h2
  funext i
  have := congrFun h3 i
  simp only [Pi.zero_apply] at this ⊢
  rcases mul_eq_zero.mp this with h | h
  · have := hn i; omega
  · exact h

theorem exists_isIntegral_pow_eq [IsAlgClosed Ω] (l : IntermediateField k Ω) (e : Ω) (he : e ∈ l) {n : ℕ}
    (hn : 0 < n) : ∃ c, IsIntegral l c ∧ c ^ n = e := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq e hn
  refine ⟨c, ⟨Polynomial.X ^ n - Polynomial.C ⟨e, he⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩, hc⟩
  simp [hc]

theorem aeval_cons_eq_eval_finSuccEquiv {m : ℕ} (u : Ω) (W : Fin m → Ω) (P : MvPolynomial (Fin (m+1)) k) :
    MvPolynomial.aeval (Fin.cons u W : Fin (m+1) → Ω) P =
      Polynomial.eval u ((MvPolynomial.finSuccEquiv k m P).map (MvPolynomial.aeval W).toRingHom) := by
  have h : (MvPolynomial.aeval (Fin.cons u W : Fin (m+1) → Ω)) =
      ((Polynomial.aeval u).restrictScalars k).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval W)).comp
          (MvPolynomial.finSuccEquiv k m).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]
  rw [h]
  simp [Polynomial.mapAlgHom]

end Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

end IndependentValuesApproximation

section RankTrdegRestrict

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def valueIndepCardSet (F : IntermediateField k Ω) : Set ℕ := {m | ∃ x : Fin m → Ω, (∀ i, x i ∈ F) ∧ Desingularization.MultiplicativelyIndependentValues w x}

def residueIndepCardSet (F : IntermediateField k Ω) : Set ℕ :=
  {m | ∃ W : Fin m → Ω, (∀ i, W i ∈ F) ∧ Desingularization.AlgebraicIndependentResidues k w W}

variable {w}

theorem restrict_apply (F : IntermediateField k Ω) (x : F) : Desingularization.restrict w F x = w (x : Ω) := rfl

theorem multiplicativelyIndependentValues_restrict_iff (F : IntermediateField k Ω) {m : ℕ} (x : Fin m → F) :
    Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w F) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  unfold Desingularization.MultiplicativelyIndependentValues
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (Subtype.ext h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (by simp only []; rw [h]; rfl), h2⟩

theorem algebraicIndependentResidues_restrict_iff (F : IntermediateField k Ω) {m : ℕ} (W : Fin m → F) :
    Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w F) W ↔ Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) := by
  have h : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : F) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P :=
    fun P => DFunLike.congr_fun (MvPolynomial.comp_aeval W F.val) P
  unfold Desingularization.AlgebraicIndependentResidues
  constructor
  · intro hW P hP
    rw [← h]
    exact hW P hP
  · intro hW P hP
    rw [restrict_apply, h]
    exact hW P hP

theorem setOf_multiplicativelyIndependentValues_restrict_eq (F : IntermediateField k Ω) :
    {m | ∃ x : Fin m → F, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w F) x} = valueIndepCardSet w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (multiplicativelyIndependentValues_restrict_iff F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (multiplicativelyIndependentValues_restrict_iff F _).mpr hx⟩

theorem setOf_algebraicIndependentResidues_restrict_eq (F : IntermediateField k Ω) :
    {m | ∃ W : Fin m → F, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w F) W} = residueIndepCardSet w F := by
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i, fun i => (x i).2, (algebraicIndependentResidues_restrict_iff F x).mp hx⟩
  · rintro ⟨x, hxF, hx⟩
    exact ⟨fun i => ⟨x i, hxF i⟩, (algebraicIndependentResidues_restrict_iff F _).mpr hx⟩

theorem rationalRank_restrict_eq_sSup (F : IntermediateField k Ω) : Desingularization.rationalRank (Desingularization.restrict w F) = sSup (valueIndepCardSet w F) := by
  unfold Desingularization.rationalRank
  rw [setOf_multiplicativelyIndependentValues_restrict_eq]

theorem residueTrdeg_restrict_eq_sSup (F : IntermediateField k Ω) : Desingularization.residueTrdeg k (Desingularization.restrict w F) = sSup (residueIndepCardSet w F) := by
  unfold Desingularization.residueTrdeg
  rw [setOf_algebraicIndependentResidues_restrict_eq]

theorem valueIndepCardSet_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : valueIndepCardSet w l ⊆ valueIndepCardSet w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem residueIndepCardSet_mono {l K : IntermediateField k Ω} (hle : l ≤ K) : residueIndepCardSet w l ⊆ residueIndepCardSet w K :=
  fun _ ⟨x, hx, h⟩ => ⟨x, fun i => hle (hx i), h⟩

theorem zero_mem_valueIndepCardSet (F : IntermediateField k Ω) : 0 ∈ valueIndepCardSet w F :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩

theorem zero_mem_residueIndepCardSet (hw : IsTrivialOn k Ω w) (F : IntermediateField k Ω) : 0 ∈ residueIndepCardSet w F := by
  refine ⟨fun i => ((fun i : Fin 0 => (i.elim0 : valuationSubalgebra hw)) i : Ω), fun i => i.elim0, ?_⟩
  rw [algebraicIndependentResidues_iff]
  exact algebraicIndependent_empty_type_iff.mpr (algebraMap k (ResidueField hw)).injective

theorem sSup_le_sSup_of_subset_of_bddAbove {S T : Set ℕ} (hST : S ⊆ T) (hT : BddAbove T) : sSup S ≤ sSup T := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup hT h hST

theorem isIntegral_of_le {l K : IntermediateField k Ω} (hle : l ≤ K) {c : Ω} (hc : IsIntegral l c) :
    IsIntegral K c := by
  obtain ⟨p, hp, hev⟩ := hc
  refine ⟨p.map (IntermediateField.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hev

theorem isIntegral_of_mem (K : IntermediateField k Ω) {x : Ω} (hx : x ∈ K) : IsIntegral K x :=
  isIntegral_algebraMap (R := K) (x := (⟨x, hx⟩ : K))

theorem exists_isIntegral_valuation_sub_lt (K : IntermediateField k Ω) {z : Ω} (hz : IsIntegral K z) (hz0 : z ≠ 0) :
    ∃ c, IsIntegral K c ∧ w (z - c) < w z :=
  ⟨z, hz, by
    rw [sub_self, map_zero]
    exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hz0)⟩

end Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

end RankTrdegRestrict
