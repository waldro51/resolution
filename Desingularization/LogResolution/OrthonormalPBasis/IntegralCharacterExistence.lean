import Desingularization.LogResolution.OrthonormalPBasis.ReducedEchelon

section EchelonReductionMap

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ] {R : Type u} [CommRing R]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

theorem map_smul_eq_smul_map {R' : Type u} [CommRing R'] (f : R →+* R') (c : R) (x : MvPolynomial (Fin m) R) :
    map f (c • x) = f c • map f x := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

noncomputable def reductionMap (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  LinearMap.id - ∑ s, (lcoeff R (π s)).smulRight (map φ (G s))

theorem reductionMap_apply (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    (x : MvPolynomial (Fin m) R) :
    reductionMap φ G π x = x - ∑ s, x.coeff (π s) • map φ (G s) := by
  simp [reductionMap, LinearMap.sum_apply]

variable {φ : κ →+* R}

theorem coeff_map_pivot (h : IsReducedEchelon mo G π) (s t : Fin r) :
    (map φ (G s)).coeff (π t) = if s = t then 1 else 0 := by
  rw [coeff_map, h.piv]
  split_ifs <;> simp

theorem coeff_pivot_reductionMap (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) (t : Fin r) :
    (reductionMap φ G π x).coeff (π t) = 0 := by
  simp [reductionMap_apply, coeff_sum, coeff_map_pivot h]

theorem reductionMap_reductionMap (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) :
    reductionMap φ G π (reductionMap φ G π x) = reductionMap φ G π x := by
  conv_lhs => rw [reductionMap_apply]
  simp [coeff_pivot_reductionMap h]

theorem reductionMap_eq_zero_iff (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) :
    reductionMap φ G π x = 0 ↔ x ∈ Submodule.span R (Set.range fun s => map φ (G s)) := by
  constructor
  · intro hx
    rw [reductionMap_apply, sub_eq_zero] at hx
    rw [hx]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hx
    have hle : Submodule.span R (Set.range fun s => map φ (G s)) ≤ LinearMap.ker (reductionMap φ G π) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro t
      simp [reductionMap_apply, coeff_map_pivot h]
    exact hle hx

theorem span_map_image_le_of_span_le {A B : Set (MvPolynomial (Fin m) κ)}
    (hAB : Submodule.span κ A ≤ Submodule.span κ B) :
    Submodule.span R (map φ '' A) ≤ Submodule.span R (map φ '' B) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  suffices H : ∀ y ∈ Submodule.span κ B, map φ y ∈ Submodule.span R (map φ '' B) from
    H a (hAB (Submodule.subset_span ha))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul_eq_smul_map]; exact Submodule.smul_mem _ _ hx

theorem spanMap_eq_span_map_of_span_eq {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) :
    spanMap φ J = Submodule.span R (Set.range fun s => map φ (G s)) := by
  have e : (Set.range fun s => map φ (G s)) = map φ '' Set.range G := by
    rw [← Set.range_comp]; rfl
  rw [e, WoundFrames.spanMap]
  exact le_antisymm (span_map_image_le_of_span_le hs.ge) (span_map_image_le_of_span_le hs.le)

theorem reductionMap_mem_supportedLT (h : IsReducedEchelon mo G π) {δ : mo.syn} {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ) :
    reductionMap φ G π x ∈ supportedLT mo R δ := by
  rw [reductionMap_apply]
  refine sub_mem hx (Submodule.sum_mem _ fun s _ => ?_)
  by_cases hc : x.coeff (π s) = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (mem_supportedLT_of_mem_supportedLE_of_lt (mem_supportedLT_iff.1 hx _ (mem_support_iff.2 hc)) (map_mem_supportedLE φ (h.le s)))

theorem apply_sub_reductionMap_eq_zero {M : Type u} [AddCommGroup M] [Module R M] (L : MvPolynomial (Fin m) R →ₗ[R] M)
    {δ : mo.syn} (hL : ∀ s, mo.toSyn (π s) < δ → L (map φ (G s)) = 0)
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ) : L (x - reductionMap φ G π x) = 0 := by
  rw [reductionMap_apply, sub_sub_cancel, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul]
  by_cases hs : mo.toSyn (π s) < δ
  · rw [hL s hs, smul_zero]
  · rw [coeff_eq_zero_of_mem_supportedLT hx (not_lt.1 hs), zero_smul]

theorem map_reductionMap {R' : Type u} [CommRing R'] (f : R →+* R') (x : MvPolynomial (Fin m) R) :
    map f (reductionMap φ G π x) = reductionMap (f.comp φ) G π (map f x) := by
  simp only [reductionMap_apply, map_sub, map_sum, map_smul_eq_smul_map, coeff_map, map_map]

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end EchelonReductionMap

section ReducedSubstitution

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

noncomputable def reducedSubstitution (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (R : Type u) [CommRing R]
    [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r) : MvPolynomial (Fin m) R :=
  reductionMap (algebraMap κ R) G π (linearSubst g (map (algebraMap κ R) (G s)))

theorem reducedSubstitution_map {R R' : Type u} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']
    (f : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (s : Fin r) :
    reducedSubstitution G π R' (g.map f) s = map (f : R →+* R') (reducedSubstitution G π R g s) := by
  have h1 := map_linearSubst (f : R →+* R') g (map (algebraMap κ R) (G s))
  simp only [AlgHom.coe_toRingHom] at h1
  rw [reducedSubstitution, reducedSubstitution, map_reductionMap, h1, map_map, AlgHom.comp_algebraMap]

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero (h : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : MemUnitriangularStabilizer (algebraMap κ R) J g ↔ ∀ s, reducedSubstitution G π R g s = 0 := by
  rw [MemUnitriangularStabilizer, spanMap_eq_span_map_of_span_eq hs]
  constructor
  · rintro ⟨-, hst⟩ s
    rw [reducedSubstitution, reductionMap_eq_zero_iff h]
    exact hst _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hW
    refine ⟨hg, fun x hx => ?_⟩
    have : Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s)) ≤
        (Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s))).comap
          (linearSubst g).toLinearMap := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro s
      exact (reductionMap_eq_zero_iff h _).1 (hW s)
    exact this hx

theorem coeff_reducedSubstitution_mul (hmo : IsVariableOrderMonotone mo) (h : IsReducedEchelon mo G π) {g g' : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hg' : IsLowerUnitriangular g') {s0 : Fin r} {β0 : Fin m →₀ ℕ}
    (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R g' s = 0)
    (hc : reducedSubstitution G π R g s0 ∈ supportedLE mo R (mo.toSyn β0)) :
    (reducedSubstitution G π R (g * g') s0).coeff β0 = (reducedSubstitution G π R g s0).coeff β0 + (reducedSubstitution G π R g' s0).coeff β0 := by
  set φ := algebraMap κ R
  set q := reductionMap φ G π
  set y := map φ (G s0) with hy0
  set w := reducedSubstitution G π R g s0 with hw0
  have hy : y ∈ supportedLE mo R (mo.toSyn (π s0)) := map_mem_supportedLE φ (h.le s0)
  have hqy : q y = 0 := (reductionMap_eq_zero_iff h y).2 (Submodule.subset_span ⟨s0, rfl⟩)
  set D := linearSubst g y - y with hD0
  have hDl : D ∈ supportedLT mo R (mo.toSyn (π s0)) := linearSubst_sub_self_mem_supportedLT hg hmo hy
  have hD : q D = w := by rw [hD0, map_sub, hqy, sub_zero]; rfl
  have e0 : linearSubst g y = y + (D - q D) + w := by rw [← hD, hD0]; abel
  have e1 : reducedSubstitution G π R (g * g') s0 = reducedSubstitution G π R g' s0 + q (linearSubst g' (D - q D)) + q (linearSubst g' w) := by
    show q (linearSubst (g * g') y) = _
    rw [linearSubst_mul, AlgHom.comp_apply, e0, map_add, map_add, map_add, map_add]; rfl
  have h2 : q (linearSubst g' (D - q D)) = 0 :=
    apply_sub_reductionMap_eq_zero (q.comp (linearSubst g').toLinearMap) (fun s hs => hb s hs) hDl
  have h3 : q (linearSubst g' w) = w + q (linearSubst g' w - w) := by
    rw [map_sub, hw0, reducedSubstitution, reductionMap_reductionMap h]; abel
  have h4 : (q (linearSubst g' w - w)).coeff β0 = 0 :=
    coeff_eq_zero_of_mem_supportedLT (reductionMap_mem_supportedLT h (linearSubst_sub_self_mem_supportedLT hg' hmo hc)) le_rfl
  rw [e1, h2, add_zero, h3, coeff_add, coeff_add, h4, add_zero, add_comm]

theorem coeff_mem_subring_of_hasIntegralMonicTriangularBasis {R : Type u} [Field R] [Algebra κ R] (hmo : IsVariableOrderMonotone mo) (h : IsReducedEchelon mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hs : Submodule.span κ (Set.range G) = Submodule.span κ J)
    (O : Subring R) (hO : ∀ x, algebraMap κ R x ∈ O) {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    {s0 : Fin r} (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R g s = 0)
    (hI : HasIntegralMonicTriangularBasis mo O ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap)) (β : Fin m →₀ ℕ) :
    (reducedSubstitution G π R g s0).coeff β ∈ O := by
  classical
  obtain ⟨r', G', hsp, hO', hmon, hinj⟩ := hI
  set φ := algebraMap κ R
  set q := reductionMap φ G π
  set y := map φ (G s0)
  have hyE : y ∈ spanMap φ J := by rw [spanMap_eq_span_map_of_span_eq hs]; exact Submodule.subset_span ⟨s0, rfl⟩
  have hy : y ∈ supportedLE mo R (mo.toSyn (π s0)) := map_mem_supportedLE φ (h.le s0)
  set f := linearSubst g y with hf0
  have hfV : f ∈ (spanMap φ J).map (linearSubst g).toLinearMap := Submodule.mem_map_of_mem hyE
  have hfl : f ∈ supportedLE mo R (mo.toSyn (π s0)) := linearSubst_mem_supportedLE hg hmo hy
  have hf1 : f.coeff (π s0) = 1 := by
    rw [hf0, coeff_linearSubst_of_mem_supportedLE hg hmo hy, coeff_map_pivot h, if_pos rfl]
  rw [← hsp] at hfV
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hfV
  have hne : (Finset.univ.filter fun t => a t ≠ 0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have : f = 0 := by
      rw [← ha]
      exact Finset.sum_eq_zero fun t _ => by rw [not_not.1 (hc (Finset.mem_univ t)), zero_smul]
    rw [this, coeff_zero] at hf1; exact zero_ne_one hf1
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image _ (fun t => mo.toSyn (mo.degree (G' t))) hne
  have hG'le : ∀ t, G' t ∈ supportedLE mo R (mo.toSyn (mo.degree (G' t))) := fun t =>
    mem_supportedLE_iff.2 fun α hα => mo.le_degree hα
  have hG'1 : ∀ t, (G' t).coeff (mo.degree (G' t)) = 1 := fun t => hmon t
  have hfd : f.coeff (mo.degree (G' t0)) = a t0 := by
    rw [← ha, coeff_sum, Finset.sum_eq_single t0]
    · rw [coeff_smul, hG'1, smul_eq_mul, mul_one]
    · intro t _ htt
      by_cases hat : a t = 0
      · rw [hat, zero_smul, coeff_zero]
      · have hle := hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)
        have hlt : mo.toSyn (mo.degree (G' t)) < mo.toSyn (mo.degree (G' t0)) :=
          lt_of_le_of_ne hle fun he => htt (hinj (mo.toSyn.injective he))
        rw [coeff_smul, coeff_eq_zero_of_mem_supportedLT (mem_supportedLT_of_mem_supportedLE_of_lt hlt (hG'le t)) le_rfl, smul_zero]
    · intro hn; exact absurd (Finset.mem_univ t0) hn
  have hfLe : f ∈ supportedLE mo R (mo.toSyn (mo.degree (G' t0))) := by
    rw [← ha]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases hat : a t = 0
    · rw [hat, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _
        (supportedLE_mono (hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)) (hG'le t))
  have hat0 : a t0 ≠ 0 := (Finset.mem_filter.1 ht0).2
  have hd1 : mo.toSyn (mo.degree (G' t0)) ≤ mo.toSyn (π s0) :=
    mem_supportedLE_iff.1 hfl _ (mem_support_iff.2 (by rw [hfd]; exact hat0))
  have hd2 : mo.toSyn (π s0) ≤ mo.toSyn (mo.degree (G' t0)) :=
    mem_supportedLE_iff.1 hfLe (π s0) (mem_support_iff.2 (by rw [hf1]; exact one_ne_zero))
  have hd : mo.degree (G' t0) = π s0 := mo.toSyn.injective (le_antisymm hd1 hd2)
  have hG0le : G' t0 ∈ supportedLE mo R (mo.toSyn (π s0)) := by rw [← hd]; exact hG'le t0
  have hG01 : (G' t0).coeff (π s0) = 1 := by rw [← hd]; exact hG'1 t0
  have hh : G' t0 - f ∈ supportedLT mo R (mo.toSyn (π s0)) := by
    refine sub_mem_supportedLT hG0le hfl fun β hβ => ?_
    rw [mo.toSyn.injective hβ, hG01, hf1]
  have hhV : G' t0 - f ∈ (spanMap φ J).map (linearSubst g).toLinearMap := by
    rw [← hsp]; exact sub_mem (Submodule.subset_span ⟨t0, rfl⟩) hfV
  obtain ⟨v, hvE, hv⟩ := Submodule.mem_map.1 hhV
  have hv' : linearSubst g v = G' t0 - f := hv
  have hvl : v ∈ supportedLT mo R (mo.toSyn (π s0)) := by
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    have hvle : v ∈ supportedLE mo R (mo.toSyn (mo.degree v)) := mem_supportedLE_iff.2 fun α hα => mo.le_degree hα
    have hc := coeff_linearSubst_of_mem_supportedLE hg hmo hvle
    have hlt : mo.toSyn (mo.degree v) < mo.toSyn (π s0) := by
      refine mem_supportedLT_iff.1 hh _ (mem_support_iff.2 ?_)
      rw [← hv', hc]; exact mo.coeff_degree_ne_zero_iff.2 hv0
    exact mem_supportedLT_of_mem_supportedLE_of_lt hlt hvle
  have hqv : q (linearSubst g v) = 0 := by
    have h0 : q v = 0 := (reductionMap_eq_zero_iff h v).2 (by rw [← spanMap_eq_span_map_of_span_eq hs]; exact hvE)
    have := apply_sub_reductionMap_eq_zero (q.comp (linearSubst g).toLinearMap) (fun s hs' => hb s hs') hvl
    rwa [h0, sub_zero] at this
  have hW : reducedSubstitution G π R g s0 = q (G' t0) := by
    rw [hv', map_sub, sub_eq_zero] at hqv
    exact hqv.symm
  rw [hW, reductionMap_apply, coeff_sub, coeff_sum]
  refine O.sub_mem (hO' t0 β) (O.sum_mem fun s _ => ?_)
  rw [coeff_smul, smul_eq_mul, coeff_map]
  exact O.mul_mem (hO' t0 _) (hO _)

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end ReducedSubstitution

section CandidateCharacter

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem unipotentCoordinateTower_aeval_entries (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R)
    (c : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (T.S.map (aeval x))) c = aeval x (aeval (entries T.S) c) := by
  rw [comp_aeval_apply]; rfl

theorem unipotentCoordinateTower_matrix_map_zero (T : UnipotentCoordinateTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    T.S.map (aeval (0 : Fin n → R)) = 1 := by
  have e : (aeval (0 : Fin n → R)) = (Algebra.ofId κ R).comp (aeval (0 : Fin n → κ)) := by
    rw [comp_aeval]; congr 1; funext i; simp
  ext a l
  have := congrArg (fun M => M a l) T.zero
  simp only [Matrix.map_apply] at this ⊢
  rw [e, AlgHom.comp_apply, this]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

theorem unipotentCoordinateTower_isLowerUnitriangular (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) :
    IsLowerUnitriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [T.ut.1 a], fun a l h => by simp [T.ut.2 a l h]⟩

noncomputable def genericMatrix (κ : Type u) [Field κ] (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a l => X (a, l)

theorem genericMatrix_map_aeval_entries {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix κ m).map (aeval (entries g)) = g := by
  ext a l; simp [genericMatrix, entries]

noncomputable def candidateCharacter {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (s : Fin r)
    (β : Fin m →₀ ℕ) : MvPolynomial (Fin m × Fin m) κ :=
  (reducedSubstitution G π (MvPolynomial (Fin m × Fin m) κ) (genericMatrix κ m) s).coeff β

theorem aeval_entries_candidateCharacter {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r)
    (β : Fin m →₀ ℕ) : aeval (entries g) (candidateCharacter G π s β) = (reducedSubstitution G π R g s).coeff β := by
  have := reducedSubstitution_map (G := G) (π := π) (aeval (entries g)) (genericMatrix κ m) s
  rw [genericMatrix_map_aeval_entries] at this
  rw [this, coeff_map]; rfl

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end CandidateCharacter

section WoundReducedSubstitution

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem C_comp_algebraMap_separableClosure : (Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) : κ →+* Polynomial (SeparableClosure κ)) =
    algebraMap κ (Polynomial (SeparableClosure κ)) := by
  rfl

theorem unipotentCoordinateTower_map_coeff_zero_eq_one (T : UnipotentCoordinateTower κ m n) (x0 : Fin n → Polynomial (SeparableClosure κ))
    (hx : ∀ i, (x0 i).coeff 0 = 0) : (T.S.map (aeval x0)).map (fun f => f.coeff 0) = 1 := by
  let ev0 : Polynomial (SeparableClosure κ) →ₐ[κ] SeparableClosure κ :=
    (Polynomial.aeval (0 : SeparableClosure κ)).restrictScalars κ
  have hev : ∀ f, ev0 f = f.coeff 0 := fun f => by
    simp only [ev0, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.coeff_zero_eq_eval_zero]
  have e1 : (T.S.map (aeval x0)).map (fun f => f.coeff 0) =
      T.S.map (aeval (fun i => ev0 (x0 i))) := by
    ext a l
    simp only [Matrix.map_apply]
    rw [← hev, comp_aeval_apply]
  have e2 : (fun i => ev0 (x0 i)) = 0 := by
    funext i
    rw [hev, hx]
    rfl
  rw [e1, e2, unipotentCoordinateTower_matrix_map_zero]

theorem exists_reducedSubstitution_ne_zero_of_isWound {mo : MonomialOrder (Fin m)} {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ}
    {π : Fin r → Fin m →₀ ℕ} (h : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) (T : UnipotentCoordinateTower κ m n) (hn : 0 < n)
    (hWd : IsWound J) : ∃ s, reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  let i0 : Fin n := ⟨0, hn⟩
  let x0 : Fin n → Polynomial (SeparableClosure κ) := fun i => if i = i0 then Polynomial.X else 0
  have hstab : MemUnitriangularStabilizer (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J
      (T.S.map (aeval x0)) := by
    rw [C_comp_algebraMap_separableClosure]
    refine (memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero h hs (unipotentCoordinateTower_isLowerUnitriangular T x0)).2 fun s => ?_
    rw [reducedSubstitution_map, hall s, map_zero]
  have h1 := unipotentCoordinateTower_map_coeff_zero_eq_one T x0 fun i => by
    simp only [x0]
    split_ifs <;> simp
  have hγ := hWd _ hstab h1
  have hX : aeval (entries (T.S.map (aeval x0))) (T.ξ i0) = Polynomial.X := by
    rw [unipotentCoordinateTower_aeval_entries, T.retr, aeval_X]
    simp [x0]
  rw [hγ, ← unipotentCoordinateTower_matrix_map_zero T (Polynomial (SeparableClosure κ)), unipotentCoordinateTower_aeval_entries, T.retr, aeval_X] at hX
  exact Polynomial.X_ne_zero hX.symm

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

end WoundReducedSubstitution

section IntegralCharacterExistence

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem existsIntegralCharacterVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u} := by
  intro κ _ m n T J mo hmo hn hJ hWd
  classical
  obtain ⟨r, G, π, h, hs⟩ := exists_isReducedEchelon_span_eq (mo := mo) J hJ
  obtain ⟨s1, hs1⟩ := exists_reducedSubstitution_ne_zero_of_isWound h hs T hn hWd
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s => reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s ≠ 0)
    (fun s => mo.toSyn (π s)) ⟨s1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1⟩⟩
  have hWS0 : reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s0 ≠ 0 := (Finset.mem_filter.1 hs0).2
  have hlow' : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (s : Fin r),
      mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R (T.S.map (aeval x)) s = 0 := by
    intro R _ _ x s hs'
    have h0 : reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s = 0 := by
      by_contra hc
      exact absurd (hmin s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hs')
    rw [reducedSubstitution_map, h0, map_zero]
  refine ⟨candidateCharacter G π s0 (mo.degree (reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s0)), ?_, ?_, ?_, ?_⟩
  · intro R _ _ g hg g' hg'
    obtain ⟨x, rfl⟩ := hg
    obtain ⟨x', rfl⟩ := hg'
    rw [aeval_entries_candidateCharacter, aeval_entries_candidateCharacter, aeval_entries_candidateCharacter]
    refine coeff_reducedSubstitution_mul hmo h (unipotentCoordinateTower_isLowerUnitriangular T x) (unipotentCoordinateTower_isLowerUnitriangular T x') (hlow' R x') ?_
    rw [reducedSubstitution_map]
    exact map_mem_supportedLE _ (mem_supportedLE_iff.2 fun α hα => mo.le_degree hα)
  · rw [aeval_entries_candidateCharacter]
    exact mo.coeff_degree_ne_zero_iff.2 hWS0
  · intro R _ _ g hg hst
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_entries_candidateCharacter, (memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero h hs (unipotentCoordinateTower_isLowerUnitriangular T x)).1 hst s0, coeff_zero]
  · intro R _ _ O hO g hg hI
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_entries_candidateCharacter]
    exact coeff_mem_subring_of_hasIntegralMonicTriangularBasis hmo h hs O hO (unipotentCoordinateTower_isLowerUnitriangular T x) (hlow' R x) hI _

end Desingularization.LogResolution.AdditivePolynomials

end IntegralCharacterExistence
