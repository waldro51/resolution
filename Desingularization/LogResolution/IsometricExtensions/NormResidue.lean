module

public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
public import Desingularization.HahnEmbedding.LeadingTermGraph

@[expose] public section

section IsometricGraph

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂]

def IsIsometricGraph (A : Subfield E₁) (G : Subring (E₁ × E₂)) : Prop := ∀ z ∈ G, ‖z.1‖ = ‖z.2‖ ∧ z.1 ∈ A

lemma exists_ge_maximal (A : Subfield E₁) (G₀ : Subring (E₁ × E₂)) (h : IsIsometricGraph A G₀) :
    ∃ G, G₀ ≤ G ∧ Maximal (IsIsometricGraph A) G := by
  refine zorn_le_nonempty₀ {G | IsIsometricGraph A G} (fun c hc hch G hG => ⟨sSup c, fun z hz => ?_,
    fun G hG => le_sSup hG⟩) G₀ h
  obtain ⟨H, hH, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨G, hG⟩ hch.directedOn).mp hz
  exact hc hH z hz

def fstHom (G : Subring (E₁ × E₂)) : G →+* E₁ := (RingHom.fst E₁ E₂).comp G.subtype
def sndHom (G : Subring (E₁ × E₂)) : G →+* E₂ := (RingHom.snd E₁ E₂).comp G.subtype

lemma mem_of_maximal_of_norm_eval₂_eq {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) (b : E₁) (y : E₂)
    (hb : b ∈ A) (h : ∀ p : G[X], ‖p.eval₂ (fstHom G) b‖ = ‖p.eval₂ (sndHom G) y‖) : (b, y) ∈ G := by
  have h1 : IsIsometricGraph A (eval₂RingHom G.subtype (b, y)).range := by
    rintro _ ⟨p, rfl⟩
    have e1 := hom_eval₂ p G.subtype (RingHom.fst E₁ E₂) (b, y)
    have e2 := hom_eval₂ p G.subtype (RingHom.snd E₁ E₂) (b, y)
    simp only [RingHom.coe_fst, RingHom.coe_snd] at e1 e2
    change ‖(eval₂ G.subtype (b, y) p).1‖ = ‖(eval₂ G.subtype (b, y) p).2‖ ∧
      (eval₂ G.subtype (b, y) p).1 ∈ A
    rw [e1, e2]
    refine ⟨h p, ?_⟩
    · change p.eval₂ (fstHom G) b ∈ A
      rw [eval₂_eq_sum_range]
      refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ hb _)
      exact (hG.prop _ (p.coeff i).2).2
  have h2 : G ≤ (eval₂RingHom G.subtype (b, y)).range := fun z hz => ⟨C ⟨z, hz⟩, by simp⟩
  exact hG.le_of_ge h1 h2 ⟨X, by simp⟩

def fractions (G : Subring (E₁ × E₂)) : Subring (E₁ × E₂) where
  carrier := {z | ∃ s ∈ G, s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ z * s ∈ G}
  mul_mem' := by
    rintro a b ⟨s, hs, h1, h1', h2⟩ ⟨t, ht, h3, h3', h4⟩
    exact ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, mul_ne_zero h1' h3', by
      rw [mul_mul_mul_comm]; exact mul_mem h2 h4⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, one_ne_zero, by simpa using one_mem G⟩
  add_mem' := by
    rintro a b ⟨s, hs, h1, h1', h2⟩ ⟨t, ht, h3, h3', h4⟩
    refine ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, mul_ne_zero h1' h3', ?_⟩
    have : (a + b) * (s * t) = a * s * t + b * t * s := by ring
    rw [this]
    exact add_mem (mul_mem h2 ht) (mul_mem h4 hs)
  zero_mem' := ⟨1, one_mem _, one_ne_zero, one_ne_zero, by simpa using zero_mem G⟩
  neg_mem' := by
    rintro a ⟨s, hs, h1, h1', h2⟩
    exact ⟨s, hs, h1, h1', by rw [neg_mul]; exact neg_mem h2⟩

lemma snd_ne_zero_of_fst_ne_zero {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) {z : E₁ × E₂} (hz : z ∈ G)
    (h : z.1 ≠ 0) : z.2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ← (hG z hz).1, norm_ne_zero_iff]; exact h

lemma isField_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) : IsField G := by
  have h1 : IsIsometricGraph A (fractions G) := by
    rintro z ⟨s, hs, h1, h1', h2⟩
    have h3 := hG.prop s hs
    have h4 := hG.prop _ h2
    have e1 : z.1 = (z * s).1 * s.1⁻¹ := by simp [mul_inv_cancel_right₀ h1]
    have e2 : z.2 = (z * s).2 * s.2⁻¹ := by simp [mul_inv_cancel_right₀ h1']
    refine ⟨?_, ?_⟩
    · rw [e1, e2, norm_mul, norm_mul, norm_inv, norm_inv, h4.1, h3.1]
    · rw [e1]; exact Subfield.mul_mem _ h4.2 (Subfield.inv_mem _ h3.2)
  have h2 : G ≤ fractions G := fun z hz => ⟨1, one_mem _, one_ne_zero, one_ne_zero, by simpa using hz⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨a, ha⟩ h0
  have h3 := hG.prop a ha
  have h4 : a.1 ≠ 0 := by
    intro h
    apply h0
    have := h3.1
    rw [h, norm_zero, eq_comm, norm_eq_zero] at this
    exact Subtype.ext (Prod.ext h this)
  have h4' := snd_ne_zero_of_fst_ne_zero hG.prop ha h4
  have h5 : a * (a.1⁻¹, a.2⁻¹) = 1 := Prod.ext (mul_inv_cancel₀ h4) (mul_inv_cancel₀ h4')
  exact ⟨⟨(a.1⁻¹, a.2⁻¹), hG.le_of_ge h1 h2 ⟨a, ha, h4, h4', by
    rw [mul_comm, h5]; exact one_mem G⟩⟩, Subtype.ext h5⟩

lemma fstHom_injective {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) :
    Function.Injective (fstHom G) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, hz⟩ h
  have h2 := (hG z hz).1
  change z.1 = 0 at h
  rw [h, norm_zero, eq_comm, norm_eq_zero] at h2
  exact Subtype.ext (Prod.ext h h2)

lemma sndHom_injective {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) :
    Function.Injective (sndHom G) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, hz⟩ h
  have h2 := (hG z hz).1
  change z.2 = 0 at h
  rw [h, norm_zero, norm_eq_zero] at h2
  exact Subtype.ext (Prod.ext h2 h)

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end IsometricGraph

section NormOfRoots

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂]

noncomputable def comapAbsoluteValue {L : Type*} [Field L] (lh : L →+* E₁) : AbsoluteValue L ℝ where
  toFun z := ‖lh z‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (lh x) (lh y)

lemma exists_norm_eval₂_eq_of_isRoot_of_isComplete [IsUltrametricDist E₁] [IsAlgClosed E₂] {K : Type*} [Field K] (φ : K →+* E₁)
    (ψ : K →+* E₂) (hφψ : ∀ x, ‖φ x‖ = ‖ψ x‖) (hc : IsComplete (Set.range φ))
    (hnt : ∃ x, 1 < ‖φ x‖) (b : E₁) (f : K[X]) (hf : f ≠ 0) (hb : f.eval₂ φ b = 0) :
    ∃ y : E₂, ∀ p : K[X], ‖p.eval₂ φ b‖ = ‖p.eval₂ ψ y‖ := by
  letI nK : NormedField K := NormedField.induced K E₁ φ φ.injective
  letI : NontriviallyNormedField K :=
    { nK with non_trivial := by obtain ⟨x, hx⟩ := hnt; exact ⟨x, hx⟩ }
  haveI : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun x y => by
      change ‖φ (x + y)‖ ≤ max ‖φ x‖ ‖φ y‖
      rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  have hiso : Isometry φ := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; rfl
  haveI : CompleteSpace K := (completeSpace_iff_isComplete_range hiso.isUniformInducing).2 hc
  letI : Algebra K E₁ := φ.toAlgebra
  have hint : IsIntegral K b := by
    refine (isAlgebraic_iff_isIntegral).1 ⟨f, hf, ?_⟩
    rw [aeval_def]; exact hb
  set q := minpoly K b with hq
  haveI : Fact (Irreducible q) := ⟨minpoly.irreducible hint⟩
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  have hqb : q.eval₂ φ b = 0 := by
    have := minpoly.aeval K b
    rw [aeval_def] at this; exact this
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero ψ q
    (by rw [degree_eq_natDegree hq0]; exact_mod_cast (minpoly.natDegree_pos hint).ne')
  let l₁ : AdjoinRoot q →+* E₁ := AdjoinRoot.lift φ b hqb
  let l₂ : AdjoinRoot q →+* E₂ := AdjoinRoot.lift ψ y hy
  haveI : Module.Finite K (AdjoinRoot q) := (AdjoinRoot.powerBasis hq0).finite
  haveI : Algebra.IsAlgebraic K (AdjoinRoot q) := Algebra.IsAlgebraic.of_finite K _
  have e1 := spectralNorm_unique_field_norm_ext (K := K) (L := AdjoinRoot q) (f := comapAbsoluteValue l₁)
    (fun x => by
      change ‖l₁ (algebraMap K (AdjoinRoot q) x)‖ = ‖φ x‖
      simp [l₁, AdjoinRoot.algebraMap_eq])
  have e2 := spectralNorm_unique_field_norm_ext (K := K) (L := AdjoinRoot q)
    (f := comapAbsoluteValue (E₁ := E₂) l₂)
    (fun x => by
      change ‖l₂ (algebraMap K (AdjoinRoot q) x)‖ = ‖φ x‖
      simp [l₂, AdjoinRoot.algebraMap_eq, hφψ])
  refine ⟨y, fun p => ?_⟩
  have h1 := e1 (AdjoinRoot.mk q p)
  have h2 := e2 (AdjoinRoot.mk q p)
  change ‖l₁ (AdjoinRoot.mk q p)‖ = _ at h1
  change ‖l₂ (AdjoinRoot.mk q p)‖ = _ at h2
  simp only [l₁, l₂, AdjoinRoot.lift_mk] at h1 h2
  rw [h1, h2]

open Desingularization.AbsorbingWords.SphericallyCompleteRoots in
lemma norm_eq_one_of_isRoot_of_trivialNorm [IsUltrametricDist E₁] {K : Type*} [Field K] (φ : K →+* E₁)
    (htr : ∀ c, c ≠ 0 → ‖φ c‖ = 1) (z : E₁) (hz : z ≠ 0) (g : K[X]) (hg : g.Monic)
    (hgz : g.eval₂ φ z = 0) (h0 : g.coeff 0 ≠ 0) : ‖z‖ = 1 := by
  have hle : ∀ c, ‖φ c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (htr c hc).le
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e := hg.as_sum
  rw [e, eval₂_add, eval₂_finset_sum] at hgz
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at hgz
  set n := g.natDegree
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · exfalso
        rw [h'] at hgz; simp at hgz
      · exact ⟨n - 1, by omega⟩
    rw [hm, Finset.sum_range_succ'] at hgz
    simp only [pow_zero, mul_one] at hgz
    have h1 : ‖z ^ (m + 1) + ∑ i ∈ Finset.range m, φ (g.coeff (i + 1)) * z ^ (i + 1)‖ < 1 := by
      refine Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_add_lt_of_lt ?_ (Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_sum_lt _ _ one_pos fun i _ => ?_)
      · rw [norm_pow]; exact pow_lt_one₀ hz0.le h (by omega)
      · rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hle _)).trans_lt
          (pow_lt_one₀ hz0.le h (by omega))
    have h2 : ‖φ (g.coeff 0)‖ = 1 := htr _ h0
    have : φ (g.coeff 0) = -(z ^ (m + 1) + ∑ i ∈ Finset.range m, φ (g.coeff (i + 1)) * z ^ (i + 1)) := by
      linear_combination hgz
    rw [this, norm_neg] at h2
    linarith
  · exact h
  · exfalso
    have h1 : ‖∑ i ∈ Finset.range n, φ (g.coeff i) * z ^ i‖ < ‖z ^ n‖ := by
      refine Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_sum_lt _ _ (by rw [norm_pow]; exact pow_pos hz0 _) fun i hi => ?_
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (hle _)).trans_lt
        (pow_lt_pow_right₀ h (Finset.mem_range.1 hi))
    have : z ^ n = -∑ i ∈ Finset.range n, φ (g.coeff i) * z ^ i := by linear_combination hgz
    rw [this, norm_neg] at h1
    exact lt_irrefl _ h1

lemma norm_eval₂_eq_one_of_isIntegral_of_trivialNorm {E : Type*} [NormedField E] [IsUltrametricDist E] {K : Type*} [Field K]
    (χ : K →+* E) (w : E) (hw : @IsIntegral K E _ _ χ.toAlgebra w) (htrχ : ∀ c, c ≠ 0 → ‖χ c‖ = 1)
    (p : K[X]) (hp : p.eval₂ χ w ≠ 0) : ‖p.eval₂ χ w‖ = 1 := by
  letI : Algebra K E := χ.toAlgebra
  have hi : IsIntegral K (aeval w p) :=
    adjoin_le_integralClosure hw (Polynomial.aeval_mem_adjoin_singleton K w)
  have ha : aeval w p = p.eval₂ χ w := by rw [aeval_def]; rfl
  rw [ha] at hi
  have hm := minpoly.aeval K (p.eval₂ χ w)
  rw [aeval_def] at hm
  exact norm_eq_one_of_isRoot_of_trivialNorm χ htrχ _ hp _ (minpoly.monic hi) hm (minpoly.coeff_zero_ne_zero hi hp)

lemma exists_norm_eval₂_eq_of_isRoot_of_trivialNorm [IsUltrametricDist E₁] [IsUltrametricDist E₂] [IsAlgClosed E₂] {K : Type*}
    [Field K] (φ : K →+* E₁) (ψ : K →+* E₂) (hφψ : ∀ x, ‖φ x‖ = ‖ψ x‖)
    (htr : ∀ c, c ≠ 0 → ‖φ c‖ = 1) (b : E₁) (f : K[X]) (hf : f ≠ 0) (hb : f.eval₂ φ b = 0) :
    ∃ y : E₂, ∀ p : K[X], ‖p.eval₂ φ b‖ = ‖p.eval₂ ψ y‖ := by
  letI : Algebra K E₁ := φ.toAlgebra
  letI : Algebra K E₂ := ψ.toAlgebra
  have hint : IsIntegral K b := by
    refine (isAlgebraic_iff_isIntegral).1 ⟨f, hf, ?_⟩
    rw [aeval_def]; exact hb
  set q := minpoly K b with hq
  have hirr : Irreducible q := minpoly.irreducible hint
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero ψ q
    (by rw [degree_eq_natDegree hq0]; exact_mod_cast (minpoly.natDegree_pos hint).ne')
  have hy' : aeval y q = 0 := by rw [aeval_def]; exact hy
  have hqy : q = minpoly K y := minpoly.eq_of_irreducible_of_monic hirr hy' (minpoly.monic hint)
  have hinty : IsIntegral K y := by
    by_contra hc
    rw [minpoly.eq_zero hc] at hqy
    exact hq0 hqy
  have htr2 : ∀ c, c ≠ 0 → ‖ψ c‖ = 1 := fun c hc => (hφψ c) ▸ htr c hc
  refine ⟨y, fun p => ?_⟩
  have hqb' : q.eval₂ φ b = 0 := by
    have := minpoly.aeval K b
    rw [aeval_def] at this; exact this
  by_cases hp : p.eval₂ φ b = 0
  · have : q ∣ p := minpoly.dvd K b (by rw [aeval_def]; exact hp)
    obtain ⟨r, rfl⟩ := this
    rw [eval₂_mul, eval₂_mul, hy, hqb', zero_mul, zero_mul, norm_zero, norm_zero]
  · have hp' : p.eval₂ ψ y ≠ 0 := by
      intro h
      have : q ∣ p := by rw [hqy]; exact minpoly.dvd K y (by rw [aeval_def]; exact h)
      obtain ⟨r, rfl⟩ := this
      rw [eval₂_mul, hqb', zero_mul] at hp
      exact hp rfl
    rw [norm_eval₂_eq_one_of_isIntegral_of_trivialNorm φ b hint htr p hp, norm_eval₂_eq_one_of_isIntegral_of_trivialNorm ψ y hinty htr2 p hp']

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end NormOfRoots

section MaximalIsometricGraph

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

lemma norm_fstHom_sub_eq_norm_sndHom_sub {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) (c d : G) :
    ‖fstHom G c - fstHom G d‖ = ‖sndHom G c - sndHom G d‖ := by
  rw [← map_sub, ← map_sub]; exact (hG _ (c - d).2).1

lemma norm_fstHom_eq_norm_sndHom {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) (c : G) :
    ‖fstHom G c‖ = ‖sndHom G c‖ := (hG _ c.2).1

lemma isComplete_range_fstHom_of_maximal [CompleteSpace E₁] [CompleteSpace E₂] {A : Subfield E₁}
    (hA : IsClosed (A : Set E₁)) {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) :
    IsComplete (Set.range (fstHom G)) := by
  let S : Set (E₁ × E₂) := {z | ‖z.1‖ = ‖z.2‖} ∩ {z | z.1 ∈ A}
  have hS : IsClosed S := (isClosed_eq (continuous_norm.comp continuous_fst)
    (continuous_norm.comp continuous_snd)).inter (hA.preimage continuous_fst)
  have h1 : IsIsometricGraph A G.topologicalClosure := by
    intro z hz
    have : z ∈ S := closure_minimal (fun w hw => hG.prop w hw) hS hz
    exact this
  have h2 := hG.le_of_ge h1 (Subring.le_topologicalClosure G)
  have hcl : IsClosed (G : Set (E₁ × E₂)) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    exact h2 hz
  haveI : CompleteSpace G := hcl.completeSpace_coe
  have hiso : Isometry (fstHom G) := Isometry.of_dist_eq fun c d => by
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have := norm_fstHom_sub_eq_norm_sndHom_sub hG.prop c d
    simp only [fstHom, sndHom, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype,
      RingHom.coe_fst, RingHom.coe_snd] at this ⊢
    rw [← this, max_self]
  exact hiso.isUniformInducing.isComplete_range

lemma norm_eval₂_eq_of_distinct_norm_terms {K : Type*} [CommRing K] (φ : K →+* E₁) (ψ : K →+* E₂)
    (h : ∀ c, ‖φ c‖ = ‖ψ c‖) (b : E₁) (y : E₂) (hby : ‖b‖ = ‖y‖) (p : K[X])
    (hd : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j →
      ‖φ (p.coeff i) * b ^ i‖ ≠ ‖φ (p.coeff j) * b ^ j‖) :
    ‖p.eval₂ φ b‖ = ‖p.eval₂ ψ y‖ := by
  have e : ∀ i, ‖φ (p.coeff i) * b ^ i‖₊ = ‖ψ (p.coeff i) * y ^ i‖₊ := fun i => by
    rw [← NNReal.coe_inj]; simp [h, hby]
  rw [eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← coe_nnnorm,
    ← coe_nnnorm, IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne,
    IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne]
  · simp only [e]
  · intro i hi j hj hij
    rw [← e, ← e]
    intro hh
    exact hd i hi j hj hij (by rw [← coe_nnnorm, hh, coe_nnnorm])
  · intro i hi j hj hij hh
    exact hd i hi j hj hij (by rw [← coe_nnnorm, hh, coe_nnnorm])

lemma exists_pow_norm_eq_norm_fstHom_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) (b : E₁)
    (hbA : b ∈ A) (hb : b ≠ 0) (y : E₂) (hy : ‖y‖ = ‖b‖) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : G, ‖b‖ ^ n = ‖fstHom G c‖ := by
  letI : Field G := (isField_of_maximal hG).toField
  by_contra hc
  push Not at hc
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hmem : (b, y) ∈ G := mem_of_maximal_of_norm_eval₂_eq hG b y hbA fun p => by
    refine norm_eval₂_eq_of_distinct_norm_terms _ _ (norm_fstHom_eq_norm_sndHom hG.prop) b y hy.symm p fun i hi j hj hij hh => ?_
    have hi' : p.coeff i ≠ 0 := mem_support_iff.1 hi
    have hj' : p.coeff j ≠ 0 := mem_support_iff.1 hj
    have hfi : ‖fstHom G (p.coeff i)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact fun h0 => hi' (fstHom_injective hG.prop (by rw [h0, map_zero]))
    have hfj : ‖fstHom G (p.coeff j)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact fun h0 => hj' (fstHom_injective hG.prop (by rw [h0, map_zero]))
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at hh
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · apply hc (j - i) (by omega) (p.coeff i / p.coeff j)
      rw [map_div₀, norm_div, eq_div_iff hfj]
      apply mul_right_cancel₀ (pow_ne_zero i hb0.ne')
      rw [hh, mul_right_comm, pow_sub_mul_pow _ hlt.le, mul_comm]
    · apply hc (i - j) (by omega) (p.coeff j / p.coeff i)
      rw [map_div₀, norm_div, eq_div_iff hfi]
      apply mul_right_cancel₀ (pow_ne_zero j hb0.ne')
      rw [← hh, mul_right_comm, pow_sub_mul_pow _ hlt.le, mul_comm]
  exact hc 1 one_pos ⟨_, hmem⟩ (by simp [fstHom])

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end MaximalIsometricGraph

section RelativelyAlgClosed

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

def IsRelativelyAlgClosed (A : Subfield E₁) : Prop :=
  ∀ x : E₁, ∀ q : E₁[X], q ≠ 0 → (∀ i, q.coeff i ∈ A) → q.eval x = 0 → x ∈ A

lemma exists_isRoot_of_maximal [CompleteSpace E₁] [CompleteSpace E₂] [IsAlgClosed E₁] [IsAlgClosed E₂]
    {A : Subfield E₁} (hA : IsClosed (A : Set E₁)) (hAalg : IsRelativelyAlgClosed A)
    {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) (p : G[X]) (hp : 0 < p.natDegree) :
    ∃ c : G, p.IsRoot c := by
  letI : Field G := (isField_of_maximal hG).toField
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eval₂_eq_zero (fstHom G) p
    (by rw [degree_eq_natDegree hp0]; exact_mod_cast hp.ne')
  by_cases hr : ∃ c, fstHom G c = b
  · obtain ⟨c, rfl⟩ := hr
    refine ⟨c, ?_⟩
    apply fstHom_injective hG.prop
    rw [map_zero, ← hb, eval₂_at_apply]
  · exfalso
    have hbA : b ∈ A := hAalg b (p.map (fstHom G)) ((Polynomial.map_ne_zero_iff (fstHom G).injective).2 hp0)
      (fun i => by rw [coeff_map]; exact (hG.prop _ (p.coeff i).2).2) (by rw [eval_map]; exact hb)
    have hy : ∃ y : E₂, ∀ q : G[X], ‖q.eval₂ (fstHom G) b‖ = ‖q.eval₂ (sndHom G) y‖ := by
      by_cases hnt : ∃ x : G, 1 < ‖fstHom G x‖
      · exact exists_norm_eval₂_eq_of_isRoot_of_isComplete (fstHom G) (sndHom G) (norm_fstHom_eq_norm_sndHom hG.prop) (isComplete_range_fstHom_of_maximal hA hG) hnt b p hp0 hb
      · push Not at hnt
        refine exists_norm_eval₂_eq_of_isRoot_of_trivialNorm (fstHom G) (sndHom G) (norm_fstHom_eq_norm_sndHom hG.prop) (fun c hc => ?_) b p hp0 hb
        have hpos : 0 < ‖fstHom G c‖ := norm_pos_iff.2 ((map_ne_zero (fstHom G)).2 hc)
        apply le_antisymm (hnt c)
        have := hnt c⁻¹
        rw [map_inv₀, norm_inv] at this
        exact (inv_le_one₀ hpos).1 this
    obtain ⟨y, hy⟩ := hy
    exact hr ⟨⟨_, mem_of_maximal_of_norm_eval₂_eq hG b y hbA hy⟩, rfl⟩

lemma norm_eval₂_eq_of_norm_sub_eq {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (b : E₁) (y : E₂)
    (h : ∀ c : G, ‖b - fstHom G c‖ = ‖y - sndHom G c‖) :
    ∀ p : G[X], ‖p.eval₂ (fstHom G) b‖ = ‖p.eval₂ (sndHom G) y‖ := by
  intro p
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [eq_C_of_natDegree_eq_zero hn]
    simp only [eval₂_C]
    exact norm_fstHom_eq_norm_sndHom hG _
  · obtain ⟨c, hc⟩ := hroot p (hn ▸ hpos)
    set q := p /ₘ (X - C c) with hq
    have e : (X - C c) * q = p := mul_divByMonic_eq_iff_isRoot.2 hc
    have hq0 : q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e
      rw [← e, natDegree_zero] at hn
      omega
    have hdeg := (monic_X_sub_C c).natDegree_mul' hq0
    rw [e, natDegree_X_sub_C] at hdeg
    rw [← e, eval₂_mul, eval₂_mul, norm_mul, norm_mul]
    simp only [eval₂_sub, eval₂_X, eval₂_C]
    rw [h c, ih _ (by omega) q rfl]

lemma false_of_maximal_of_no_best_approximation {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hS : Desingularization.AbsorbingWords.SphericallyComplete E₂)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (b : E₁) (hbA : b ∈ A)
    (h : ∀ c : G, ∃ c' : G, ‖b - fstHom G c'‖ < ‖b - fstHom G c‖) : False := by
  have key : ∀ c d : G, ‖b - fstHom G c‖ ≤ ‖b - fstHom G d‖ → ‖sndHom G c - sndHom G d‖ ≤ ‖b - fstHom G d‖ :=
    fun c d hcd => by
      rw [← norm_fstHom_sub_eq_norm_sndHom_sub hG.prop]
      have : fstHom G c - fstHom G d = (b - fstHom G d) - (b - fstHom G c) := by ring
      rw [this, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]; exact max_le le_rfl hcd
  obtain ⟨y, hy⟩ := hS (Set.range fun c : G => (sndHom G c, ‖b - fstHom G c‖)) (Set.range_nonempty _) (by
    rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    rcases le_total ‖b - fstHom G c‖ ‖b - fstHom G d‖ with hcd | hcd
    · exact ⟨sndHom G c, Metric.mem_closedBall_self (norm_nonneg _), by
        rw [mem_closedBall_iff_norm]; exact key c d hcd⟩
    · exact ⟨sndHom G d, by rw [mem_closedBall_iff_norm]; exact key d c hcd,
        Metric.mem_closedBall_self (norm_nonneg _)⟩)
  have hy' : ∀ c, ‖y - sndHom G c‖ ≤ ‖b - fstHom G c‖ := fun c => by
    have := Set.mem_iInter₂.mp hy _ ⟨c, rfl⟩
    rwa [mem_closedBall_iff_norm] at this
  have heq : ∀ c, ‖b - fstHom G c‖ = ‖y - sndHom G c‖ := fun c => by
    obtain ⟨c', hc'⟩ := h c
    have h1 : ‖sndHom G c' - sndHom G c‖ = ‖b - fstHom G c‖ := by
      rw [← norm_fstHom_sub_eq_norm_sndHom_sub hG.prop]
      have : fstHom G c' - fstHom G c = (b - fstHom G c) + -(b - fstHom G c') := by ring
      rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact hc'.ne'), norm_neg, max_eq_left hc'.le]
    have : y - sndHom G c = (y - sndHom G c') + (sndHom G c' - sndHom G c) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [h1]; exact ((hy' c').trans_lt hc').ne), h1,
      max_eq_right ((hy' c').trans hc'.le)]
  have hmem := mem_of_maximal_of_norm_eval₂_eq hG b y hbA (norm_eval₂_eq_of_norm_sub_eq hG.prop hroot b y heq)
  obtain ⟨c', hc'⟩ := h ⟨_, hmem⟩
  have : ‖b - fstHom G ⟨_, hmem⟩‖ = 0 := by simp [fstHom]
  rw [this] at hc'
  exact (norm_nonneg _).not_gt hc'

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end RelativelyAlgClosed

section MaximalGraphValues

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

lemma exists_norm_fstHom_eq_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c)
    (hval : ∀ b ∈ A, b ≠ 0 → ∃ y : E₂, ‖y‖ = ‖b‖) (x : E₁) (hx : x ∈ A) (hx0 : x ≠ 0) :
    ∃ c : G, ‖fstHom G c‖ = ‖x‖ := by
  obtain ⟨y, hy⟩ := hval x hx hx0
  obtain ⟨n, hn, c, hc⟩ := exists_pow_norm_eq_norm_fstHom_of_maximal hG x hx hx0 y hy
  obtain ⟨d, hd⟩ := hroot (X ^ n - C c) (by rw [natDegree_X_pow_sub_C]; exact hn)
  refine ⟨d, ?_⟩
  have hdc : d ^ n = c := by
    have h := hd
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    exact h
  rw [← hdc, map_pow, norm_pow] at hc
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').1 hc.symm

lemma norm_sub_eq_max_of_norm_eq_one {E : Type*} [NormedField E] [IsUltrametricDist E] (w z : E) (hw : ‖w‖ = 1)
    (hwz : 1 ≤ ‖w - z‖) : ‖w - z‖ = max 1 ‖z‖ := by
  rcases lt_or_ge 1 ‖z‖ with h | h
  · rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hw]; exact h.ne), norm_neg, hw]
  · rw [max_eq_left h]
    refine le_antisymm ?_ hwz
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg, hw]
    exact max_le le_rfl h

lemma false_of_maximal_of_one_le_norm_sub {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : E₁) (huA : u ∈ A)
    (hu : ‖u‖ = 1) (hu' : ∀ c : G, 1 ≤ ‖u - fstHom G c‖) (y : E₂) (hy : ‖y‖ = 1)
    (hy' : ∀ c : G, 1 ≤ ‖y - sndHom G c‖) : False := by
  have heq : ∀ c : G, ‖u - fstHom G c‖ = ‖y - sndHom G c‖ := fun c => by
    rw [norm_sub_eq_max_of_norm_eq_one u _ hu (hu' c), norm_sub_eq_max_of_norm_eq_one y _ hy (hy' c), norm_fstHom_eq_norm_sndHom hG.prop]
  have hmem := mem_of_maximal_of_norm_eval₂_eq hG u y huA (norm_eval₂_eq_of_norm_sub_eq hG.prop hroot u y heq)
  have h1 := hu' ⟨_, hmem⟩
  simp [fstHom] at h1
  linarith

lemma exists_fstHom_eq_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hS : Desingularization.AbsorbingWords.SphericallyComplete E₂)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c)
    (hval : ∀ b ∈ A, b ≠ 0 → ∃ y : E₂, ‖y‖ = ‖b‖)
    (hres : ∀ u ∈ A, ‖u‖ = 1 → ∃ c : G, ‖u - fstHom G c‖ < 1) (b : E₁) (hb : b ∈ A) :
    ∃ c : G, fstHom G c = b := by
  letI : Field G := (isField_of_maximal hG).toField
  by_contra hne
  push Not at hne
  refine false_of_maximal_of_no_best_approximation hG hS hroot b hb fun c => ?_
  have hx0 : b - fstHom G c ≠ 0 := sub_ne_zero.2 (hne c).symm
  have hxA : b - fstHom G c ∈ A := Subfield.sub_mem _ hb (hG.prop _ c.2).2
  obtain ⟨e, he⟩ := exists_norm_fstHom_eq_of_maximal hG hroot hval _ hxA hx0
  have he0 : fstHom G e ≠ 0 := by rw [← norm_ne_zero_iff, he, norm_ne_zero_iff]; exact hx0
  have hpos : 0 < ‖fstHom G e‖ := norm_pos_iff.2 he0
  obtain ⟨d, hd⟩ := hres ((b - fstHom G c) / fstHom G e) (Subfield.div_mem _ hxA (hG.prop _ e.2).2)
    (by rw [norm_div, he, div_self (by rw [← he]; exact hpos.ne')])
  refine ⟨c + e * d, ?_⟩
  have hrw : b - fstHom G (c + e * d) = fstHom G e * ((b - fstHom G c) / fstHom G e - fstHom G d) := by
    rw [map_add, map_mul]; field_simp; ring
  rw [hrw, norm_mul, he]
  calc ‖b - fstHom G c‖ * ‖(b - fstHom G c) / fstHom G e - fstHom G d‖ < ‖b - fstHom G c‖ * 1 :=
        mul_lt_mul_of_pos_left hd (by rw [← he]; exact hpos)
    _ = _ := mul_one _

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end MaximalGraphValues

section NormResidue

open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type*} [NormedField P] [IsUltrametricDist P]

lemma mem_valuationSubring_iff {x : P} : x ∈ (NormedField.valuation (K := P)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  rfl

lemma isUnit_valuationSubring_iff_norm_eq_one (a : (NormedField.valuation (K := P)).valuationSubring) :
    IsUnit a ↔ ‖(a : P)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring_iff.1 w.val.2
    have h2 := mem_valuationSubring_iff.1 w.inv.2
    have h3 : (w.val : P) * (w.inv : P) = 1 := by
      have := congrArg Subtype.val w.val_inv
      rwa [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    refine le_antisymm h1 ?_
    by_contra h
    rw [not_le] at h
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h h2
    linarith
  · intro h
    have h0 : (a : P) ≠ 0 := by rw [← norm_ne_zero_iff, h]; exact one_ne_zero
    have hi : (a : P)⁻¹ ∈ (NormedField.valuation (K := P)).valuationSubring :=
      mem_valuationSubring_iff.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (by simp [h0])⟩

lemma residue_valuationSubring_eq_zero_iff (a : (NormedField.valuation (K := P)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : P)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring_iff_norm_eq_one]
  have := mem_valuationSubring_iff.1 a.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; linarith

noncomputable def residue (x : P) : Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff.2 h⟩ else 0

lemma residue_def {x : P} (h : ‖x‖ ≤ 1) : residue x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff.2 h⟩ := by
  simp [residue, h]

lemma norm_add_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma norm_mul_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

lemma residue_add {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  rw [residue_def hx, residue_def hy, residue_def (norm_add_le_one hx hy), ← map_add]; rfl

lemma residue_mul {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  rw [residue_def hx, residue_def hy, residue_def (norm_mul_le_one hx hy), ← map_mul]; rfl

lemma residue_neg {x : P} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  rw [residue_def hx, residue_def (by rwa [norm_neg]), ← map_neg]; rfl

lemma residue_one : residue (1 : P) = 1 := by
  rw [residue_def (by simp), ← map_one (IsLocalRing.residue _)]; rfl

lemma residue_zero : residue (0 : P) = 0 := by
  rw [residue_def (by simp), ← map_zero (IsLocalRing.residue _)]; rfl

lemma residue_pow {x : P} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih,
      pow_succ]

lemma residue_eq_zero_iff {x : P} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_def hx, residue_valuationSubring_eq_zero_iff]

lemma residue_eq_residue_iff {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  have hny : ‖-y‖ ≤ 1 := by rwa [norm_neg]
  rw [← sub_eq_zero, sub_eq_add_neg, ← residue_neg hy, ← residue_add hx hny, ← sub_eq_add_neg,
    residue_eq_zero_iff (by rw [sub_eq_add_neg]; exact norm_add_le_one hx hny)]

lemma exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P) : ∃ x : P, ‖x‖ ≤ 1 ∧ residue x = r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨a, mem_valuationSubring_iff.1 a.2, by rw [residue_def (mem_valuationSubring_iff.1 a.2)]⟩

lemma norm_eq_one_of_residue_ne_zero {x : P} (hx : ‖x‖ ≤ 1) (h : residue x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun h' => h ((residue_eq_zero_iff hx).2 h'))

lemma residue_inv {x : P} (hx : ‖x‖ = 1) : residue x⁻¹ = (residue x)⁻¹ := by
  have h0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; exact one_ne_zero
  have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have : residue x * residue x⁻¹ = 1 := by rw [← residue_mul hx.le hi, mul_inv_cancel₀ h0, residue_one]
  exact (eq_inv_of_mul_eq_one_right this)

noncomputable def residueFieldOfImage {K : Type*} [Field K] (φ : K →+* P) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P) where
  carrier := {r | ∃ c : K, ‖φ c‖ ≤ 1 ∧ residue (φ c) = r}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact norm_mul_le_one ha hb, by rw [map_mul, residue_mul ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, residue_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact norm_add_le_one ha hb, by rw [map_add, residue_add ha hb]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, residue_zero]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [map_neg, norm_neg], by rw [map_neg, residue_neg ha]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h : residue (φ a) = 0
    · exact ⟨0, by simp, by rw [h, inv_zero, map_zero, residue_zero]⟩
    · have h1 := norm_eq_one_of_residue_ne_zero ha h
      exact ⟨a⁻¹, by rw [map_inv₀, norm_inv, h1, inv_one], by rw [map_inv₀, residue_inv h1]⟩

lemma mem_residueFieldOfImage_iff {K : Type*} [Field K] (φ : K →+* P) (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P) :
    r ∈ residueFieldOfImage φ ↔ ∃ c : K, ‖φ c‖ ≤ 1 ∧ residue (φ c) = r := Iff.rfl

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

end NormResidue
