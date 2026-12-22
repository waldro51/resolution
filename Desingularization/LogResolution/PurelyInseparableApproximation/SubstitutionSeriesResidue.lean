module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TotalDegreeTruncation
public import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section MonomialProductIndependence

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section

lemma linearIndependent_map_mvPowerSeries {K L : Type*} [Field K] [Field L] (φ : K →+* L) {ι σ : Type*}
    (v : ι → MvPowerSeries σ K) (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => MvPowerSeries.map φ (v i)) := by
  classical
  let _ : Algebra K L := φ.toAlgebra
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  let W : Submodule K L := Submodule.span K (g '' (s : Set ι))
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K ((s.finite_toSet).image g)
  let b := Module.finBasis K W
  have hmem : ∀ i ∈ s, g i ∈ W := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  let c : ι → Fin (Module.finrank K W) → K := fun i β =>
    if h : i ∈ s then b.repr ⟨g i, hmem i h⟩ β else 0
  have hgc : ∀ i ∈ s, g i = ∑ β, φ (c i β) * (b β : L) := fun i hi => by
    have h1 := b.sum_repr ⟨g i, hmem i hi⟩
    have h2 := congrArg (Subtype.val) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [c, dif_pos hi, Algebra.smul_def]
    rfl
  have hbli : LinearIndependent K (fun β => (b β : L)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hd : ∀ β J, ∑ i ∈ s, c i β * coeff J (v i) = 0 := by
    intro β J
    have hJ := congrArg (coeff J) hg
    simp only [map_sum, coeff_smul, coeff_map, map_zero] at hJ
    have e : ∑ i ∈ s, g i * φ (coeff J (v i)) =
        ∑ β', φ (∑ i ∈ s, c i β' * coeff J (v i)) * (b β' : L) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hgc i hi]]
      simp only [Finset.sum_mul, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e] at hJ
    have := Fintype.linearIndependent_iff.1 hbli (fun β' => ∑ i ∈ s, c i β' * coeff J (v i))
      (by rw [← hJ]; simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra])
    exact this β
  have hc0 : ∀ β, ∀ i ∈ s, c i β = 0 := fun β =>
    hv s (fun i => c i β) (by ext J; simp [hd β J])
  rw [hgc i hi]
  simp [hc0 _ i hi]

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {σ : Type}

def liftToIntegers (f : MvPowerSeries σ F) (hf : IsIntegralSeries f) : MvPowerSeries σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) :=
  fun J => ⟨coeff J f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hf J)⟩

lemma map_liftToIntegers (f : MvPowerSeries σ F) (hf : IsIntegralSeries f) :
    MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype (liftToIntegers f hf) = f := by
  ext J; rw [coeff_map]; rfl

noncomputable def polynomialLiftToIntegers {m : ℕ} (G : MvPolynomial (Fin m) F) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) :=
  ∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hG I)⟩

lemma map_polynomialLiftToIntegers {m : ℕ} (G : MvPolynomial (Fin m) F) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype (polynomialLiftToIntegers G hG) = G := by
  rw [polynomialLiftToIntegers, map_sum]
  simp only [MvPolynomial.map_monomial]
  conv_rhs => rw [G.as_sum]
  rfl

lemma map_aeval_mvPowerSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (Y : Fin m → MvPowerSeries σ R) (G0 : MvPolynomial (Fin m) R) :
    MvPowerSeries.map f (MvPolynomial.aeval Y G0) =
      MvPolynomial.aeval (fun l => MvPowerSeries.map f (Y l)) (MvPolynomial.map f G0) := by
  induction G0 using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
      MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]

noncomputable def monomialProd {R : Type*} [CommRing R] {m : ℕ} (Y : Fin m → MvPowerSeries σ R)
    (I : Fin m →₀ ℕ) : MvPowerSeries σ R := ∏ l, Y l ^ I l

lemma aeval_eq_sum_monomialProd {R : Type*} [CommRing R] {m : ℕ} (Y : Fin m → MvPowerSeries σ R)
    (G : MvPolynomial (Fin m) R) :
    MvPolynomial.aeval Y G = ∑ I ∈ G.support, AddMonoidAlgebra.coeff G I • monomialProd Y I := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Algebra.smul_def]; rfl

lemma aeval_ne_zero_of_linearIndependent {R : Type*} [CommRing R] {m : ℕ} {Y : Fin m → MvPowerSeries σ R}
    (hY : LinearIndependent R (monomialProd Y)) {G : MvPolynomial (Fin m) R} (hG : G ≠ 0) :
    MvPolynomial.aeval Y G ≠ 0 := by
  intro h
  rw [aeval_eq_sum_monomialProd] at h
  have := linearIndependent_iff'.1 hY G.support (fun I => AddMonoidAlgebra.coeff G I) h
  apply hG
  ext I
  by_cases hI : I ∈ G.support
  · rw [this I hI, MvPolynomial.coeff_zero, Finsupp.zero_apply]
  · rw [MvPolynomial.notMem_support_iff.1 hI, MvPolynomial.coeff_zero, Finsupp.zero_apply]

lemma isIntegralSeries_add {f g : MvPowerSeries σ F} (hf : IsIntegralSeries f) (hg : IsIntegralSeries g) : IsIntegralSeries (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegralSeries_aeval {m : ℕ} {y : Fin m → MvPowerSeries σ F} (hy : ∀ l, IsIntegralSeries (y l))
    (G : MvPolynomial (Fin m) F) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) : IsIntegralSeries (MvPolynomial.aeval y G) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  intro J
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => ?_
  have h1 : IsIntegralSeries (algebraMap F (MvPowerSeries σ F) (G.coeff I)) := fun K => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, coeff_C]; split_ifs
    · exact hG I
    · simp
  exact isIntegralSeries_mul h1 (isIntegralSeries_prod _ _ fun l => isIntegralSeries_pow (hy l) _) J

lemma exists_norm_coeff_eq_one {m : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hR : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hI : IsIntegralSeries f)
    (h1 : 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) : ∃ J, ‖coeff J f‖ = 1 := by
  classical
  by_contra hne
  push Not at hne
  have hlt : ∀ J, ‖coeff J f‖ < 1 := fun J => lt_of_le_of_ne (hI J) (hne J)
  obtain ⟨δ, hδ1, hδ⟩ : ∃ δ : ℝ, δ < 1 ∧ ∀ J, ‖coeff J f‖ ≤ δ := by
    set S := (hR (1 / 2) (by norm_num)).toFinset
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1 / 2, by norm_num, fun J => ?_⟩
      by_contra h; push Not at h
      have : J ∈ S := by
        simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact h.le
      rw [hS] at this; simp at this
    · obtain ⟨J₀, hJ₀, hmax⟩ := S.exists_max_image (fun J => ‖coeff J f‖) hS
      refine ⟨max (1 / 2) ‖coeff J₀ f‖, max_lt (by norm_num) (hlt J₀), fun J => ?_⟩
      by_cases h : 1 / 2 ≤ ‖coeff J f‖
      · exact le_max_of_le_right
          (hmax J (by simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact h))
      · push Not at h; exact le_max_of_le_left h.le
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (le_trans (norm_nonneg _) (hδ 0)) hδ
  linarith

end

section
variable {σ : Type}

lemma linearIndependent_monomialProd_of_aeval {R : Type*} [CommRing R] {m : ℕ} {Y : Fin m → MvPowerSeries σ R}
    (h : ∀ G : MvPolynomial (Fin m) R, MvPolynomial.aeval Y G = 0 → G = 0) :
    LinearIndependent R (monomialProd Y) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg I hI
  set G : MvPolynomial (Fin m) R := ∑ J ∈ s, MvPolynomial.monomial J (g J)
  have hG : MvPolynomial.aeval Y G = 0 := by
    rw [← hg]
    simp only [G, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Algebra.smul_def, monomialProd, Finsupp.prod_pow]
  have h0 := congrArg (AddMonoidAlgebra.coeff · I) (h G hG)
  simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    if_pos hI, MvPolynomial.coeff_zero, Finsupp.zero_apply] at h0
  exact h0

variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)

noncomputable def integersMap : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q :=
  i.restrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) fun x hx => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 hx)

lemma isLocalHom_integersMap : IsLocalHom (integersMap i hi) :=
  ⟨fun a ha => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff a).2 (by rw [← hi]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff _).1 ha)⟩

include hi in
theorem norm_coeff_le_supNorm_aeval_map {m : ℕ} (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hyI : ∀ l, IsIntegralSeries (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (G : MvPolynomial (Fin m) Q) (I : Fin m →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => MvPowerSeries.map i (y l)) G) := by
  classical
  have := isLocalHom_integersMap i hi
  set resP := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
  set resQ := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)
  set Yl : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := fun l => liftToIntegers (y l) (hyI l)
  set yb : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
    fun l => MvPowerSeries.map resP (Yl l)
  have linP : LinearIndependent (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (monomialProd yb) := by
    refine linearIndependent_monomialProd_of_aeval fun Gb hGb => ?_
    by_contra hne
    obtain ⟨G0, hG0⟩ :=
      MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) Gb
    obtain ⟨I₁, hI₁⟩ := MvPolynomial.ne_zero_iff.1 hne
    set G1 := MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G0
    have hc : ∀ J, AddMonoidAlgebra.coeff G1 J = ((AddMonoidAlgebra.coeff G0 J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) := fun J => by
      rw [MvPolynomial.coeff_map]; rfl
    have hG1 : ‖AddMonoidAlgebra.coeff G1 I₁‖ = 1 := by
      rw [hc, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one]
      rw [← hG0, MvPolynomial.coeff_map] at hI₁; exact hI₁
    have hsup := hind G1 I₁
    rw [hG1] at hsup
    have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G1) := Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_aeval hyR G1
    have hI : IsIntegralSeries (MvPolynomial.aeval y G1) :=
      isIntegralSeries_aeval hyI G1 fun J => by rw [hc]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (AddMonoidAlgebra.coeff G0 J).2
    obtain ⟨J, hJ⟩ := exists_norm_coeff_eq_one hR hI hsup
    have e1 : MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (MvPolynomial.aeval Yl G0) =
        MvPolynomial.aeval y G1 := by
      rw [map_aeval_mvPowerSeries]; simp only [Yl, map_liftToIntegers]; rfl
    have e2 : MvPowerSeries.map resP (MvPolynomial.aeval Yl G0) = 0 := by
      rw [map_aeval_mvPowerSeries, hG0]; exact hGb
    have h3 := congrArg (coeff J) e2
    rw [coeff_map, map_zero] at h3
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 _ h3
    rw [← hJ, ← e1, coeff_map]; rfl
  set φκ := IsLocalRing.ResidueField.map (integersMap i hi)
  have linQ : LinearIndependent (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))
      (monomialProd fun l => MvPowerSeries.map φκ (yb l)) := by
    have h := linearIndependent_map_mvPowerSeries φκ (monomialProd yb) linP
    have e : (fun I => MvPowerSeries.map φκ (monomialProd yb I)) =
        monomialProd fun l => MvPowerSeries.map φκ (yb l) := by
      funext I; simp only [monomialProd, map_prod, map_pow]
    rwa [e] at h
  by_cases hG0 : G = 0
  · rw [hG0, MvPolynomial.coeff_zero, Finsupp.zero_apply, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  obtain ⟨I₁, hI₁s, hI₁⟩ := G.support.exists_max_image (fun J => ‖AddMonoidAlgebra.coeff G J‖)
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  set c₁ := AddMonoidAlgebra.coeff G I₁
  have hc₁ : c₁ ≠ 0 := MvPolynomial.mem_support_iff.1 hI₁s
  set G' := c₁⁻¹ • G
  have hG'c : ∀ J, AddMonoidAlgebra.coeff G' J = c₁⁻¹ * AddMonoidAlgebra.coeff G J := fun J =>
    MvPolynomial.coeff_smul _ _ _
  have hG'1 : ∀ J, ‖AddMonoidAlgebra.coeff G' J‖ ≤ 1 := fun J => by
    rw [hG'c, norm_mul, norm_inv]
    by_cases hJ : J ∈ G.support
    · exact inv_mul_le_one_of_le₀ (hI₁ J hJ) (norm_nonneg _)
    · rw [MvPolynomial.notMem_support_iff.1 hJ]; simp
  have hG'I : AddMonoidAlgebra.coeff G' I₁ = 1 := by rw [hG'c, inv_mul_cancel₀ hc₁]
  set y' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := fun l => MvPowerSeries.map i (y l)
  have hy'I : ∀ l, IsIntegralSeries (y' l) := fun l J => by
    simp only [y', coeff_map, hi]; exact hyI l J
  have hFI : IsIntegralSeries (MvPolynomial.aeval y' G') := isIntegralSeries_aeval hy'I G' hG'1
  have hF1 : 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y' G') := by
    set G0 := polynomialLiftToIntegers G' hG'1
    set Yq : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) := fun l => liftToIntegers (y' l) (hy'I l)
    have e1 : MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype (MvPolynomial.aeval Yq G0) =
        MvPolynomial.aeval y' G' := by
      rw [map_aeval_mvPowerSeries, map_polynomialLiftToIntegers]; simp only [Yq, map_liftToIntegers]
    have e3 : (fun l => MvPowerSeries.map resQ (Yq l)) =
        fun l => MvPowerSeries.map φκ (yb l) := by
      funext l; ext J
      simp only [Yq, yb, Yl, coeff_map]
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
    have hGb : MvPolynomial.map resQ G0 ≠ 0 := by
      rw [MvPolynomial.ne_zero_iff]
      refine ⟨I₁, ?_⟩
      rw [MvPolynomial.coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one]
      have : ((AddMonoidAlgebra.coeff G0 I₁ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = AddMonoidAlgebra.coeff G' I₁ := by
        have := congrArg (AddMonoidAlgebra.coeff · I₁) (map_polynomialLiftToIntegers G' hG'1)
        rw [MvPolynomial.coeff_map] at this; exact this
      rw [this, hG'I, norm_one]
    have hne := aeval_ne_zero_of_linearIndependent linQ hGb
    rw [← e3, ← map_aeval_mvPowerSeries] at hne
    obtain ⟨J, hJ⟩ : ∃ J, coeff J (MvPowerSeries.map resQ (MvPolynomial.aeval Yq G0)) ≠ 0 := by
      by_contra h; push Not at h
      exact hne (MvPowerSeries.ext fun J => by rw [h J, map_zero])
    rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one] at hJ
    have : ‖coeff J (MvPolynomial.aeval y' G')‖ = 1 := by
      rw [← hJ, ← e1, coeff_map]; rfl
    rw [← this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨1, hFI⟩ J
  have hGG : G = c₁ • G' := by rw [smul_smul, mul_inv_cancel₀ hc₁, one_smul]
  have eF : MvPolynomial.aeval y' G = c₁ • MvPolynomial.aeval y' G' := by
    rw [hGG, map_smul]
  change _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y' G)
  rw [eF, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ ⟨1, hFI⟩]
  by_cases hI : I ∈ G.support
  · calc ‖AddMonoidAlgebra.coeff G I‖ ≤ ‖c₁‖ := hI₁ I hI
      _ = ‖c₁‖ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hF1 (norm_nonneg _)
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end MonomialProductIndependence

section IntegralSeriesReduction

section RestrictedSeriesExpansion

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_map_of_trivialOnGraded {k : Type u} [Field k] [Algebra k Q] {g : Q ≃ₐ[k] Q} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : Q) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (g x - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (x - g x) (g x)
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_total ‖g x - x‖ ‖g x‖ with h' | h'
    · rwa [max_eq_right h'] at this
    · rw [max_eq_left h'] at this; linarith

lemma hasBoundedCoeffs_aeval {m : ℕ} {y : Fin m → MvPowerSeries σ Q} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (y l))
    (G : MvPolynomial (Fin m) Q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c
  | add p q hp hq => rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp (hy l)

variable [CompleteSpace Q] [LinearOrder σ] [Finite σ]

lemma evalTsum_sum {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hf a)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

lemma evalTsum_prod {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∏ i ∈ s, f i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hf a)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun i _ => hf i), ih]

lemma norm_evalTsum_sub_constantCoeff_le {b : σ → Q} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : ∀ m, ‖b m‖ ≤ r)
    {f : MvPowerSeries σ Q} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum b f - constantCoeff f‖ ≤ B * r := by
  classical
  have hb' : ∀ m, ‖b m‖ < 1 := fun m => lt_of_le_of_lt (hb m) hr1
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨B, hf⟩
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum b f - constantCoeff f = Desingularization.NonarchimedeanAnalysis.evalTsum b (f - C (constantCoeff f)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' hfb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e]
  have := norm_evalTsum_le_mul_pow_of_coeff_eq_zero hr0 hr1.le hb hB (g := f - C (constantCoeff f)) (N := 1) (fun I => by
      rw [map_sub, coeff_C]; split_ifs with h
      · rw [h, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]; exact hB
      · rw [sub_zero]; exact hf I) (fun I hI => by
      have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
      rw [this, map_sub, coeff_C, if_pos rfl, coeff_zero_eq_constantCoeff_apply, sub_self])
  simpa using this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

def sumLinearOrder (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

lemma isRestricted_of_mem_span_expansion (T : SettingWithHull p η n n' j m) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact T.H.restr h
  | zero => exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero
  | add x y _ _ hx hy => exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_add hx hy
  | smul a x _ hx => exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_smul (a : P) hx

lemma norm_ambientCoords_le_one (hp : 0 < p) (T : UltrametricSetting p η n n' j) (i : Fin n ⊕ Fin n') : ‖(T.ε i : P)‖ ≤ 1 :=
  (T.opbK.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end RestrictedSeriesExpansion

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable (σ : Type) (Q : Type u) [NormedField Q] [IsUltrametricDist Q]

def integralSeriesSubring : Subring (MvPowerSeries σ Q) where
  carrier := {f | IsIntegralSeries f}
  mul_mem' := isIntegralSeries_mul
  one_mem' := isIntegralSeries_one
  add_mem' := isIntegralSeries_add
  zero_mem' := fun I => by simp
  neg_mem' := fun hf I => by rw [map_neg, norm_neg]; exact hf I

variable {σ Q}

lemma hasBoundedCoeffs_integralSeriesSubring (f : integralSeriesSubring σ Q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ Q) := ⟨1, f.2⟩

lemma supNorm_integralSeriesSubring_le_one (f : integralSeriesSubring σ Q) : Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one f.2

variable (σ Q)

def supNormLtOneIdeal : Ideal (integralSeriesSubring σ Q) where
  carrier := {f | supNorm (f : MvPowerSeries σ Q) < 1}
  add_mem' {f g} hf hg := lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_integralSeriesSubring f) (hasBoundedCoeffs_integralSeriesSubring g))
    (max_lt hf hg)
  zero_mem' := by show Desingularization.NonarchimedeanAnalysis.supNorm (0 : MvPowerSeries σ Q) < 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_lt_one
  smul_mem' c f hf := by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((c * f : integralSeriesSubring σ Q) : MvPowerSeries σ Q) < 1
    rw [Subring.coe_mul]
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_integralSeriesSubring c) (hasBoundedCoeffs_integralSeriesSubring f)) ?_
    calc Desingularization.NonarchimedeanAnalysis.supNorm (c : MvPowerSeries σ Q) * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q)
        ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) :=
          mul_le_mul_of_nonneg_right (supNorm_integralSeriesSubring_le_one c) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hf

lemma mem_supNormLtOneIdeal (f : integralSeriesSubring σ Q) : f ∈ supNormLtOneIdeal σ Q ↔ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) < 1 := Iff.rfl

variable [LinearOrder σ] [Finite σ]

instance instIsPrimeSupNormLtOneIdeal : (supNormLtOneIdeal σ Q).IsPrime where
  ne_top' := by
    intro h
    have : (1 : integralSeriesSubring σ Q) ∈ supNormLtOneIdeal σ Q := by rw [h]; trivial
    rw [mem_supNormLtOneIdeal] at this
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm ((1 : integralSeriesSubring σ Q) : MvPowerSeries σ Q) = 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one
    linarith
  mem_or_mem' {f g} hfg := by
    rw [mem_supNormLtOneIdeal, mem_supNormLtOneIdeal]
    have e : Desingularization.NonarchimedeanAnalysis.supNorm ((f * g : integralSeriesSubring σ Q) : MvPowerSeries σ Q) =
        Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) * Desingularization.NonarchimedeanAnalysis.supNorm (g : MvPowerSeries σ Q) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (hasBoundedCoeffs_integralSeriesSubring f) (hasBoundedCoeffs_integralSeriesSubring g)
    have hfg' : Desingularization.NonarchimedeanAnalysis.supNorm ((f * g : integralSeriesSubring σ Q) : MvPowerSeries σ Q) < 1 := hfg
    rw [e] at hfg'
    by_contra h
    push Not at h
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (f : MvPowerSeries σ Q), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (g : MvPowerSeries σ Q)]

abbrev ResidueFractionField := FractionRing (integralSeriesSubring σ Q ⧸ supNormLtOneIdeal σ Q)

noncomputable def reduction : integralSeriesSubring σ Q →+* ResidueFractionField σ Q :=
  (algebraMap (integralSeriesSubring σ Q ⧸ supNormLtOneIdeal σ Q) (ResidueFractionField σ Q)).comp (Ideal.Quotient.mk _)

variable {σ Q}

lemma reduction_eq_zero_iff (f : integralSeriesSubring σ Q) : reduction σ Q f = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) < 1 := by
  rw [reduction, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
    mem_supNormLtOneIdeal]

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end IntegralSeriesReduction

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)

noncomputable def taylorOverExtension : T.KK →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
  (MvPowerSeries.map (E.i : P →+* E.Q)).comp T.taylor

lemma norm_coeff_taylorOverExtension_le (x : T.KK) (I : Fin n ⊕ Fin n' →₀ ℕ) : ‖coeff I (taylorOverExtension T E x)‖ ≤ ‖(x : P)‖ := by
  simp only [taylorOverExtension, RingHom.comp_apply, coeff_map]
  rw [show ‖(E.i : P →+* E.Q) (coeff I (T.taylor x))‖ = ‖coeff I (T.taylor x)‖ from E.iso _]
  exact T.norm_coeff_taylor_le x I

lemma constantCoeff_taylorOverExtension (x : T.KK) : constantCoeff (taylorOverExtension T E x) = E.i x := by
  simp only [taylorOverExtension, RingHom.comp_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor]
  rfl

lemma supNorm_taylorOverExtension (x : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (taylorOverExtension T E x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorOverExtension_le T E x))
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, norm_coeff_taylorOverExtension_le T E x⟩ (0 : Fin n ⊕ Fin n' →₀ ℕ)
  rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorOverExtension, show ‖E.i (x : P)‖ = ‖(x : P)‖ from E.iso _]
    at this

lemma isIntegralSeries_taylorOverExtension {x : T.KK} (h : ‖(x : P)‖ ≤ 1) : IsIntegralSeries (taylorOverExtension T E x) := fun I =>
  (norm_coeff_taylorOverExtension_le T E x I).trans h

variable [LinearOrder (Fin n ⊕ Fin n')]

noncomputable def residue (x : T.KK) : ResidueFractionField (Fin n ⊕ Fin n') E.Q :=
  if h : ‖(x : P)‖ ≤ 1 then reduction _ _ ⟨taylorOverExtension T E x, isIntegralSeries_taylorOverExtension T E h⟩ else 0

lemma residue_eq_reduction {x : T.KK} (h : ‖(x : P)‖ ≤ 1) : residue T E x = reduction _ _ ⟨taylorOverExtension T E x, isIntegralSeries_taylorOverExtension T E h⟩ :=
  dif_pos h

lemma norm_add_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma norm_mul_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

lemma residue_add {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) :
    residue T E (x + y) = residue T E x + residue T E y := by
  rw [residue_eq_reduction T E hx, residue_eq_reduction T E hy, residue_eq_reduction T E (norm_add_le_one hx hy), ← map_add]
  congr 1; exact Subtype.ext (map_add _ _ _)

lemma residue_mul {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) :
    residue T E (x * y) = residue T E x * residue T E y := by
  rw [residue_eq_reduction T E hx, residue_eq_reduction T E hy, residue_eq_reduction T E (norm_mul_le_one hx hy), ← map_mul]
  congr 1; exact Subtype.ext (map_mul _ _ _)

lemma residue_neg {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : residue T E (-x) = -residue T E x := by
  rw [residue_eq_reduction T E hx, residue_eq_reduction T E (by rw [Subfield.coe_neg, norm_neg]; exact hx), ← map_neg]
  congr 1; exact Subtype.ext (map_neg _ _)

lemma residue_one : residue T E 1 = 1 := by
  rw [residue_eq_reduction T E (by simp), ← map_one (reduction _ _)]
  congr 1; exact Subtype.ext (map_one _)

lemma residue_zero : residue T E 0 = 0 := by
  rw [residue_eq_reduction T E (by simp), ← map_zero (reduction _ _)]
  congr 1; exact Subtype.ext (map_zero _)

lemma residue_eq_zero_iff {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : residue T E x = 0 ↔ ‖(x : P)‖ < 1 := by
  rw [residue_eq_reduction T E hx, reduction_eq_zero_iff]; show Desingularization.NonarchimedeanAnalysis.supNorm (taylorOverExtension T E x) < 1 ↔ _; rw [supNorm_taylorOverExtension]

lemma residue_eq_of_norm_sub_lt_one {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1)
    (hxy : ‖(x : P) - y‖ < 1) : residue T E x = residue T E y := by
  have hny : ‖((-y : T.KK) : P)‖ ≤ 1 := by rw [Subfield.coe_neg, norm_neg]; exact hy
  have h0 : residue T E (x + -y) = 0 := by
    rw [residue_eq_zero_iff T E (norm_add_le_one hx hny)]
    rw [Subfield.coe_add, Subfield.coe_neg, ← sub_eq_add_neg]; exact hxy
  rw [residue_add T E hx hny, residue_neg T E hy] at h0
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h0)

noncomputable def residueSubfield (L : Subfield P) (hL : L ≤ T.KK) : Subfield (ResidueFractionField (Fin n ⊕ Fin n') E.Q) where
  carrier := {ω | ∃ x : T.KK, (x : P) ∈ L ∧ ‖(x : P)‖ ≤ 1 ∧ residue T E x = ω}
  mul_mem' := by
    rintro _ _ ⟨x, hxL, hx, rfl⟩ ⟨y, hyL, hy, rfl⟩
    exact ⟨x * y, L.mul_mem hxL hyL, norm_mul_le_one hx hy, residue_mul T E hx hy⟩
  one_mem' := ⟨1, L.one_mem, by simp, residue_one T E⟩
  add_mem' := by
    rintro _ _ ⟨x, hxL, hx, rfl⟩ ⟨y, hyL, hy, rfl⟩
    exact ⟨x + y, L.add_mem hxL hyL, norm_add_le_one hx hy, residue_add T E hx hy⟩
  zero_mem' := ⟨0, L.zero_mem, by simp, residue_zero T E⟩
  neg_mem' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact ⟨-x, L.neg_mem hxL, by rw [Subfield.coe_neg, norm_neg]; exact hx, residue_neg T E hx⟩
  inv_mem' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    by_cases h1 : ‖(x : P)‖ < 1
    · rw [(residue_eq_zero_iff T E hx).2 h1, _root_.inv_zero]; exact ⟨0, L.zero_mem, by simp, residue_zero T E⟩
    · have hx1 : ‖(x : P)‖ = 1 := le_antisymm hx (not_lt.1 h1)
      have hx0 : (x : P) ≠ 0 := by intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
      have hxi : ‖((x⁻¹ : T.KK) : P)‖ ≤ 1 := by rw [Subfield.coe_inv, norm_inv, hx1, inv_one]
      refine ⟨x⁻¹, by rw [Subfield.coe_inv]; exact L.inv_mem hxL, hxi, ?_⟩
      have hm : residue T E x * residue T E x⁻¹ = 1 := by
        rw [← residue_mul T E hx hxi, mul_inv_cancel₀ (fun h => hx0 (by rw [h]; rfl)), residue_one]
      exact (eq_inv_of_mul_eq_one_right hm)

lemma residue_mem_residueSubfield {L : Subfield P} (hL : L ≤ T.KK) {x : T.KK} (hxL : (x : P) ∈ L)
    (hx : ‖(x : P)‖ ≤ 1) : residue T E x ∈ residueSubfield T E L hL := ⟨x, hxL, hx, rfl⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)

noncomputable def extendedSubstSeries (i : Fin j) : MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
  MvPowerSeries.map (E.i : P →+* E.Q) (T.st i)

lemma extendedSubstSeries_eq (i : Fin j) :
    extendedSubstSeries T E i = taylorOverExtension T E ⟨T.u i, T.le₂ (T.u i).2⟩ - C (E.i ((T.u i : T.K') : P)) := by
  simp only [extendedSubstSeries, T.st_eq, map_sub, map_C, taylorOverExtension, RingHom.comp_apply]; rfl

lemma constantCoeff_baseSeries (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma constantCoeff_extendedSubstSeries (i : Fin j) : constantCoeff (extendedSubstSeries T E i) = 0 := by
  rw [extendedSubstSeries_eq, map_sub, constantCoeff_taylorOverExtension, constantCoeff_C, sub_self]

lemma isIntegralSeries_extendedSubstSeries (hp : 0 < p) (i : Fin j) : IsIntegralSeries (extendedSubstSeries T E i) := fun I => by
  rw [extendedSubstSeries_eq, map_sub, coeff_C]
  split_ifs with h
  · rw [h, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorOverExtension, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]
    exact (norm_coeff_taylorOverExtension_le T E _ I).trans ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i)

lemma isIntegralSeries_subst_extendedSubstSeries (hp : 0 < p) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q} (hf : IsIntegralSeries f) : IsIntegralSeries (subst (extendedSubstSeries T E) f) :=
  norm_coeff_subst_le _ (constantCoeff_extendedSubstSeries T E) (isIntegralSeries_extendedSubstSeries T E hp) zero_le_one hf

variable [LinearOrder (Fin n ⊕ Fin n')]

noncomputable def substResidueSubring (hp : 0 < p) : Subring (ResidueFractionField (Fin n ⊕ Fin n') E.Q) where
  carrier := {ω | ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, ∃ hf : IsIntegralSeries f, reduction _ _ ⟨subst (extendedSubstSeries T E) f, isIntegralSeries_subst_extendedSubstSeries T E hp hf⟩ = ω}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, isIntegralSeries_mul hf hg, ?_⟩
    rw [← map_mul]; congr 1
    exact Subtype.ext (subst_mul (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)) f g)
  one_mem' := by
    refine ⟨1, isIntegralSeries_one, ?_⟩
    rw [← map_one (reduction _ _)]; congr 1
    apply Subtype.ext
    show subst (extendedSubstSeries T E) 1 = 1
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)), map_one]
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, isIntegralSeries_add hf hg, ?_⟩
    rw [← map_add]; congr 1
    exact Subtype.ext (subst_add (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)) f g)
  zero_mem' := by
    refine ⟨0, fun I => by simp, ?_⟩
    rw [← map_zero (reduction _ _)]; congr 1
    apply Subtype.ext
    show subst (extendedSubstSeries T E) 0 = 0
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)), map_zero]
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨-f, fun I => by rw [map_neg, norm_neg]; exact hf I, ?_⟩
    rw [← map_neg]; congr 1
    apply Subtype.ext
    show subst (extendedSubstSeries T E) (-f) = -subst (extendedSubstSeries T E) f
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)), map_neg]

noncomputable def substResidueClosure (hp : 0 < p) : Subfield (ResidueFractionField (Fin n ⊕ Fin n') E.Q) :=
  Subfield.closure (substResidueSubring T E hp : Set (ResidueFractionField (Fin n ⊕ Fin n') E.Q))

lemma residue_mem_substResidueClosure (hp : 0 < p) (hTaylorFactors : TaylorFactorsThroughSubst k p) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {x : T.KK}
    (hxK : (x : P) ∈ T.K') (hx : ‖(x : P)‖ ≤ 1) : residue T E x ∈ substResidueClosure T E hp := by
  obtain ⟨tay', -, -, hle, heq⟩ := hTaylorFactors K P η n n' j T hbig
  set x' : T.K' := ⟨x, hxK⟩
  have hxx : x = ⟨(x' : P), T.le₂ x'.2⟩ := rfl
  set f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := MvPowerSeries.map (E.i : P →+* E.Q) (tay' x')
  have hf : IsIntegralSeries f := fun I => by
    simp only [f, coeff_map]
    rw [show ‖(E.i : P →+* E.Q) (coeff I (tay' x'))‖ = ‖coeff I (tay' x')‖ from E.iso _]
    exact (hle x' I).trans hx
  have e : taylorOverExtension T E x = subst (extendedSubstSeries T E) f := by
    simp only [taylorOverExtension, RingHom.comp_apply]
    rw [hxx, heq x', map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T))]
    rfl
  apply Subfield.subset_closure
  refine ⟨f, hf, ?_⟩
  rw [residue_eq_reduction T E hx]; congr 1; exact Subtype.ext e.symm

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
