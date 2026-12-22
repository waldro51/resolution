module

public import Desingularization.LogResolution.AdditivePolynomials.ExpansionData
public import Desingularization.LogResolution.AdditivePolynomials.BestApproximation

@[expose] public section

section ExpansionSums

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion
namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

lemma isRestricted_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • S.ex (h s)) :=
  isRestricted_sum _ _ fun s _ => isRestricted_smul _ (S.restr _)

lemma hasBoundedCoeffs_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • S.ex (h s)) :=
  hasBoundedCoeffs_of_isRestricted (S.isRestricted_sum_smul_expansion c h)

lemma constantCoeff_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    constantCoeff (∑ s, c s • S.ex (h s)) = ∑ s, c s * η (h s) := by
  rw [map_sum]; simp [S.const]

lemma norm_sum_mul_le_supNorm_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    ‖∑ s, c s * η (h s)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s)) := by
  have key := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (S.hasBoundedCoeffs_sum_smul_expansion c h) 0
  rwa [coeff_zero_eq_constantCoeff_apply, S.constantCoeff_sum_smul_expansion] at key

variable [CompleteSpace P]

theorem supNorm_sum_smul_expansion_eq {A : Subfield P} (hK'A : S.K' ≤ A) (hexA : ∀ h I, coeff I (S.ex h) ∈ A)
    (hsmall : max #(residueSubfieldOfUnitBall A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s)) = ‖∑ s, c s * η (h s)‖ := by
  refine le_antisymm ?_ (S.norm_sum_mul_le_supNorm_sum_smul_expansion c h)
  refine supNorm_le_of_norm_evalTsum_le hsmall (fun ρ hρ0 _ => ?_) (S.isRestricted_sum_smul_expansion c h) (fun I => ?_) fun z hz => ?_
  · obtain ⟨x, hx, hxn⟩ := S.hval ρ hρ0.le
    exact ⟨x, hK'A hx, hxn⟩
  · rw [map_sum]
    exact A.sum_mem fun s _ => by
      rw [map_smul, smul_eq_mul]
      exact A.mul_mem (hK'A (hc s)) (hexA _ _)
  · rw [evalTsum_sum_smul c (fun s => S.ex (h s)) (fun s => S.restr _) fun l => (hz l).le]
    exact S.norm_sum_mul_evalTsum_le_of_norm_lt_one hz c hc h

theorem sum_smul_expansion_eq_zero_of_card_lt {A : Subfield P} (hK'A : S.K' ≤ A) (hexA : ∀ h I, coeff I (S.ex h) ∈ A)
    (hsmall : max #(residueSubfieldOfUnitBall A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) (h0 : ∑ s, c s * η (h s) = 0) : ∑ s, c s • S.ex (h s) = 0 := by
  have key := S.supNorm_sum_smul_expansion_eq hK'A hexA hsmall c hc h
  rw [h0, norm_zero] at key
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (S.hasBoundedCoeffs_sum_smul_expansion c h) key

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ExpansionSums

section OrthonormalSpanExtension

open Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma mem_of_inSpan {V : Submodule K' P} {t : ℕ} {b : Fin t → P} (hbV : ∀ l, b l ∈ V) {z : P}
    (hz : InSpan K' b z) : z ∈ V := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact V.sum_mem fun l _ => V.smul_mem (⟨a l, ha l⟩ : K') (hbV l)

theorem exists_isOrthonormal_extend_inSpan (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {V : Submodule K' P} {t : ℕ} (b : Fin t → P) (hb : IsOrthonormal K' b) (hbV : ∀ l, b l ∈ V) (y : P)
    (hy : y ∈ V) : ∃ (t' : ℕ) (ht : t ≤ t') (b' : Fin t' → P), (∀ l, b' (Fin.castLE ht l) = b l) ∧
      IsOrthonormal K' b' ∧ (∀ l, b' l ∈ V) ∧ InSpan K' b' y := by
  obtain ⟨c, hc, hmin⟩ := exists_best_approximation hK b y
  set d := y - ∑ l, c l * b l with hd
  by_cases hd0 : d = 0
  · refine ⟨t, le_rfl, b, fun l => rfl, hb, hbV, c, hc, ?_⟩
    rw [← sub_eq_zero]; exact hd0
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖d‖ (norm_nonneg _)
  have hlam0 : lam ≠ 0 := by
    rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  set bn := lam⁻¹ * d with hbn
  have hdV : d ∈ V := V.sub_mem hy (V.sum_mem fun l _ => V.smul_mem (⟨c l, hc l⟩ : K') (hbV l))
  have hbnV : bn ∈ V := V.smul_mem (⟨lam⁻¹, K'.inv_mem hlamK⟩ : K') hdV
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨t + 1, Nat.le_succ t, Fin.snoc b bn, fun l => ?_, ⟨fun l => ?_, fun c' hc' l => ?_⟩,
    fun l => ?_, ?_⟩
  · exact Fin.snoc_castSucc (α := fun _ => P) _ _ _
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last, hbn1]
    · rw [Fin.snoc_castSucc]; exact hb.1 i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set s := ∑ i : Fin t, c' (Fin.castSucc i) * b i
    set γ := c' (Fin.last t)
    have hγK : γ ∈ K' := hc' _
    have hγ : ‖γ‖ ≤ ‖s + γ * bn‖ := by
      by_cases hγ0 : γ = 0
      · rw [hγ0, norm_zero]; exact norm_nonneg _
      have e : s + γ * bn =
          (γ * lam⁻¹) * (y - ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l) := by
        have : ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l =
            ∑ l, c l * b l - lam * γ⁻¹ * s := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hbn]
        field_simp
        rw [hd]; ring
      have hmin' := hmin (fun l => c l - lam * γ⁻¹ * c' (Fin.castSucc l))
        (fun l => K'.sub_mem (hc l) (K'.mul_mem (K'.mul_mem hlamK (K'.inv_mem hγK)) (hc' _)))
      rw [e, norm_mul, norm_mul, norm_inv, hlam]
      calc ‖γ‖ = ‖γ‖ * ‖d‖⁻¹ * ‖d‖ := by field_simp [norm_ne_zero_iff.2 hd0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (by positivity)
    have hs : ‖s‖ ≤ ‖s + γ * bn‖ := by
      have : ‖s‖ = ‖(s + γ * bn) + -(γ * bn)‖ := by congr 1; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg, norm_mul, hbn1, mul_one]; exact hγ
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact hγ
    · exact (hb.2 (fun i => c' (Fin.castSucc i)) (fun i => hc' _) i).trans hs
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last]; exact hbnV
    · rw [Fin.snoc_castSucc]; exact hbV i
  · refine ⟨Fin.snoc (α := fun _ => P) c lam, fun l => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [Fin.snoc_last]; exact hlamK
      · rw [Fin.snoc_castSucc]; exact hc i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hbn, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hd]; ring

theorem exists_isOrthonormal_extend_forall_inSpan (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {V : Submodule K' P} : ∀ (n : ℕ) (w : Fin n → P), (∀ i, w i ∈ V) → ∀ (t : ℕ) (b : Fin t → P),
    IsOrthonormal K' b → (∀ l, b l ∈ V) → ∃ (t' : ℕ) (ht : t ≤ t') (b' : Fin t' → P),
      (∀ l, b' (Fin.castLE ht l) = b l) ∧ IsOrthonormal K' b' ∧ (∀ l, b' l ∈ V) ∧ ∀ i, InSpan K' b' (w i) := by
  intro n
  induction n with
  | zero => intro w _ t b hb hbV; exact ⟨t, le_rfl, b, fun l => rfl, hb, hbV, fun i => i.elim0⟩
  | succ n ih =>
    intro w hw t b hb hbV
    obtain ⟨t₁, ht₁, b₁, he₁, hb₁, hbV₁, hsp₁⟩ :=
      ih (fun i => w (Fin.castSucc i)) (fun i => hw _) t b hb hbV
    obtain ⟨t₂, ht₂, b₂, he₂, hb₂, hbV₂, hy⟩ := exists_isOrthonormal_extend_inSpan hK hval b₁ hb₁ hbV₁ (w (Fin.last n)) (hw _)
    refine ⟨t₂, ht₁.trans ht₂, b₂, fun l => ?_, hb₂, hbV₂, fun i => ?_⟩
    · rw [← he₁ l, ← he₂]; rfl
    · refine Fin.lastCases hy (fun i => ?_) i
      refine (hsp₁ i).trans fun l => ?_
      rw [← he₂ l]; exact inSpan_self b₂ _

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end OrthonormalSpanExtension

section OrthonormalFrameExtension

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma linearIndependent_of_isOrthonormal {t : ℕ} {b : Fin t → P} (hb : IsOrthonormal K' b) : LinearIndependent K' b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hle := hb.2 (fun i => (g i : P)) (fun i => (g i).2) i
  have h0 : ∑ i, (g i : P) * b i = 0 := hg
  rw [h0, norm_zero] at hle
  exact Subtype.ext (norm_le_zero_iff.1 hle)

lemma mem_span_of_inSpan {t : ℕ} {b : Fin t → P} {z : P} (hz : InSpan K' b z) :
    z ∈ Submodule.span K' (Set.range b) :=
  mem_of_inSpan (V := Submodule.span K' (Set.range b)) (fun l => Submodule.subset_span ⟨l, rfl⟩) hz

end

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

theorem exists_orthonormal_frame_extending {r : ℕ} (h : Fin r → M) {d : ℕ} (y : Fin d → P) (hy : IsOrthonormal S.K' y)
    (hyV : ∀ k, InSpan S.K' (fun s => η (h s)) (y k)) :
    ∃ (D : ℕ) (hd : d ≤ D) (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P), (∀ a l, A a l ∈ S.K') ∧
      IsOrthonormal S.K' (fun t => ∑ l, A t l * η (h' l)) ∧
      (∀ k, ∑ l, A (Fin.castLE hd k) l * η (h' l) = y k) ∧
      ∀ s, InSpan S.K' (fun t => ∑ l, A t l * η (h' l)) (η (h s)) := by
  classical
  set V := Submodule.span S.K' (Set.range fun s => η (h s)) with hV
  have hgen : ∀ s, η (h s) ∈ V := fun s => Submodule.subset_span ⟨s, rfl⟩
  obtain ⟨D, hd, x, hxe, hx, hxV, hsp⟩ := exists_isOrthonormal_extend_forall_inSpan S.sph S.hval r (fun s => η (h s)) hgen d y hy
    fun k => mem_of_inSpan hgen (hyV k)
  have hspan : Submodule.span S.K' (Set.range x) = V := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨t, rfl⟩; exact hxV t
    · rintro _ ⟨s, rfl⟩; exact mem_span_of_inSpan (hsp s)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent S.K' (Set.range fun s => η (h s))
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  haveI : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = D := by
    have h1 := finrank_span_eq_card hbli
    have h2 := finrank_span_eq_card (linearIndependent_of_isOrthonormal hx)
    rw [Subtype.range_coe] at h1
    rw [hbspan, ← hV] at h1
    rw [hspan, Fintype.card_fin] at h2
    rw [← h1, h2]
  set e : Fin D ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ l : Fin D, ∃ s, η (h s) = (e l : P) := fun l => by
    obtain ⟨s, hs⟩ := hbsub (e l).2; exact ⟨s, hs⟩
  choose sl hsl using hpre
  set h' : Fin D → M := fun l => h (sl l)
  have hh' : (fun l => η (h' l)) = (Subtype.val : b → P) ∘ e := funext fun l => hsl l
  have hspan' : Submodule.span S.K' (Set.range fun l => η (h' l)) = V := by
    rw [hh', Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe, hbspan]
  have hA : ∀ t, ∃ c : Fin D → S.K', ∑ l, c l • η (h' l) = x t := fun t => by
    have hmem : x t ∈ Submodule.span S.K' (Set.range fun l => η (h' l)) := by
      rw [hspan']; exact hxV t
    exact (Submodule.mem_span_range_iff_exists_fun S.K').1 hmem
  choose c hc using hA
  have hxA : ∀ t, ∑ l, (c t l : P) * η (h' l) = x t := hc
  refine ⟨D, hd, h', fun t l => c t l, fun a l => (c a l).2, ?_, fun k => ?_, fun s => ?_⟩
  · simp only [hxA]; exact hx
  · simp only [hxA]; exact hxe k
  · simp only [hxA]; exact hsp s

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end OrthonormalFrameExtension

section SmallSubfield

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

structure IsSmallSubfield (A : Subfield P) : Prop where
  K'A : S.K' ≤ A
  exA : ∀ h I, coeff I (S.ex h) ∈ A
  small : max #(residueSubfieldOfUnitBall A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)

noncomputable def frameRow {D : ℕ} (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P) (t : Fin D) :
    MvPowerSeries (Fin m) P := ∑ l, A t l • S.ex (h' l)

lemma isRestricted_frameRow {D : ℕ} (h' : Fin D → M) (A : Matrix (Fin D) (Fin D) P) (t : Fin D) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (S.frameRow h' A t) := S.isRestricted_sum_smul_expansion _ _

variable [CompleteSpace P]

lemma sum_smul_expansion_eq_zero_of_isSmallSubfield {A : Subfield P} (hA : S.IsSmallSubfield A) {ι : Type*} [Fintype ι] (c : ι → P)
    (hc : ∀ s, c s ∈ S.K') (h : ι → M) (h0 : ∑ s, c s * η (h s) = 0) : ∑ s, c s • S.ex (h s) = 0 := by
  set e := Fintype.equivFin ι
  have h1 := S.sum_smul_expansion_eq_zero_of_card_lt hA.K'A hA.exA hA.small (fun s => c (e.symm s)) (fun s => hc _)
    (fun s => h (e.symm s)) (by rw [← h0]; exact e.symm.sum_comp (fun s => c s * η (h s)))
  rw [← h1]
  exact (e.symm.sum_comp (fun s => c s • S.ex (h s))).symm

lemma expansion_eq_sum_smul_frameRow {A : Subfield P} (hA : S.IsSmallSubfield A) {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P)
    (hAm : ∀ a l, Am a l ∈ S.K') (g : M) (α : Fin D → P) (hα : ∀ t, α t ∈ S.K')
    (hg : η g = ∑ t, α t * ∑ l, Am t l * η (h' l)) : S.ex g = ∑ t, α t • S.frameRow h' Am t := by
  classical
  have h0 := S.sum_smul_expansion_eq_zero_of_isSmallSubfield hA (ι := Option (Fin D × Fin D))
    (fun o => o.elim 1 fun p => -(α p.1 * Am p.1 p.2)) (fun o => by
      cases o with
      | none => exact S.K'.one_mem
      | some p => exact S.K'.neg_mem (S.K'.mul_mem (hα _) (hAm _ _)))
    (fun o => o.elim g fun p => h' p.2) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, one_mul]
      rw [hg, Fintype.sum_prod_type]
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
      exact add_neg_cancel _)
  rw [Fintype.sum_option] at h0
  simp only [Option.elim, one_smul] at h0
  rw [Fintype.sum_prod_type] at h0
  simp only [frameRow, Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib] at h0 ⊢
  exact eq_of_add_neg_eq_zero h0 |>.trans rfl

lemma norm_le_supNorm_sum_smul_frameRow {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P) (hAm : ∀ a l, Am a l ∈ S.K')
    (hx : IsOrthonormal S.K' (fun t => ∑ l, Am t l * η (h' l))) (q : Fin D → P) (t : Fin D) :
    ‖q t‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ t, q t • S.frameRow h' Am t) :=
  S.le_supNorm_of_orthogonal D h' Am hAm (fun y hy a => hx.2 y hy a) q t

lemma supNorm_sum_smul_frameRow_le {A : Subfield P} (hA : S.IsSmallSubfield A) {D : ℕ} (h' : Fin D → M) (Am : Matrix (Fin D) (Fin D) P)
    (hAm : ∀ a l, Am a l ∈ S.K') (hx : IsOrthonormal S.K' (fun t => ∑ l, Am t l * η (h' l))) (q : Fin D → P)
    {C : ℝ} (hC0 : 0 ≤ C) (hq : ∀ t, ‖q t‖ ≤ C) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ t, q t • S.frameRow h' Am t) ≤ C := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC0 fun I => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 fun t _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul]
  have h1 : ‖coeff I (S.frameRow h' Am t)‖ ≤ 1 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (S.isRestricted_frameRow h' Am t)) I
    refine this.trans ?_
    rw [frameRow, S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ (fun l => hAm t l)]
    exact hx.1 t
  nlinarith [norm_nonneg (q t), norm_nonneg (coeff I (S.frameRow h' Am t)), hq t]

lemma sum_smul_expansion_eq_sum_smul_frameRow {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (h : Fin r → M) {D : ℕ} (h' : Fin D → M)
    (Am : Matrix (Fin D) (Fin D) P) (hAm : ∀ a l, Am a l ∈ S.K') (α : Fin r → Fin D → P)
    (hα : ∀ s t, α s t ∈ S.K') (hg : ∀ s, η (h s) = ∑ t, α s t * ∑ l, Am t l * η (h' l)) (p : Fin r → P) :
    ∑ s, p s • S.ex (h s) = ∑ t, (∑ s, p s * α s t) • S.frameRow h' Am t := by
  simp_rw [fun s => S.expansion_eq_sum_smul_frameRow hA h' Am hAm (h s) (α s) (hα s) (hg s), Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end SmallSubfield

section ExpansionFrame

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

structure Frame {r : ℕ} (h : Fin r → M) where
  D : ℕ
  h' : Fin D → M
  A : Matrix (Fin D) (Fin D) P
  hA : ∀ a l, A a l ∈ S.K'
  orth : IsOrthonormal S.K' (fun t => ∑ l, A t l * η (h' l))
  α : Fin r → Fin D → P
  hα : ∀ s t, α s t ∈ S.K'
  hg : ∀ s, η (h s) = ∑ t, α s t * ∑ l, A t l * η (h' l)

lemma nonempty_frame {r : ℕ} (h : Fin r → M) : Nonempty (S.Frame h) := by
  obtain ⟨D, -, h', A, hA, hx, -, hsp⟩ := S.exists_orthonormal_frame_extending h (d := 0) Fin.elim0
    ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩ (fun k => k.elim0)
  choose α hα hg using hsp
  exact ⟨⟨D, h', A, hA, hx, α, hα, hg⟩⟩

variable [CompleteSpace P]

lemma supNorm_sum_smul_expansion_le_iff {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} {h : Fin r → M} (F : S.Frame h)
    (p : Fin r → P) {C : ℝ} (hC : 0 ≤ C) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, p s • S.ex (h s)) ≤ C ↔ ∀ t, ‖∑ s, p s * F.α s t‖ ≤ C := by
  rw [S.sum_smul_expansion_eq_sum_smul_frameRow hA h F.h' F.A F.hA F.α F.hα F.hg p]
  exact ⟨fun hle t => (S.norm_le_supNorm_sum_smul_frameRow F.h' F.A F.hA F.orth _ t).trans hle,
    fun hq => S.supNorm_sum_smul_frameRow_le hA F.h' F.A F.hA F.orth _ hC hq⟩

theorem supNorm_sum_map_smul_expansion_eq {A : Subfield P} (hA : S.IsSmallSubfield A) (g : P →+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖)
    (hgK : ∀ x ∈ S.K', g x = x) {r : ℕ} (p : Fin r → P) (h : Fin r → M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (p s) • S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, p s • S.ex (h s)) := by
  obtain ⟨F⟩ := S.nonempty_frame h
  have key : ∀ t, ‖∑ s, g (p s) * F.α s t‖ = ‖∑ s, p s * F.α s t‖ := fun t => by
    rw [← hgn (∑ s, p s * F.α s t), map_sum]
    simp only [map_mul, hgK _ (F.hα _ t)]
  refine le_antisymm ((S.supNorm_sum_smul_expansion_le_iff hA F _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun t => ?_)
    ((S.supNorm_sum_smul_expansion_le_iff hA F _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun t => ?_)
  · rw [key]; exact ((S.supNorm_sum_smul_expansion_le_iff hA F p (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl) t
  · rw [← key]; exact ((S.supNorm_sum_smul_expansion_le_iff hA F _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl) t

lemma exists_eq_sum_smul_expansion_of_mem_span (f : MvPowerSeries (Fin m) P) (hf : f ∈ Submodule.span P (Set.range S.ex)) :
    ∃ (r : ℕ) (p : Fin r → P) (h : Fin r → M), f = ∑ s, p s • S.ex (h s) := by
  classical
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hf
  set e := c.support.equivFin
  refine ⟨c.support.card, fun s => c (e.symm s), fun s => (e.symm s : M), ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (e.symm.sum_comp (fun x : c.support => c x • S.ex x)).symm

theorem exists_X_eq_sum_smul_frameRow {A : Subfield P} (hA : S.IsSmallSubfield A) (l : Fin m) :
    ∃ (r : ℕ) (h : Fin r → M) (F : S.Frame h) (q : Fin F.D → P), (∀ t, ‖q t‖ ≤ 1) ∧
      (X l : MvPowerSeries (Fin m) P) = ∑ t, q t • S.frameRow F.h' F.A t := by
  obtain ⟨r, p, h, hX⟩ := S.exists_eq_sum_smul_expansion_of_mem_span _ (S.coord l)
  obtain ⟨F⟩ := S.nonempty_frame h
  refine ⟨r, h, F, fun t => ∑ s, p s * F.α s t, fun t => ?_, ?_⟩
  · have := S.norm_le_supNorm_sum_smul_frameRow F.h' F.A F.hA F.orth (fun t => ∑ s, p s * F.α s t) t
    rw [← S.sum_smul_expansion_eq_sum_smul_frameRow hA h F.h' F.A F.hA F.α F.hα F.hg p, ← hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this
    exact this
  · rw [hX]; exact S.sum_smul_expansion_eq_sum_smul_frameRow hA h F.h' F.A F.hA F.α F.hα F.hg p

theorem norm_coeff_le_supNorm_of_isOrthonormal {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (h : Fin r → M) {d : ℕ} (a : Fin d → Fin r → P)
    (ha : ∀ k s, a k s ∈ S.K') (hy : IsOrthonormal S.K' (fun k => ∑ s, a k s * η (h s))) (q : Fin d → P) (k : Fin d) :
    ‖q k‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ k, q k • ∑ s, a k s • S.ex (h s)) := by
  classical
  obtain ⟨D, hd, h', Am, hAm, hx, hxy, -⟩ := S.exists_orthonormal_frame_extending h (fun k => ∑ s, a k s * η (h s)) hy
    fun k => ⟨a k, ha k, rfl⟩
  have hrow : ∀ k, ∑ s, a k s • S.ex (h s) = S.frameRow h' Am (Fin.castLE hd k) := fun k => by
    have h0 := S.sum_smul_expansion_eq_zero_of_isSmallSubfield hA (ι := Fin r ⊕ Fin D)
      (Sum.elim (a k) fun l => -Am (Fin.castLE hd k) l)
      (fun o => by cases o with
        | inl s => exact ha k s
        | inr l => exact S.K'.neg_mem (hAm _ _))
      (Sum.elim h h') (by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
        rw [hxy k]; exact add_neg_cancel _)
    rw [Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib] at h0
    rw [frameRow]; exact eq_of_add_neg_eq_zero h0
  simp_rw [hrow]
  set q' : Fin D → P := fun t => ∑ k, if Fin.castLE hd k = t then q k else 0
  have hsum : ∑ k, q k • S.frameRow h' Am (Fin.castLE hd k) = ∑ t, q' t • S.frameRow h' Am t := by
    simp only [q', Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq]; simp
  rw [hsum]
  have := S.norm_le_supNorm_sum_smul_frameRow h' Am hAm hx q' (Fin.castLE hd k)
  have hq' : q' (Fin.castLE hd k) = q k := by
    simp only [q']
    rw [Finset.sum_eq_single k (fun b _ hb => if_neg fun h => hb (Fin.castLE_injective hd h)) (by simp)]
    simp
  rwa [hq'] at this

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end ExpansionFrame

section TruncatedApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_supNorm_sub_truncBox_le {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, Desingularization.NonarchimedeanAnalysis.supNorm (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P) ≤ ε := by
  classical
  set T := (hf ε hε).toFinset
  refine ⟨T.sup fun I => I.degree, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => ?_⟩
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_truncBox]
  split_ifs with hI
  · rw [sub_self, norm_zero]; exact hε.le
  · rw [sub_zero]
    by_contra h
    exact hI (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_boxExponent_of_degree_le (Finset.le_sup (f := fun I : Fin m →₀ ℕ => I.degree)
      ((Set.Finite.mem_toFinset _).2 (not_le.1 h).le)))

end

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

omit [IsUltrametricDist P] in
lemma coe_eq_aeval_X (T : MvPolynomial (Fin m) P) :
    (T : MvPowerSeries (Fin m) P) = MvPolynomial.aeval (fun l => (X l : MvPowerSeries (Fin m) P)) T := by
  induction T using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
  | add p q hp hq => rw [MvPolynomial.coe_add, hp, hq, map_add]
  | mul_X p l hp => rw [MvPolynomial.coe_mul, hp, map_mul, MvPolynomial.coe_X, MvPolynomial.aeval_X]

lemma exists_fin_sum_eq_finsupp_sum {A : Type*} [AddCommMonoid A] (c : M →₀ P) (F : M → P → A) :
    ∃ (r : ℕ) (e : Fin r ≃ c.support), c.sum F = ∑ s, F (e s) (c (e s)) := by
  classical
  refine ⟨c.support.card, c.support.equivFin.symm, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (c.support.equivFin.symm.sum_comp (fun x : c.support => F x (c x))).symm

variable [CompleteSpace P]

theorem exists_point_eq_evalTsum_of_norm_le_supNorm (Q : M →+* P)
    (hB : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → M), ‖∑ s, c s * Q (h s)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s))) :
    ∃ z : Fin m → P, (∀ l, ‖z l‖ ≤ 1) ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) := by
  classical
  set φ := MonoidAlgebra.lift P P M (Q : M →* P)
  set ψ := MonoidAlgebra.lift P (MvPowerSeries (Fin m) P) M (S.ex : M →* MvPowerSeries (Fin m) P)
  have hBc : ∀ c : MonoidAlgebra P M, ‖φ c‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (ψ c) := fun c => by
    rw [MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply]
    obtain ⟨r, e, h1⟩ := exists_fin_sum_eq_finsupp_sum c.coeff (fun h a => a • Q h)
    have h2 : c.coeff.sum (fun h a => a • S.ex h) = ∑ s, c.coeff (e s) • S.ex (e s) := by
      rw [Finsupp.sum, ← Finset.sum_coe_sort c.coeff.support]
      exact (e.sum_comp (fun x : c.coeff.support => c.coeff x • S.ex x)).symm
    change ‖c.coeff.sum (fun a b => b • Q a)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c.coeff.sum fun a b => b • S.ex a)
    rw [h1, h2]
    exact hB r (fun s => c.coeff (e s)) (fun s => e s)
  have hrep : ∀ l, ∃ (r : ℕ) (p : Fin r → P) (h : Fin r → M),
      (X l : MvPowerSeries (Fin m) P) = ∑ s, p s • S.ex (h s) := fun l => S.exists_eq_sum_smul_expansion_of_mem_span _ (S.coord l)
  choose r p hh hX using hrep
  set ξ : Fin m → MonoidAlgebra P M := fun l => ∑ s, MonoidAlgebra.single (hh l s) (p l s)
  set z : Fin m → P := fun l => ∑ s, p l s * Q (hh l s)
  have hψξ : ∀ l, ψ (ξ l) = X l := fun l => by
    simp only [ξ, ψ, map_sum, MonoidAlgebra.lift_single]; rw [hX l]; rfl
  have hφξ : ∀ l, φ (ξ l) = z l := fun l => by
    simp only [ξ, φ, z, map_sum, MonoidAlgebra.lift_single, smul_eq_mul]; rfl
  have hz1 : ∀ l, ‖z l‖ ≤ 1 := fun l => by
    have := hB _ (p l) (hh l); rw [← hX l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this; exact this
  have hφT : ∀ T : MvPolynomial (Fin m) P, φ (MvPolynomial.aeval ξ T) = MvPolynomial.aeval z T := fun T => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, show (fun i => φ (ξ i)) = z from funext hφξ]
  have hψT : ∀ T : MvPolynomial (Fin m) P, ψ (MvPolynomial.aeval ξ T) = (T : MvPowerSeries (Fin m) P) :=
    fun T => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, coe_eq_aeval_X,
        show (fun i => ψ (ξ i)) = fun l => X l from funext hψξ]
  refine ⟨z, hz1, fun h => ?_⟩
  set f := S.ex h with hf
  have hbound : ∀ N, ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P) := fun N => by
    have h1 := hBc (MonoidAlgebra.single h 1 - MvPolynomial.aeval ξ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f))
    rw [map_sub, map_sub, hφT, hψT, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul,
      one_smul] at h1
    change ‖Q h - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P)) at h1
    have h2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P) := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe, ← evalTsum_sub (S.restr h) (isRestricted_coe_mvPolynomial _) hz1]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz1 _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub_truncBox (hasBoundedCoeffs_of_isRestricted (S.restr h)) N)
    have e : Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z f = (Q h - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)) +
        -(Desingularization.NonarchimedeanAnalysis.evalTsum z f - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg]; exact h2
  by_contra hne
  have hpos : 0 < ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_supNorm_sub_truncBox_le (S.restr h) (half_pos hpos)
  linarith [hbound N]

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion

end TruncatedApproximation
