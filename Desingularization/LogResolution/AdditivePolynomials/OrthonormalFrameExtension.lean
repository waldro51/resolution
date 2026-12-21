import Desingularization.LogResolution.AdditivePolynomials.ExpansionSums
import Desingularization.LogResolution.AdditivePolynomials.BestApproximation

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
