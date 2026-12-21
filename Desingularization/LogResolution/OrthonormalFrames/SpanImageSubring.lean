import Desingularization.LogResolution.OrthonormalFrames.SpanRangeSubring
import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation

section ClosedGeneratedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ}

def closedGeneratedSubring (T : UltrametricSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_closedGeneratedSubring (T : UltrametricSetting p η n n' j) : (closedGeneratedSubring T : Set P) = T.adjoinRangeClosure := rfl

lemma isClosed_closedGeneratedSubring (T : UltrametricSetting p η n n' j) : IsClosed (closedGeneratedSubring T : Set P) :=
  Subring.isClosed_topologicalClosure _

lemma mem_closedGeneratedSubring_of_mem_coeffField (T : UltrametricSetting p η n n' j) : ∀ c ∈ T.K', c ∈ closedGeneratedSubring T := fun c hc =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hc))

lemma evalSeriesVia_eq_evalTsum_map (T : UltrametricSetting p η n n' j) {M : ℕ} (x : Fin M → P) (c : MvPowerSeries (Fin M) T.K') :
    evalSeriesVia T.K'.subtype x c = Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map T.K'.subtype c) := by
  simp only [evalSeriesVia, Desingularization.NonarchimedeanAnalysis.evalTsum, monomialValue, MvPowerSeries.coeff_map]

variable [CompleteSpace P] [CharP P p]

theorem exists_restrictedRelationsTransfer (hI : KernelInSqAddPolyRelations.{u} p) (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) (T : UltrametricSetting p η n n' j) {M m s : ℕ}
    (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (hxA : ∀ a, x a ∈ closedGeneratedSubring T)
    (yt : Fin m → MvPolynomial (Fin M) T.K')
    (hE1 : ∀ a, x a ∈ pBasisPowerSpan p T.K'.subtype x T.u yt)
    (haff : ∀ z ∈ T.adjoinRangeClosure, MemTateAlgebra T.K' x ‖z‖ z)
    (w : Fin m → P) (b : Fin s → P) (hGw : IsGaussVariables T.K' w) (hwA : ∀ l, w l ∈ closedGeneratedSubring T)
    (hb : ∀ i, b i ∈ closedGeneratedSubring T)
    (hdec : ∀ z ∈ T.adjoinRangeClosure, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' w ‖z‖ (c i)) ∧ z = ∑ i, c i * b i) :
    ∃ (s' : ℕ) (G : Fin s' → MvPolynomial (Fin M) T.K') (ε : ℝ), 0 < ε ∧
      (∀ l, ‖MvPolynomial.eval₂ T.K'.subtype x (G l)‖ ≤ ε) ∧ RestrictedRelationsTransfer T.K'.subtype x G ε := by
  classical
  have hK := isClosed_coeffField T
  have hKA := mem_closedGeneratedSubring_of_mem_coeffField T
  have hwn : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hcl : Subring.closure ((T.K' : Set P) ∪ Set.range x) ≤ closedGeneratedSubring T := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨a, rfl⟩)
    · exact hKA z hz
    · exact hxA a
  have hyA : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (yt l) ∈ closedGeneratedSubring T := fun l =>
    hcl (eval₂_mem_closure T x (yt l))
  have hInA : ∀ z ρ, MemTateAlgebra T.K' w ρ z → z ∈ closedGeneratedSubring T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := exists_eval_eq_of_memTateAlgebra T.K' w h
    exact eval_mem_of_isClosed_subring T.K' w hwn (closedGeneratedSubring T) (isClosed_closedGeneratedSubring T) hwA hKA f
  have hInAx : ∀ z ρ, MemTateAlgebra T.K' x ρ z → z ∈ closedGeneratedSubring T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := exists_eval_eq_of_memTateAlgebra T.K' x h
    exact eval_mem_of_isClosed_subring T.K' x hx (closedGeneratedSubring T) (isClosed_closedGeneratedSubring T) hxA hKA f
  have hspan : ∀ z ∈ closedGeneratedSubring T, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → P, (∀ I J, c I J ∈ closedGeneratedSubring T) ∧
      z = ∑ I, ∑ J, evalMonomial (fun i => (T.u i : P)) I *
        evalMonomial (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) J * c I J ^ p := by
    intro z hz
    obtain ⟨f, -, rfl⟩ := exists_eval_eq_of_memTateAlgebra T.K' x (haff z hz)
    obtain ⟨t, ht, hdc⟩ := exists_isRestricted_evalSeriesVia_eq_sum_pow (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) T.opb hE1
      (isRestricted_toSeries f)
    have := hdc P T.K'.subtype x (fun c => le_rfl) (by rw [norm_one]) hx (fun G hG => hG)
    refine ⟨fun I L => evalSeriesVia T.K'.subtype x (t I L), fun I L => ?_, ?_⟩
    · exact eval_mem_of_isClosed_subring T.K' x hx (closedGeneratedSubring T) (isClosed_closedGeneratedSubring T) hxA hKA (mk (t I L) (ht I L))
    · rw [show eval T.K'.subtype x f = evalSeriesVia T.K'.subtype x (toSeries f) from rfl, this]
      simp [evalMonomial, map_prod]
  have hE2 := hMonomialsIndep P T.K' (closedGeneratedSubring T) j m s T.u w (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) b
    hK T.opb hGw hInA hb hyA
    (fun z hz => by obtain ⟨c, hc, e⟩ := hdec z hz; exact ⟨c, fun i => ⟨_, hc i⟩, e⟩) hspan
  obtain ⟨s', G, ε, hε, hGK, hGε, hR⟩ := hI P T.K' j M m T.u x
    (fun l => MvPolynomial.map T.K'.subtype (yt l)) hK
    (fun r hr => by obtain ⟨c, hc, h⟩ := T.P₀_onto r hr; exact ⟨c, T.le₁ hc, h⟩) T.opb hx
    (fun l I => by simp [MvPolynomial.coeff_map])
    (fun a => by
      obtain ⟨s0, hs0⟩ := hE1 a
      refine ⟨fun I J => MvPolynomial.map T.K'.subtype (s0 I J), fun I J α => by
        simp [MvPolynomial.coeff_map], ?_⟩
      rw [hs0]
      simp [MvPolynomial.eval_map, evalMonomial, map_prod])
    (fun c hc h0 => hE2 c (fun I J => by obtain ⟨ρ, hρ⟩ := hc I J; exact hInAx _ _ hρ)
      (by simpa [MvPolynomial.eval_map] using h0))
  choose Gk hGk using fun l => exists_map_subtype_eq_of_coeff_mem T.K' (G l) (hGK l)
  have hGe : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (Gk l) = MvPolynomial.eval x (G l) := fun l => by
    rw [← hGk l, MvPolynomial.eval_map]
  refine ⟨s', Gk, ε, hε, fun l => by rw [hGe]; exact hGε l, ?_⟩
  intro R _ _ _ φ z hφ h1 hz hrel hGb c hc hc0
  have := hR R φ z hφ h1 hz hrel (fun l Gk' hGk' => by
    have : Gk' = Gk l := MvPolynomial.map_injective _ Subtype.val_injective (hGk'.trans (hGk l).symm)
    rw [this]; exact hGb l) c hc (by rw [← evalSeriesVia_eq_evalTsum_map]; exact hc0)
  exact this.tsum_eq

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end ClosedGeneratedSubring

section SpanImageSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {M : ℕ}

lemma norm_ofPolynomial_sum_C_mul_X_le (c : Fin M → F) {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ∀ a, ‖c a‖ ≤ ρ) :
    ‖(ofPolynomial (∑ a, MvPolynomial.C (c a) * MvPolynomial.X a) : TateAlgebra (Fin M) F)‖ ≤ ρ := by
  classical
  rw [norm_eq_supNorm, toSeries_ofPolynomial]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun I => ?_
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
  split_ifs
  · rw [mul_one]; exact hc a
  · rw [mul_zero, norm_zero]; exact hρ

lemma eval₂_sum_C_mul_X {E : Type u} [CommRing E] (ι : F →+* E) (x : Fin M → E) (c : Fin M → F) :
    MvPolynomial.eval₂ ι x (∑ a, MvPolynomial.C (c a) * MvPolynomial.X a) = ∑ a, ι (c a) * x a := by
  simp [MvPolynomial.eval₂_sum]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma exists_mvPolynomial_bounded_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (z : P) (hz : z ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    ∃ Q : MvPolynomial (Fin M) T.K', MvPolynomial.eval₂ T.K'.subtype
      (fun a => ∑ l, A a l * η (h l)) Q = z ∧ ‖(ofPolynomial Q : TateAlgebra (Fin M) T.K')‖ ≤ ‖z‖ := by
  obtain ⟨c, hc, rfl⟩ := exists_bounded_coords_of_isOrthonormalFlagBasis T hOrthonormalFlag z hz
  refine ⟨∑ a, MvPolynomial.C (⟨c a, (hc a).1⟩ : T.K') * MvPolynomial.X a, ?_, ?_⟩
  · rw [eval₂_sum_C_mul_X]; rfl
  · exact norm_ofPolynomial_sum_C_mul_X_le _ (norm_nonneg _) fun a => (hc a).2

def spanImageSubring (T : UltrametricSetting p η n n' j) (S : Subring K) : Subring P where
  carrier := Submodule.span T.K' (η '' S)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g', hg', rfl⟩ := hy
        exact Submodule.subset_span ⟨g * g', S.mul_mem hg hg', map_mul η g g'⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, S.one_mem, map_one η⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  neg_mem' := Submodule.neg_mem _

lemma closure_le_spanImageSubring (T : UltrametricSetting p η n n' j) (S : Subring K) :
    Subring.closure ((T.K' : Set P) ∪ η '' S) ≤ spanImageSubring T S := by
  rw [Subring.closure_le]
  rintro y (hy | ⟨g, hg, rfl⟩)
  · have : y = (⟨y, hy⟩ : T.K') • η 1 := by rw [map_one, Subfield.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, S.one_mem, rfl⟩)
  · exact Submodule.subset_span ⟨g, hg, rfl⟩

lemma exists_finset_subset_of_mem_span_image (T : UltrametricSetting p η n n' j) (S : Subring K) {z : P}
    (hz : z ∈ Submodule.span T.K' (η '' S)) :
    ∃ S0 : Finset K, (∀ g ∈ S0, g ∈ S) ∧ ∀ V : Submodule T.K' P, (∀ g ∈ S0, η g ∈ V) → z ∈ V := by
  classical
  obtain ⟨nn, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  have hg : ∀ i, ∃ a ∈ S, η a = (g i : P) := fun i => (g i).2
  choose a ha hae using hg
  refine ⟨Finset.univ.image a, fun x hx => ?_, fun V hV => Submodule.sum_mem _ fun i _ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact ha i
  · rw [← hae i]; exact Submodule.smul_mem _ _ (hV _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end SpanImageSubring
