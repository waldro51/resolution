module

public import Desingularization.LogResolution.ContractionFlows.BaseSeriesCoordinateChange
public import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
public import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
public import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictedSeriesSubst
public import Desingularization.CompleteValuedFields.NormIntegralElements

@[expose] public section

section TaylorEmbeddedCoords

section TaylorOfOrthonormalPBasis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open MvPowerSeries

section
variable {τ : Type*} {R : Type*} [CommRing R]

def VanishesBelowDegree (d : ℕ) (f : MvPowerSeries τ R) : Prop := ∀ K : τ →₀ ℕ, K.degree < d → coeff K f = 0

lemma VanishesBelowDegree.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries τ R}
    (h : ∀ i ∈ s, VanishesBelowDegree d (f i)) : VanishesBelowDegree d (∑ i ∈ s, f i) := fun K hK => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi K hK

lemma VanishesBelowDegree.mul {a b : ℕ} {f g : MvPowerSeries τ R} (hf : VanishesBelowDegree a f) (hg : VanishesBelowDegree b g) :
    VanishesBelowDegree (a + b) (f * g) := fun K hK => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma VanishesBelowDegree.mul_left {b : ℕ} (f : MvPowerSeries τ R) {g : MvPowerSeries τ R} (hg : VanishesBelowDegree b g) :
    VanishesBelowDegree b (f * g) := by
  simpa using (show VanishesBelowDegree 0 f from fun K hK => absurd hK (Nat.not_lt_zero _)).mul hg

lemma VanishesBelowDegree.pow {d : ℕ} {f : MvPowerSeries τ R} (hf : VanishesBelowDegree d f) : ∀ k : ℕ, VanishesBelowDegree (d * k) (f ^ k)
  | 0 => fun K hK => absurd hK (by simp)
  | k + 1 => by
    rw [pow_succ, mul_add, mul_one]
    exact (hf.pow k).mul hf

lemma vanishesBelowDegree_one_iff {f : MvPowerSeries τ R} : VanishesBelowDegree 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · intro h K hK
    have : K = 0 := by
      have h0 : K.degree = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff K).1 h0
    subst this
    rw [coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_vanishesBelowDegree {f : MvPowerSeries τ R} (h : ∀ K : τ →₀ ℕ, ∃ d, K.degree < d ∧ VanishesBelowDegree d f) :
    f = 0 := by
  ext K
  obtain ⟨d, hd, hf⟩ := h K
  rw [hf K hd, map_zero]

lemma charP_mvPowerSeries (p : ℕ) [CharP R p] : CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R))
    (fun a b h => by simpa using congrArg constantCoeff h) p

theorem ringHom_ext_of_pBasis {D : Type*} [CommRing D] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (u : ι → D)
    (hdec : ∀ x : D, ∃ a : (ι → Fin p) → D, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (F G : D →+* MvPowerSeries τ R) (hu : ∀ m, F (u m) = G (u m))
    (hc : ∀ x, constantCoeff (F x) = constantCoeff (G x)) : F = G := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have key : ∀ N x, VanishesBelowDegree (p ^ N) (F x - G x) := by
    intro N
    induction N with
    | zero => intro x; rw [pow_zero, vanishesBelowDegree_one_iff, map_sub, hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hdec x
      rw [ha]
      have : F (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - G (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
          ∑ I, (∏ m, F (u m) ^ (I m : ℕ)) * (F (a I) - G (a I)) ^ p := by
        simp only [map_sum, map_mul, map_prod, map_pow, hu]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [this, pow_succ]
      exact VanishesBelowDegree.sum _ fun I _ => VanishesBelowDegree.mul_left _ ((ih (a I)).pow p)
  ext x K
  have h := eq_zero_of_vanishesBelowDegree (f := F x - G x) fun K =>
    ⟨p ^ K.degree, Nat.lt_pow_self hp.out.one_lt, key _ x⟩
  rw [sub_eq_zero] at h
  rw [h]

theorem eq_C_constantCoeff_of_forall_exists_pow_eq {D : Type*} [CommRing D] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (F : D →+* MvPowerSeries τ R) (S : Set D) (hS : ∀ x ∈ S, ∃ y ∈ S, y ^ p = x) :
    ∀ x ∈ S, F x = C (constantCoeff (F x)) := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have key : ∀ N, ∀ x ∈ S, VanishesBelowDegree (p ^ N) (F x - C (constantCoeff (F x))) := by
    intro N
    induction N with
    | zero => intro x _; rw [pow_zero, vanishesBelowDegree_one_iff, map_sub, constantCoeff_C, sub_self]
    | succ N ih =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hS x hx
      have : F (y ^ p) - C (constantCoeff (F (y ^ p))) = (F y - C (constantCoeff (F y))) ^ p := by
        rw [sub_pow_char, map_pow, map_pow, map_pow]
      rw [this, pow_succ]
      exact (ih y hy).pow p
  intro x hx
  have h := eq_zero_of_vanishesBelowDegree (f := F x - C (constantCoeff (F x))) fun K =>
    ⟨p ^ K.degree, Nat.lt_pow_self hp.out.one_lt, key _ x hx⟩
  rwa [sub_eq_zero] at h

end

section
variable {σ τ : Type} {R : Type*} [CommRing R]

lemma hasSubst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero ha

lemma constantCoeff_subst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_eq_zero ha
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [hf]
  rw [subst_add hs, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hs ha (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]

lemma degree_le_order_prod_pow {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (d : σ →₀ ℕ) : (d.degree : ℕ∞) ≤ order (d.prod fun s e => a s ^ e) := by
  unfold Finsupp.prod
  refine le_trans ?_ (le_order_prod _ _)
  have : (d.degree : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) := by
    show ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) = _
    push_cast; rfl
  rw [this]
  exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (ha s)

lemma coeff_single_one_prod_pow_eq_zero {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (d : σ →₀ ℕ) (b : τ) (hd : d.degree ≠ 1) :
    coeff (Finsupp.single b 1) (d.prod fun s e => a s ^ e) = 0 := by
  classical
  by_cases h0 : d.degree = 0
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    simp [coeff_one]
  · apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (degree_le_order_prod_pow ha d)
    rw [Finsupp.degree_single]
    exact_mod_cast (by omega : 1 < d.degree)

lemma coeff_single_one_subst [Fintype σ] [DecidableEq σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) (b : τ) :
    coeff (Finsupp.single b 1) (subst a f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (a c) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_eq_zero ha
  rw [coeff_subst hs, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun c => Finsupp.single c 1)]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Finsupp.prod_single_index, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    apply hd
    have : d.degree ≠ 1 := fun h1 => by
      obtain ⟨c, hc⟩ := Desingularization.LogResolution.FiberSystems.TranslationComposition.exists_eq_single_of_degree_eq_one h1
      exact hne ⟨c, hc.symm⟩
    rw [coeff_single_one_prod_pow_eq_zero ha d b this, smul_zero]

lemma jacobianAtOrigin_eq_det_of_apply_inr {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {P : Type u}
    [NormedField P] (F : α ⊕ β → MvPowerSeries (α ⊕ β) P) (hF : ∀ b, F (Sum.inr b) = X (Sum.inr b)) :
    Desingularization.LogResolution.FiberSystems.jacobianAtOrigin F = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single (Sum.inl b) 1) (F (Sum.inl a))) := by
  unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
  have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)) =
      Matrix.fromBlocks (Matrix.of fun a b => coeff (Finsupp.single (Sum.inl b) 1) (F (Sum.inl a)))
        (Matrix.of fun a b => coeff (Finsupp.single (Sum.inr b) 1) (F (Sum.inl a))) 0 1 := by
    ext (a|a) (b|b)
    · simp
    · simp
    · simp [hF, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
    · by_cases h : a = b
      · subst h; simp [hF, coeff_X]
      · simp [hF, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ)), Matrix.one_apply, h, Ne.symm h]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

lemma jacobianAtOrigin_X {α : Type} [Fintype α] [DecidableEq α] {P : Type u} [NormedField P] :
    Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => (X a : MvPowerSeries α P)) = 1 := by
  unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
  have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (X a : MvPowerSeries α P)) = 1 := by
    ext a b
    by_cases h : a = b
    · subst h; simp [coeff_X]
    · simp [coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ)), Matrix.one_apply, h, Ne.symm h]
  rw [this, Matrix.det_one]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [CharP Q p]
  {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def taylorOfOrthonormalPBasis (hT : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) (E : Subfield Q) (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    E →+* MvPowerSeries σ Q :=
  (map E.subtype).comp (hT E σ u hu).exists.choose

variable (hT : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) (E : Subfield Q) (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma constantCoeff_taylorOfOrthonormalPBasis (x : E) : constantCoeff (taylorOfOrthonormalPBasis hT E u hu x) = x := by
  have h := (hT E σ u hu).exists.choose_spec
  simp [taylorOfOrthonormalPBasis, h.const]

lemma taylorOfOrthonormalPBasis_basis (s : σ) : taylorOfOrthonormalPBasis hT E u hu (u s) = C (u s : Q) + X s := by
  have h := (hT E σ u hu).exists.choose_spec
  simp [taylorOfOrthonormalPBasis, h.gen]

lemma norm_coeff_taylorOfOrthonormalPBasis_le (x : E) (I : σ →₀ ℕ) : ‖coeff I (taylorOfOrthonormalPBasis hT E u hu x)‖ ≤ ‖(x : Q)‖ := by
  have h := (hT E σ u hu).exists.choose_spec
  simpa [taylorOfOrthonormalPBasis] using h.le x I

lemma norm_coeff_taylorOfOrthonormalPBasis_sub_C_le (x : E) (I : σ →₀ ℕ) : ‖coeff I (taylorOfOrthonormalPBasis hT E u hu x - C (x : Q))‖ ≤ ‖(x : Q)‖ := by
  classical
  by_cases hI : I = 0
  · subst hI; simp [constantCoeff_taylorOfOrthonormalPBasis]
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    exact norm_coeff_taylorOfOrthonormalPBasis_le hT E u hu x I

end

end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end TaylorOfOrthonormalPBasis

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

noncomputable def sumFinZeroInclusion (n : ℕ) (Q : Type u) [CommRing Q] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  Sum.elim (fun a => X (Sum.inl a)) Fin.elim0

lemma constantCoeff_sumFinZeroInclusion (n : ℕ) (Q : Type u) [CommRing Q] (s : Fin n ⊕ Fin 0) : constantCoeff (sumFinZeroInclusion n Q s) = 0 := by
  rcases s with s | s
  · simp [sumFinZeroInclusion]
  · exact s.elim0

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma constantCoeff_baseSeries (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq l, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

noncomputable def embeddedBaseSeries (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (sumFinZeroInclusion n Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

lemma constantCoeff_embeddedBaseSeries (l : Fin (j + 1)) : constantCoeff (embeddedBaseSeries Z l) = 0 := by
  rw [embeddedBaseSeries, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_sumFinZeroInclusion n Z.E.Q), constantCoeff_map, constantCoeff_baseSeries, map_zero]

noncomputable def baseSeriesSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedBaseSeries Z) fun _ => X (Sum.inr 0)

lemma constantCoeff_baseSeriesSumVar (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (baseSeriesSumVar Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_embeddedBaseSeries Z s
  · simp [baseSeriesSumVar]

lemma embedding_mem_imageAmbientField (y : Y.T.K') : Z.E.i (y : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨(y : P), Y.T.le₂ y.2, rfl⟩

lemma hasBoundedCoeffs_C (c : Z.N₀) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C c : PowerSeries Z.N₀) := by
  refine ⟨‖c‖, fun I => ?_⟩
  rw [show (PowerSeries.C c : PowerSeries Z.N₀) = MvPowerSeries.C c from rfl, coeff_C]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

lemma embedding_mem_coeffSubfield (y : Y.T.K') : Z.E.i (y : P) ∈ Z.Kb := by
  have h := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i y, embedding_mem_imageAmbientField Z y⟩, hasBoundedCoeffs_C Z _⟩ (fun m => by
    by_cases hm : m = 0
    · subst hm; exact ⟨y, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C, hm]⟩)
  rwa [Z.Z.cst ⟨Z.E.i y, embedding_mem_imageAmbientField Z y⟩ _ rfl] at h

noncomputable def embeddingToCoeffSubfield : Y.T.K' →+* Z.Kb :=
  ((Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype).codRestrict Z.Kb fun y => embedding_mem_coeffSubfield Z y

@[simp] lemma coe_embeddingToCoeffSubfield (y : Y.T.K') : (embeddingToCoeffSubfield Z y : Z.E.Q) = Z.E.i (y : P) := rfl

noncomputable def kappaBoundedSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (embedding_mem_imageAmbientField Z _)⟩, ‖x‖, fun I => by
      show ‖(⟨(-1) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P), _⟩ : Z.N₀)‖ ≤ ‖x‖
      have h := W.le x (I ())
      have : ‖(-1 : Z.E.Q) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ =
          ‖((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact this.trans_le h⟩

lemma coeffFieldEmbedding_eq_eval_kappaBoundedSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (kappaBoundedSeries Z x) :=
  Z.κ_eq x (kappaBoundedSeries Z x) fun m => by simp [kappaBoundedSeries]

lemma coeffFieldEmbedding_mem_coeffSubfield (x : Y.T.K') : Z.κ x ∈ Z.Kb := by
  rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries]
  refine Z.Kb_mem _ fun m => ⟨(-1) ^ m * PowerSeries.coeff m (W.ψ x), ?_⟩
  simp [kappaBoundedSeries]

noncomputable def coeffFieldEmbeddingToCoeffSubfield : Y.T.K' →+* Z.Kb := Z.κ.codRestrict Z.Kb fun x => coeffFieldEmbedding_mem_coeffSubfield Z x

@[simp] lemma coe_coeffFieldEmbeddingToCoeffSubfield (y : Y.T.K') : (coeffFieldEmbeddingToCoeffSubfield Z y : Z.E.Q) = Z.κ y := rfl

variable [CharP Z.E.Q p]

noncomputable def taylorEmbeddedCoords (hT : ExistsUniqueTaylorMap.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorOfOrthonormalPBasis hT Z.Kb Z.ue Z.opb_e

noncomputable def taylorCoeffCoords (hT : ExistsUniqueTaylorMap.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorOfOrthonormalPBasis hT Z.Kb Z.us Z.opb_s

variable [Fact p.Prime] (hT : ExistsUniqueTaylorMap.{u} p)

theorem taylor_inclusion_coeffSubfield (x : Z.Kb) : Z.taylor (Subfield.inclusion Z.Kb_le x) = subst (baseSeriesSumVar Z) (taylorEmbeddedCoords Z hT x) := by
  have hA : HasSubst (baseSeriesSumVar Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z)
  have h0 : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_sumFinZeroInclusion n Z.E.Q)
  have := ringHom_ext_of_pBasis (τ := Fin n ⊕ Fin 1) p Z.ue Z.opb_e.1 (Z.taylor.comp (Subfield.inclusion Z.Kb_le))
    ((substAlgHom hA).toRingHom.comp (taylorEmbeddedCoords Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      have hv : ((Subfield.inclusion Z.Kb_le (Z.ue (Sum.inl l)) : Z.N) : Z.E.Q) =
          Z.E.i ((⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ : Y.T.KK) : P) := Z.ue_eq.1 l
      have hst : Y.T.taylor ⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ = Y.T.st l + C ((Y.T.u l : Y.T.K') : P) := by
        rw [Y.T.st_eq l]; ring
      rw [Z.tay₀ _ _ hv, hst, map_add, map_C, subst_add h0, subst_C]
      simp only [baseSeriesSumVar, embeddedBaseSeries, sumFinZeroInclusion, Sum.elim_inl]
      rw [Z.ue_eq.1 l, add_comm]; rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      have he : Subfield.inclusion Z.Kb_le (Z.ue (Sum.inr 0)) = Z.ε (Sum.inr 0) := by
        apply Subtype.ext
        rw [Z.ε_eq.2 0]
        exact Z.ue_eq.2 0
      rw [he, Z.taylor_ambientCoords, Z.ε_eq.2 0, Z.ue_eq.2 0]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [Z.constantCoeff_taylor, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z), taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis]
    rfl

lemma hasSubst_X_inl : HasSubst (fun l : Fin (j + 1) => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) :=
  hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _

theorem taylorEmbeddedCoords_embeddingToCoeffSubfield (y : Y.T.K') : taylorEmbeddedCoords Z hT (embeddingToCoeffSubfield Z y) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.tay' y)) := by
  have hI := hasSubst_X_inl Z
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Y.T.u Y.T.opb.1 ((taylorEmbeddedCoords Z hT).comp (embeddingToCoeffSubfield Z))
    ((substAlgHom hI).toRingHom.comp ((map (Z.E.i : P →+* Z.E.Q)).comp Y.tay')) ?_ ?_
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      using congrArg (fun F => F y) this
  · intro l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have he : embeddingToCoeffSubfield Z (Y.T.u l) = Z.ue (Sum.inl l) := Subtype.ext (Z.ue_eq.1 l).symm
    rw [he, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Y.tay'_u, map_add, map_C, map_X, subst_add hI, subst_C, subst_X hI, Z.ue_eq.1 l]
    rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_subst_of_constantCoeff_eq_zero (fun l => constantCoeff_X _), constantCoeff_map, Y.tay'_c]
    rfl

theorem taylorEmbeddedCoords_embeddingToCoeffSubfield_of_mem (y : Y.T.K') (hy : (y : P) ∈ Y.T.P₀) : taylorEmbeddedCoords Z hT (embeddingToCoeffSubfield Z y) = C (Z.E.i (y : P)) := by
  have h := eq_C_constantCoeff_of_forall_exists_pow_eq p ((taylorEmbeddedCoords Z hT).comp (embeddingToCoeffSubfield Z)) {x | (x : P) ∈ Y.T.P₀} (fun x hx => by
    obtain ⟨z, hz, hzx⟩ := Y.T.P₀_perf x hx
    exact ⟨⟨z, Y.T.le₁ hz⟩, hz, Subtype.ext (by simpa using hzx)⟩) y hy
  rw [RingHom.comp_apply] at h
  rw [h, taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis]
  rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end TaylorEmbeddedCoords

section FlowDisplacement

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

noncomputable def substNoneNegInr (j : ℕ) (Q : Type u) [CommRing Q] : Option (Fin (j + 1)) → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Q :=
  fun o => o.elim (-X (Sum.inr 0)) fun l' => X (Sum.inl l')

lemma constantCoeff_substNoneNegInr (j : ℕ) (Q : Type u) [CommRing Q] (o : Option (Fin (j + 1))) : constantCoeff (substNoneNegInr j Q o) = 0 := by
  rcases o with _ | o <;> simp [substNoneNegInr]

noncomputable def substInrZero (j : ℕ) (Q : Type u) [CommRing Q] : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1)) Q :=
  Sum.elim (fun l => X l) fun _ => 0

lemma constantCoeff_substInrZero (j : ℕ) (Q : Type u) [CommRing Q] (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (substInrZero j Q s) = 0 := by
  rcases s with s | s <;> simp [substInrZero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

noncomputable def flowSeriesSubst (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  subst (substNoneNegInr j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma constantCoeff_flowSeriesSubst (l : Fin (j + 1)) : constantCoeff (flowSeriesSubst Z l) = 0 := by
  rw [flowSeriesSubst, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q), constantCoeff_map, (W.flow.1 l).2, map_zero]

noncomputable def flowSeriesSumZero : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (flowSeriesSubst Z) fun _ => 0

lemma constantCoeff_flowSeriesSumZero (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (flowSeriesSumZero Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_flowSeriesSubst Z s
  · simp [flowSeriesSumZero]

noncomputable def flowDisplacement (m : Fin (j + 1)) : Y.T.K' := if m = Fin.last j then W.lam else 0

lemma flowDisplacement_mem_perfectSubfield (m : Fin (j + 1)) : ((flowDisplacement (W := W) m : Y.T.K') : P) ∈ Y.T.P₀ := by
  unfold flowDisplacement; split_ifs
  · exact W.lam_mem.1
  · exact zero_mem _

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
include htt

lemma flowHom_eq_C_add_C_mul_X (m : Fin (j + 1)) :
    W.ψ (tt m) = PowerSeries.C (tt m) + PowerSeries.C (flowDisplacement (W := W) m) * PowerSeries.X := by
  unfold flowDisplacement
  by_cases h : m = Fin.last j
  · subst h; rw [if_pos rfl]; exact W.mv _ (htt _)
  · rw [if_neg h, map_zero, zero_mul, add_zero]
    refine W.apply_eq_C_of_base _ _ ?_ (htt m)
    exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, Fin.val_lt_last h, rfl⟩

omit htt in
lemma hasBoundedCoeffs_of_norm_coeff_le (f : PowerSeries Z.N₀) (c : ℝ) (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨c, fun I => by rw [← PowerSeries.coeff_def (s := I) rfl]; exact h _⟩

lemma coeffFieldEmbedding_eq_sub_flowDisplacement_mul (m : Fin (j + 1)) (x c : Y.T.K') (hx : x = tt m) (hc : c = flowDisplacement (W := W) m) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  have hco : ∀ r, PowerSeries.coeff r (W.ψ x) = (if r = 0 then x else 0) + (if r = 1 then c else 0) := by
    intro r
    rw [hx, flowHom_eq_C_add_C_mul_X htt m, ← hc, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> simp
  let a : Z.N₀ := ⟨Z.E.i (x : P), embedding_mem_imageAmbientField Z x⟩
  let cN : Z.N₀ := ⟨Z.E.i (c : P), embedding_mem_imageAmbientField Z c⟩
  let g1 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, hasBoundedCoeffs_C Z a⟩
  let gc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN, hasBoundedCoeffs_C Z cN⟩
  let gX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, hasBoundedCoeffs_of_norm_coeff_le Z _ 1 fun r => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
  let g2 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN * PowerSeries.X, hasBoundedCoeffs_of_norm_coeff_le Z _ ‖cN‖ fun r => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, norm_mul]; split_ifs <;> simp⟩
  have h1 : Z.Z.ζ g1 = Z.Z.ζ (kappaBoundedSeries Z x) + Z.Z.ζ g2 := Z.Z.add (kappaBoundedSeries Z x) g2 g1 (by
    ext r
    simp only [g1, g2, kappaBoundedSeries, a, cN, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hco]
    rcases r with _ | _ | r <;> simp)
  have h2 : Z.Z.ζ g2 = Z.Z.ζ gc * Z.Z.ζ gX := Z.Z.mul gc gX g2 rfl
  rw [Z.Z.cst a g1 rfl] at h1
  rw [Z.Z.cst cN gc rfl, Z.b₀_eq gX rfl] at h2
  rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries, eq_sub_iff_add_eq, ← h2, ← h1]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

theorem subst_flowSeriesSumZero_normalFormSeries (m : Fin (j + 1)) :
    subst (flowSeriesSumZero Z) (subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m))) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) - C (Z.E.i (flowDisplacement (W := W) m : P)) * X (Sum.inr 0) := by
  have hI := hasSubst_X_inl Z
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have hG : HasSubst (substNoneNegInr j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q)
  have hφ : HasSubst W.φ := hasSubst_of_constantCoeff_eq_zero fun l => (W.flow.1 l).2
  have hφi : HasSubst (fun o => map (Z.E.i : P →+* Z.E.Q) (W.φ o)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => by rw [constantCoeff_map, (W.flow.1 l).2, map_zero]
  have hsome : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) P)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  have hsomeQ : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  rw [subst_comp_subst_apply hI hρ]
  have e1 : (fun l => subst (flowSeriesSumZero Z) ((X (Sum.inl l)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) =
      fun l => subst (substNoneNegInr j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    funext fun l => by rw [subst_X hρ]; rfl
  rw [e1, ← subst_comp_subst_apply hφi hG, ← map_subst hφ, W.flow.2.2 m, map_add, map_subst hsome]
  simp only [map_X]
  rw [subst_add hG, subst_comp_subst_apply hsomeQ hG]
  have e3 : (fun l => subst (substNoneNegInr j Z.E.Q) ((X (some l)) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q) :=
    funext fun l => by rw [subst_X hG]; rfl
  rw [e3]
  by_cases h : m = Fin.last j
  · rw [if_pos h, map_mul, map_C, map_X, subst_mul hG, subst_C, subst_X hG]
    simp [flowDisplacement, h, substNoneNegInr]
    ring
  · simp [flowDisplacement, h]
    rw [← coe_substAlgHom hG, map_zero]

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
include htt htay hdec

theorem taylorEmbeddedCoords_coeffFieldEmbedding_eq_subst (y : Y.T.K') : taylorEmbeddedCoords Z hT (coeffFieldEmbeddingToCoeffSubfield Z y) = subst (flowSeriesSumZero Z) (taylorEmbeddedCoords Z hT (coeffFieldEmbeddingToCoeffSubfield Z y)) := by
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p tt hdec ((taylorEmbeddedCoords Z hT).comp (coeffFieldEmbeddingToCoeffSubfield Z))
    ((substAlgHom hρ).toRingHom.comp ((taylorEmbeddedCoords Z hT).comp (coeffFieldEmbeddingToCoeffSubfield Z))) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F y) this
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have hk : coeffFieldEmbeddingToCoeffSubfield Z (tt m) = embeddingToCoeffSubfield Z (tt m) - embeddingToCoeffSubfield Z (flowDisplacement (W := W) m) * Z.ue (Sum.inr 0) := by
      apply Subtype.ext
      rw [coe_coeffFieldEmbeddingToCoeffSubfield, coeffFieldEmbedding_eq_sub_flowDisplacement_mul Z htt m _ _ rfl rfl, ← Z.ue_eq.2 0]
      rfl
    have hb : taylorEmbeddedCoords Z hT (Z.ue (Sum.inr 0)) = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Z.ue_eq.2 0]
    rw [hk, map_sub, map_mul, taylorEmbeddedCoords_embeddingToCoeffSubfield_of_mem Z hT _ (flowDisplacement_mem_perfectSubfield m), hb, taylorEmbeddedCoords_embeddingToCoeffSubfield Z hT, htay, subst_sub hρ,
      subst_mul hρ, subst_C, subst_add hρ, subst_C, subst_X hρ, subst_flowSeriesSumZero_normalFormSeries]
    simp only [flowSeriesSumZero, Sum.elim_inr]
    ring
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)]

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end FlowDisplacement

section TaylorDifference

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def coeffTaylorDifference (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorEmbeddedCoords Z hT (Z.us (Sum.inl l)) - C (Z.κ (Y.T.u l))

noncomputable def taylorDifferenceAtZero (l : Fin (j + 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q := subst (substInrZero j Z.E.Q) (coeffTaylorDifference Z hT l)

omit [CharP Z.E.Q p] in
lemma norm_baseCoords_le_one (l : Fin (j + 1)) : ‖(Y.T.u l : P)‖ ≤ 1 :=
  (Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 l

lemma constantCoeff_coeffTaylorDifference (l : Fin (j + 1)) : constantCoeff (coeffTaylorDifference Z hT l) = 0 := by
  rw [coeffTaylorDifference, map_sub, taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_C, Z.us_eq.1 l, sub_self]

lemma norm_coeff_coeffTaylorDifference_le_one (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorDifference Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfOrthonormalPBasis_sub_C_le hT Z.Kb Z.ue Z.opb_e (Z.us (Sum.inl l)) I
  rw [Z.us_eq.1 l, Z.κ_iso] at h
  exact h.trans (norm_baseCoords_le_one l)

section
variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
include htt htay hdec

theorem coeffTaylorDifference_eq_subst (l : Fin (j + 1)) : coeffTaylorDifference Z hT l = subst (flowSeriesSubst Z) (taylorDifferenceAtZero Z hT l) := by
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have hΦ : HasSubst (flowSeriesSubst Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSubst Z)
  rw [taylorDifferenceAtZero, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q)) hΦ]
  have e : (fun s => subst (flowSeriesSubst Z) (substInrZero j Z.E.Q s)) = flowSeriesSumZero Z := by
    funext s
    rcases s with s | s
    · simp only [substInrZero, Sum.elim_inl, flowSeriesSumZero]; rw [subst_X hΦ]
    · simp only [substInrZero, Sum.elim_inr, flowSeriesSumZero]; rw [← coe_substAlgHom hΦ, map_zero]
  rw [e]
  have hk : coeffFieldEmbeddingToCoeffSubfield Z (Y.T.u l) = Z.us (Sum.inl l) := Subtype.ext (Z.us_eq.1 l).symm
  have h := taylorEmbeddedCoords_coeffFieldEmbedding_eq_subst Z hT htt htay hdec (Y.T.u l)
  rw [hk] at h
  rw [coeffTaylorDifference, subst_sub hρ, subst_C, ← h]

end

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end TaylorDifference

section TaylorDifferenceSumVar

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

lemma norm_coeff_X_le_one {σ : Type} {Q : Type u} [NormedField Q] (s : σ) (I : σ →₀ ℕ) :
    ‖coeff I (X s : MvPowerSeries σ Q)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

lemma coeffNormLeOne_substInrZero (j : ℕ) (Q : Type u) [NormedField Q] (s : Fin (j + 1) ⊕ Fin 1) : CoeffNormLeOne (substInrZero j Q s) := by
  intro I
  rcases s with s | s
  · exact norm_coeff_X_le_one s I
  · simp [substInrZero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def embeddedTaylorDifference (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorCoeffCoords Z hT (Z.ue (Sum.inl l)) - C (Z.E.i (Y.T.u l : P))

noncomputable def coeffTaylorDifferenceSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (coeffTaylorDifference Z hT) fun _ => X (Sum.inr 0)

noncomputable def embeddedTaylorDifferenceSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedTaylorDifference Z hT) fun _ => X (Sum.inr 0)

lemma norm_coeff_embeddedTaylorDifference_le_one (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorDifference Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfOrthonormalPBasis_sub_C_le hT Z.Kb Z.us Z.opb_s (Z.ue (Sum.inl l)) I
  rw [Z.ue_eq.1 l, Z.E.iso] at h
  exact h.trans (norm_baseCoords_le_one l)

lemma constantCoeff_coeffTaylorDifferenceSumVar (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (coeffTaylorDifferenceSumVar Z hT s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_coeffTaylorDifference Z hT s
  · simp [coeffTaylorDifferenceSumVar]

lemma norm_coeff_coeffTaylorDifferenceSumVar_le_one (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorDifferenceSumVar Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_coeffTaylorDifference_le_one Z hT s I
  · exact norm_coeff_X_le_one _ I

lemma norm_coeff_embeddedTaylorDifferenceSumVar_le_one (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorDifferenceSumVar Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_embeddedTaylorDifference_le_one Z hT s I
  · exact norm_coeff_X_le_one _ I

omit [CharP Z.E.Q p] hp in
lemma coeffBaseCoords_inr_zero : Z.us (Sum.inr 0) = Z.ue (Sum.inr 0) :=
  Subtype.ext ((Z.us_eq.2 0).trans (Z.ue_eq.2 0).symm)

theorem taylorEmbeddedCoords_eq_subst_taylorCoeffCoords (x : Z.Kb) : taylorEmbeddedCoords Z hT x = subst (coeffTaylorDifferenceSumVar Z hT) (taylorCoeffCoords Z hT x) := by
  have hA : HasSubst (coeffTaylorDifferenceSumVar Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Z.us Z.opb_s.1 (taylorEmbeddedCoords Z hT)
    ((substAlgHom hA).toRingHom.comp (taylorCoeffCoords Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      simp only [coeffTaylorDifferenceSumVar, Sum.elim_inl, coeffTaylorDifference]
      rw [Z.us_eq.1 l]
      ring
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA, coeffBaseCoords_inr_zero, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT), taylorEmbeddedCoords, taylorCoeffCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_taylorOfOrthonormalPBasis]

theorem subst_coeffTaylorDifferenceSumVar_embedded_eq_X (w : Fin (j + 1) ⊕ Fin 1) : subst (coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT w) = X w := by
  have hA : HasSubst (coeffTaylorDifferenceSumVar Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT)
  rcases w with l | a
  · have h := taylorEmbeddedCoords_eq_subst_taylorCoeffCoords Z hT (Z.ue (Sum.inl l))
    have h2 : taylorCoeffCoords Z hT (Z.ue (Sum.inl l)) = C (Z.E.i (Y.T.u l : P)) + embeddedTaylorDifference Z hT l := by
      rw [embeddedTaylorDifference]
      ring
    rw [h2, subst_add hA, subst_C, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Z.ue_eq.1 l] at h
    simp only [embeddedTaylorDifferenceSumVar, Sum.elim_inl]
    exact (add_left_cancel h).symm
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp only [embeddedTaylorDifferenceSumVar, Sum.elim_inr]
    rw [subst_X hA]
    rfl

theorem norm_jacobianAtOrigin_coeffTaylorDifferenceSumVar : ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ = 1 := by
  have h := TranslationComposition.jacobianAtOrigin_subst (constantCoeff_coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT)
  have e : (fun a => subst (coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT a)) = fun a => X a := funext (subst_coeffTaylorDifferenceSumVar_embedded_eq_X Z hT)
  rw [e, jacobianAtOrigin_X] at h
  have h1 : ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_coeffTaylorDifferenceSumVar_le_one Z hT a _
  have h2 : ‖jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_embeddedTaylorDifferenceSumVar_le_one Z hT a _
  have h3 : 1 = ‖jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT)‖ * ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ := by rw [← norm_mul, ← h, norm_one]
  nlinarith [norm_nonneg (jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)), norm_nonneg (jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT))]

lemma coeff_single_one_taylorDifferenceAtZero (a b : Fin (j + 1)) :
    coeff (Finsupp.single b 1) (taylorDifferenceAtZero Z hT a) = coeff (Finsupp.single (Sum.inl b) 1) (coeffTaylorDifference Z hT a) := by
  rw [taylorDifferenceAtZero, coeff_single_one_subst (constantCoeff_substInrZero j Z.E.Q), Fintype.sum_sum_type]
  simp [substInrZero, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]

theorem isAutFixingOrigin_taylorDifferenceAtZero : FiberSystems.IsAutFixingOrigin (taylorDifferenceAtZero Z hT) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · exact RestrictTaylor.norm_coeff_subst_le (coeffNormLeOne_substInrZero j Z.E.Q) (constantCoeff_substInrZero j Z.E.Q) (norm_coeff_coeffTaylorDifference_le_one Z hT m) I
  · rw [taylorDifferenceAtZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q), constantCoeff_coeffTaylorDifference]
    simp
  · rw [TranslationComposition.constantCoeff_jacobian]
    have hF : ∀ b, coeffTaylorDifferenceSumVar Z hT (Sum.inr b) = X (Sum.inr b) := fun b => by
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      rfl
    have e : jacobianAtOrigin (taylorDifferenceAtZero Z hT) = jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT) := by
      rw [jacobianAtOrigin_eq_det_of_apply_inr _ hF]
      unfold jacobianAtOrigin
      congr 1
      ext a b
      simp only [Matrix.of_apply, coeff_single_one_taylorDifferenceAtZero, coeffTaylorDifferenceSumVar, Sum.elim_inl]
    rw [e, norm_jacobianAtOrigin_coeffTaylorDifferenceSumVar]
  · rw [taylorDifferenceAtZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q), constantCoeff_coeffTaylorDifference]

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end TaylorDifferenceSumVar

section BaseSeriesCoordChange

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

theorem existsBaseSeriesCoordChange {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : ExistsUniqueTaylorMap.{u} p) (hPB : ExistsNormalFormPBasis k p) : ExistsBaseSeriesCoordChange k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z
  obtain ⟨tt, htt, htay, hdec⟩ := hPB K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  refine ⟨taylorDifferenceAtZero Z hT, isAutFixingOrigin_taylorDifferenceAtZero Z hT, fun m x hx => ?_⟩
  have hA : HasSubst (baseSeriesSumVar Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z)
  have hΦ : HasSubst (flowSeriesSubst Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSubst Z)
  have hG : HasSubst (substNoneNegInr j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q)
  have hxe : x = Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) :=
    Subtype.ext (hx.trans (Z.us_eq.1 m).symm)
  have hte : taylorEmbeddedCoords Z hT (Z.us (Sum.inl m)) = C (Z.κ (Y.T.u m)) + coeffTaylorDifference Z hT m := by
    rw [coeffTaylorDifference]; ring
  have hval : ((Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) : Z.N) : Z.E.Q) = Z.κ (Y.T.u m) :=
    Z.us_eq.1 m
  rw [hxe, taylor_inclusion_coeffSubfield Z hT, hte, subst_add hA, subst_C, coeffTaylorDifference_eq_subst Z hT htt htay hdec m,
    subst_comp_subst_apply hΦ hA, hval, add_sub_cancel_left]
  congr 1
  funext l
  rw [flowSeriesSubst, subst_comp_subst_apply hG hA]
  congr 1
  funext o
  rcases o with _ | o
  · simp only [substNoneNegInr, Option.elim]
    rw [← coe_substAlgHom hA, map_neg, coe_substAlgHom, subst_X hA]
    rfl
  · simp only [substNoneNegInr, Option.elim]
    rw [subst_X hA]
    rfl

end Desingularization.LogResolution.ArtinSchreierFlows

end BaseSeriesCoordChange
