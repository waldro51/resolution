module

public import Desingularization.LogResolution.ContractionFlows.BaseSeriesCoordinateChange
public import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
public import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
public import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictedSeriesSubst
public import Desingularization.CompleteValuedFields.NormIntegralElements

@[expose] public section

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
