module

public import Desingularization.LogResolution.ContractionFlows.TaylorSubstitution
public import Desingularization.LogResolution.ContractionFlows.UnitBallCoefficients
public import Desingularization.LogResolution.ContractionFlows.CompositumSubfield
public import Desingularization.LogResolution.ContractionFlows.StartAnchor

@[expose] public section

section AevalMonomialExpansion

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section

lemma coeffNormLeOne_one_mvPowerSeries_fin {P : Type u} [NormedField P] {m : ℕ} : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (1 : MvPowerSeries (Fin m) P) :=
  fun I => by rw [coeff_one]; split_ifs <;> simp

lemma coeffNormLeOne_mul_of_isUltrametricDist {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}
    {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne f) (hg : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne g) : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (f * g) := fun I => by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I
  rwa [one_mul] at this

lemma aeval_monomial_eq_algebraMap_mul_prod {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    (y : Fin m → S) (β : Fin m →₀ ℕ) (a : R) :
    MvPolynomial.aeval y (MvPolynomial.monomial β a) = algebraMap R S a * ∏ l, y l ^ β l := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  simp

lemma aeval_eq_sum_algebraMap_mul_prod {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    (y : Fin m → S) (G : MvPolynomial (Fin m) R) :
    MvPolynomial.aeval y G = ∑ β ∈ G.support, algebraMap R S (G.coeff β) * ∏ l, y l ^ β l := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun β _ => aeval_monomial_eq_algebraMap_mul_prod y β _

lemma coeff_algebraMap_mul {R : Type*} [CommRing R] {σ : Type} (I : σ →₀ ℕ) (a : R)
    (F : MvPowerSeries σ R) : coeff I (algebraMap R (MvPowerSeries σ R) a * F) = a * coeff I F := by
  rw [← Algebra.smul_def, MvPowerSeries.coeff_smul]

theorem exists_norm_coeff_le_aeval_map_of_isometry {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
    [IsUltrametricDist Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {m : ℕ}
    (y : Fin m → MvPowerSeries (Fin m) P) (hy : ∀ l, Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖) :
    ∀ (G : MvPolynomial (Fin m) Q) I, ∃ I',
      ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval (fun l => MvPowerSeries.map i (y l)) G)‖ := by
  classical
  intro G I
  by_cases hI : I ∈ G.support
  swap
  · refine ⟨0, ?_⟩
    rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact norm_nonneg _
  set f : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) → P := fun β I' => coeff I' (∏ l, y l ^ β l) with hf
  have hint : ∀ β ∈ G.support, ∀ I', ‖f β I'‖ ≤ 1 := by
    intro β _ I'
    have : Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (∏ l, y l ^ β l) := by
      refine Finset.prod_induction _ (fun g => Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne g) (fun a b ha hb => coeffNormLeOne_mul_of_isUltrametricDist ha hb)
        coeffNormLeOne_one_mvPowerSeries_fin ?_
      intro l _
      induction β l with
      | zero => simpa using coeffNormLeOne_one_mvPowerSeries_fin
      | succ n ih => rw [pow_succ]; exact coeffNormLeOne_mul_of_isUltrametricDist ih (hy l)
    exact this I'
  have horth : RowsOrthonormal G.support f := by
    intro c α hα
    set Gc : MvPolynomial (Fin m) P := ∑ β ∈ G.support, MvPolynomial.monomial β (c β) with hGc
    obtain ⟨I', hI'⟩ := hind Gc α
    refine ⟨I', ?_⟩
    have h1 : Gc.coeff α = c α := by
      rw [hGc, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' G.support α, if_pos hα]
    have h2 : coeff I' (MvPolynomial.aeval y Gc) = ∑ β ∈ G.support, c β * f β I' := by
      rw [hGc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial_eq_algebraMap_mul_prod, coeff_algebraMap_mul]
    rw [← h1, ← h2]
    exact hI'
  obtain ⟨I', hI'⟩ := exists_norm_le_norm_sum_map_of_rowsOrthonormal i hi _ G.support f rfl hint horth (fun β => G.coeff β) I hI
  refine ⟨I', ?_⟩
  convert hI' using 2
  rw [aeval_eq_sum_algebraMap_mul_prod, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coeff_algebraMap_mul]
  congr 1
  simp only [hf, ← map_pow, ← map_prod, MvPowerSeries.coeff_map]

end

section

lemma mul_mem_span_range {Q : Type u} [Field Q] {σ : Type} {L : Type u} [Ring L] (Ks : Subfield Q)
    (Ψ : L →+* MvPowerSeries σ Q) {a b : MvPowerSeries σ Q}
    (ha : a ∈ Submodule.span Ks (Set.range Ψ)) (hb : b ∈ Submodule.span Ks (Set.range Ψ)) :
    a * b ∈ Submodule.span Ks (Set.range Ψ) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h', rfl⟩ := hy
      exact Submodule.subset_span ⟨h * h', map_mul _ _ _⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [Subfield.smul_def, mul_smul_comm, ← Subfield.smul_def]
      exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [Subfield.smul_def, smul_mul_assoc, ← Subfield.smul_def]
    exact Submodule.smul_mem _ _ hx

theorem mem_span_range_of_mem_closure {Q : Type u} [Field Q] {σ : Type} {L : Type u} [Ring L] (Ks N : Subfield Q)
    (Lr : Subring Q) (hKs : Ks ≤ N) (hLr : Lr ≤ N.toSubring) (R : N →+* MvPowerSeries σ Q)
    (Ψ : L →+* MvPowerSeries σ Q)
    (hK : ∀ a : N, (a : Q) ∈ Ks → R a = C (a : Q)) (hL : ∀ a : N, (a : Q) ∈ Lr → ∃ h, R a = Ψ h) :
    ∀ w : N, (w : Q) ∈ Subring.closure ((Ks : Set Q) ∪ Lr) → R w ∈ Submodule.span Ks (Set.range Ψ) := by
  have hcl : Subring.closure ((Ks : Set Q) ∪ Lr) ≤ N.toSubring :=
    Subring.closure_le.2 (Set.union_subset (fun x hx => hKs hx) (fun x hx => hLr hx))
  suffices H : ∀ x (hx : x ∈ Subring.closure ((Ks : Set Q) ∪ Lr)),
      R ⟨x, hcl hx⟩ ∈ Submodule.span Ks (Set.range Ψ) by
    intro w hw
    exact H w hw
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · rw [hK ⟨x, hcl (Subring.subset_closure (Or.inl hx))⟩ hx]
      have : (C x : MvPowerSeries σ Q) = (⟨x, hx⟩ : Ks) • Ψ 1 := by
        rw [map_one, Subfield.smul_def, MvPowerSeries.smul_eq_C_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · obtain ⟨h, hh⟩ := hL ⟨x, hcl (Subring.subset_closure (Or.inr hx))⟩ hx
      rw [hh]
      exact Submodule.subset_span ⟨h, rfl⟩
  | zero =>
    have : (⟨0, hcl (zero_mem _)⟩ : N) = 0 := rfl
    rw [this, map_zero]
    exact Submodule.zero_mem _
  | one =>
    have : (⟨1, hcl (one_mem _)⟩ : N) = 1 := rfl
    rw [this, map_one, ← map_one Ψ]
    exact Submodule.subset_span ⟨1, rfl⟩
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hcl (add_mem hx hy)⟩ : N) = ⟨x, hcl hx⟩ + ⟨y, hcl hy⟩ := rfl
    rw [this, map_add]
    exact Submodule.add_mem _ ihx ihy
  | neg x hx ihx =>
    have : (⟨-x, hcl (neg_mem hx)⟩ : N) = -⟨x, hcl hx⟩ := rfl
    rw [this, map_neg]
    exact Submodule.neg_mem _ ihx
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hcl (mul_mem hx hy)⟩ : N) = ⟨x, hcl hx⟩ * ⟨y, hcl hy⟩ := rfl
    rw [this, map_mul]
    exact mul_mem_span_range Ks Ψ ihx ihy

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

end AevalMonomialExpansion

section BasisCoordinateSums

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

lemma sum_mul_apply_mul_eq_sum_mul_sum {Q : Type u} [Field Q] (S : Subfield Q) {m : ℕ} (A B : Matrix (Fin m) (Fin m) S)
    (v : Fin m → Q) (a : Fin m) :
    ∑ l, (((A * B) a l : S) : Q) * v l = ∑ b, ((A a b : S) : Q) * ∑ l, ((B b l : S) : Q) * v l := by
  simp only [Matrix.mul_apply]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

theorem exists_coords_basis_eq_sum_mul (Z : FlowStartData W) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (M' : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb) (hMu : IsUnit M'.det)
    (hMW : WoundFrames.IsFrameDistLE M' (Δ.Fr.M.map (embeddingHom Z)) 1)
    (halg : ∀ a l, IsAlgebraic (compositumClosure Z) ((M' a l : Z.Kb) : Z.E.Q)) :
    ∃ (x : Fin Δ.Fr.m → Z.N) (V : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb), (∀ a b, ‖V a b‖ ≤ 1) ∧
      (∀ a, ‖x a‖ ≤ 1 ∧ ∃ x' : Z.E.Q, ‖x' - x a‖ < 1 ∧ IsAlgebraic (compositumSubfield Z) x') ∧
      ∀ b, Z.E.i (F.x (Fin.cast Δ.em b)) = ∑ a, ((V b a : Z.Kb) : Z.E.Q) * x a := by
  classical
  have : IsAlgClosed Z.E.Q := Z.E.big.ac
  set A' := Δ.Fr.M.map (embeddingHom Z) with hA'
  have hAu : IsUnit A'.det := isUnit_det_of_lowerTriangular A' (fun a => by
      show embeddingHom Z (Δ.Fr.M a a) ≠ 0
      exact (map_ne_zero _).2 (Δ.Fr.diag a).2) (fun a l h => by
      show embeddingHom Z (Δ.Fr.M a l) = 0
      rw [Δ.Fr.tri a l h, map_zero])
  let hv : Fin Δ.Fr.m → Z.E.Q := fun l => Z.E.i (η (F.h (Fin.cast Δ.em l)))
  have hvN : ∀ l, hv l ∈ Z.N := fun l => embedding_mem_ambientField Z (Y.T.L_le _)
  let ix : Fin Δ.Fr.m → Z.E.Q := fun b => Z.E.i (F.x (Fin.cast Δ.em b))
  have hix : ∀ b, ix b = ∑ l, ((A' b l : Z.Kb) : Z.E.Q) * hv l := by
    intro b
    show Z.E.i (F.x (Fin.cast Δ.em b)) = _
    rw [F.x_eq, map_sum]
    refine (Fintype.sum_equiv (finCongr Δ.em.symm) _ _ fun l => ?_)
    simp only [hA', Matrix.map_apply, coe_embeddingHom, map_mul, hv]
    congr 2
    rw [Δ.M_eq]; simp
  let xq : Fin Δ.Fr.m → Z.E.Q := fun a => ∑ l, ((M' a l : Z.Kb) : Z.E.Q) * hv l
  have hxN : ∀ a, xq a ∈ Z.N := fun a =>
    Z.N.sum_mem fun l _ => Z.N.mul_mem (Z.Kb_le (M' a l).2) (hvN l)
  have hxU : ∀ a, xq a = ∑ b, (((M' * A'⁻¹) a b : Z.Kb) : Z.E.Q) * ix b := by
    intro a
    have e := sum_mul_apply_mul_eq_sum_mul_sum Z.Kb (M' * A'⁻¹) A' hv a
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hAu] at e
    show ∑ l, ((M' a l : Z.Kb) : Z.E.Q) * hv l = _
    rw [e]; simp only [hix]
  have hxV : ∀ b, ix b = ∑ a, (((A' * M'⁻¹) b a : Z.Kb) : Z.E.Q) * xq a := by
    intro b
    have e := sum_mul_apply_mul_eq_sum_mul_sum Z.Kb (A' * M'⁻¹) M' hv b
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hMu] at e
    rw [hix b, e]
  refine ⟨fun a => ⟨xq a, hxN a⟩, A' * M'⁻¹, fun a b => (hMW a b).2, fun a => ⟨?_, ?_⟩, fun b => hxV b⟩
  · show ‖xq a‖ ≤ 1
    rw [hxU a]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
    rw [norm_mul]
    have h1 : ‖(((M' * A'⁻¹) a b : Z.Kb) : Z.E.Q)‖ ≤ 1 := (hMW a b).1
    have h2 : ‖ix b‖ ≤ 1 := by
      show ‖Z.E.i (F.x (Fin.cast Δ.em b))‖ ≤ 1
      rw [Z.E.iso]; exact F.x_le _
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  · let S := (algebraicClosure (compositumClosure Z) Z.E.Q).toSubfield
    have hS : ∀ w ∈ compositumClosure Z, w ∈ S := fun w hw =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w, hw⟩ : compositumClosure Z))
    have hxS : xq a ∈ S := S.sum_mem fun l _ => S.mul_mem (mem_algebraicClosure_iff.2 (halg a l))
      (hS _ (Subfield.le_topologicalClosure _ (embedding_eta_mem_compositumSubfield Z _)))
    have hxa : IsAlgebraic (compositumSubfield Z).topologicalClosure (xq a) := mem_algebraicClosure_iff.1 hxS
    obtain ⟨w, hw, hwd⟩ := exists_isAlgebraic_norm_sub_lt_of_isAlgebraic_closure (compositumSubfield Z) (xq a) hxa one_pos
    exact ⟨w, hwd, hw⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

end BasisCoordinateSums

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

namespace FiberSystemReductions
open Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma coeffNormLeOne_bind₁ {σ τ' : Type} (f : σ → MvPolynomial τ' Q) (hf : ∀ b, Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.CoeffNormLeOne (f b))
    (G : MvPolynomial σ Q) (hG : Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.CoeffNormLeOne G) : Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.CoeffNormLeOne (MvPolynomial.bind₁ f G) := by
  classical
  have e : MvPolynomial.bind₁ f G =
      ∑ α ∈ G.support, MvPolynomial.C (G.coeff α) * ∏ b ∈ α.support, f b ^ α b := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => MvPolynomial.bind₁_monomial f α _
  rw [e]
  exact coeffNormLeOne_sum _ _ fun α _ => coeffNormLeOne_mul (coeffNormLeOne_C (hG α)) (coeffNormLeOne_prod _ _ fun b _ => coeffNormLeOne_pow (hf b) _)

lemma aeval_map_map {P : Type u} [NormedField P] {σ τ' : Type} (i : P →+* Q)
    (g : σ → MvPowerSeries τ' P) (G : MvPolynomial σ P) :
    MvPolynomial.aeval (fun b => MvPowerSeries.map i (g b)) (G.map i) =
      MvPowerSeries.map i (MvPolynomial.aeval g G) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_comp_left]
  have h : (algebraMap Q (MvPowerSeries τ' Q)).comp i =
      (MvPowerSeries.map i).comp (algebraMap P (MvPowerSeries τ' P)) :=
    RingHom.ext fun c => by simp [MvPowerSeries.algebraMap_apply]
  rw [h]
  rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

theorem independentReductions_of_isFiberSystem [Fact p.Prime] [CharP k p] (hT3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsEtaleExtensionContainingFrame.{u} p)
    (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p) (hAbs : ExistsNormDetectingResidueCoords.{u})
    (hres : (∀ x y, Y.T.restrictTaylor (x + y) = Y.T.restrictTaylor x + Y.T.restrictTaylor y ∧ Y.T.restrictTaylor (x * y) = Y.T.restrictTaylor x * Y.T.restrictTaylor y) ∧
      (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.T.restrictTaylor x) ∧ constantCoeff (Y.T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Y.T.restrictTaylor x) = ‖x‖) ∧
      (∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restrictTaylor x = C x.1) ∧ (∀ x ∈ Y.T.toUltrametricSetting.adjoinRangeClosure, x ∈ Y.T.KK) ∧
      ∀ x : Y.T.KK, x.1 ∈ Y.T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (Y.T.restrictTaylor x))
    (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hw : Δ.IsWound)
    (hRel : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusion p Δ.Fr)
    (hZle : ∃ ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K', (∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ) ∧
      ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
        Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M)
    (Z : FlowStartData W) (halc : ∃ alc : Y.T.an.kst →+* Z.Kb, IsStartAnchor Z F Δ alc) {m : ℕ} (hm : m = n - (j + 1) + 1)
    (yb : Fin m → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hfib : IsFiberSystem (baseSubfield k t j) yb η Ψ)
    (hdisp : ∃ I, ‖coeff I (normalizedDisplacement Ψ (lastCoord t hj) (W.lam : P))‖ = 1)
    (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l) :
    Z.HasIndependentReductions fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
  subst hm
  classical
  obtain ⟨τ, hτ, hτΨ⟩ := hfib.univ Z.E.Q Z.E.i Z.E.iso (Fin (n - (j + 1))) (hullExpansionInExt Z) (isContractingPolydisc_hullExpansionInExt Z)
  set R := lineSubstTaylor Z Ψ l hl with hR
  obtain ⟨ze, hze, hrow⟩ := hZle
  obtain ⟨alc, halc⟩ := halc
  obtain ⟨M', hMu, hMW, halg⟩ := exists_isUnit_det_near_embedding_isAlgebraic Z hT3 hON F Δ hw hRel ze hze hrow alc halc
  obtain ⟨x, V, hV, hx, hxV⟩ := exists_coords_basis_eq_sum_mul Z F Δ M' hMu hMW halg
  obtain ⟨yP, hyI, hyind, hyapp⟩ :=
    exists_coeffNormLeOne_independent_approx_basis Y.T F hres (fun b => ⟨F.x b, basis_mem_ambientField F b⟩) (fun _ => rfl)
  have hyQind := exists_norm_coeff_le_aeval_map_of_isometry (Z.E.i : P →+* Z.E.Q) Z.E.iso yP hyI hyind
  have hKsN : Z.κ.fieldRange ≤ Z.N := by rintro _ ⟨g, rfl⟩; exact coeffFieldEmbedding_mem_ambientField Z g
  have hLrN : groundImageSubring Z ≤ Z.N.toSubring := by rintro _ ⟨h, rfl⟩; exact embedding_mem_ambientField Z (Y.T.L_le h)
  have honto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Z.κ.fieldRange, ‖c‖ = ρ := by
    intro ρ hρ
    obtain ⟨x₀, hx₀P, hx₀⟩ := Y.T.P₀_onto ρ hρ
    exact ⟨Z.κ ⟨x₀, Y.T.le₁ hx₀P⟩, ⟨_, rfl⟩, by rw [Z.κ_iso]; exact hx₀⟩
  have hRKs : ∀ a : Z.N, (a : Z.E.Q) ∈ Z.κ.fieldRange → R a = C (a : Z.E.Q) := by
    rintro a ⟨g, hg⟩; exact lineSubstTaylor_of_eq_coeffFieldEmbedding Z Ψ l hl a g hg.symm
  have hb0le : ‖Z.b₀‖ ≤ 1 := by
    have h0 := (Z.opbN.2 (fun _ => 0) (fun _ => 0)).2 (.inr 0)
    rwa [Z.ε_eq.2 0] at h0
  have hb0unit : ∃ I, I ≠ 0 ∧ ‖coeff I (R Z.b₀)‖ = 1 := by
    obtain ⟨I, hI⟩ := hdisp
    have hI0 : I ≠ 0 := by
      rintro rfl
      simp [normalizedDisplacement] at hI
    refine ⟨I, hI0, ?_⟩
    have e1 : coeff I (R Z.b₀) = (Z.E.i W.lam)⁻¹ * Z.E.i (coeff I (Ψ (lastCoord t hj))) := by
      rw [hR, lineSubstTaylor_variableImage]; simp [coeff_C, hI0, coeff_map]
    have e2 : coeff I (normalizedDisplacement Ψ (lastCoord t hj) (W.lam : P)) = (W.lam : P)⁻¹ * coeff I (Ψ (lastCoord t hj)) := by
      simp [normalizedDisplacement, coeff_C, hI0]
    rw [e1, norm_mul, norm_inv, Z.E.iso, Z.E.iso, ← norm_inv, ← norm_mul, ← e2, hI]
  have hb0τ : (subst τ (R Z.b₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q) = C (Z.b₀ : Z.E.Q) :=
    (doubleSubstTaylor_apply Z Ψ l hl τ hτ _).symm.trans (doubleSubstTaylor_variableImage Z Ψ l hl τ hτ hτΨ)
  have hyQapp : ∀ l', ∃ G : MvPolynomial (Fin Δ.Fr.m) Z.E.Q, (∀ I, ‖G.coeff I‖ ≤ 1) ∧
      ∀ I, ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (yP l') -
        MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q)) G)‖ < 1 := by
    intro l'
    obtain ⟨Gl, hGl, hGapp⟩ := hyapp l'
    let subs : Fin F.M → MvPolynomial (Fin Δ.Fr.m) Z.E.Q := fun b =>
      ∑ a, MvPolynomial.C ((V (Fin.cast Δ.em.symm b) a : Z.Kb) : Z.E.Q) * MvPolynomial.X a
    refine ⟨MvPolynomial.bind₁ subs (Gl.map (Z.E.i : P →+* Z.E.Q)), ?_, fun I => ?_⟩
    · exact coeffNormLeOne_bind₁ subs (fun b => coeffNormLeOne_sum _ _ fun a _ => coeffNormLeOne_mul (coeffNormLeOne_C (hV _ a)) (coeffNormLeOne_X a))
        _ (fun I => by rw [MvPolynomial.coeff_map]; exact (Z.E.iso _).trans_le (hGl I).2)
    · have hsubs : ∀ b, MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q))
            (subs b) = map (Z.E.i : P →+* Z.E.Q) (Y.T.restrictTaylor ⟨F.x b, basis_mem_ambientField F b⟩) := by
        intro b
        set b' := Fin.cast Δ.em.symm b with hb'
        let w : Z.N := ∑ a, (⟨((V b' a : Z.Kb) : Z.E.Q), Z.Kb_le (V b' a).2⟩ : Z.N) * x a
        have hw : (w : Z.E.Q) = Z.E.i (F.x b) := by
          have h1 := hxV b'
          rw [show Fin.cast Δ.em b' = b by simp [hb']] at h1
          rw [h1]; simp [w]
        rw [← doubleSubstTaylor_of_eq_basis Z Ψ l hl τ hτ hτΨ hres.2.2.1 F b w hw]
        simp only [subs, w, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [doubleSubstTaylor_of_mem_coeffSubfield Z Ψ l hl τ hτ hτΨ _ (V b' a).2, doubleSubstTaylor_apply]
        simp [MvPowerSeries.algebraMap_apply]
        rfl
      rw [MvPolynomial.aeval_bind₁, funext hsubs, aeval_map_map, ← map_sub, coeff_map]
      show ‖Z.E.i _‖ < 1
      rw [Z.E.iso]; exact hGapp I
  obtain ⟨z, hz, hzind⟩ := hAbs Z.E.Q Z.κ.fieldRange Z.N (groundImageSubring Z) (n - (j + 1)) Δ.Fr.m R τ Z.b₀ x
    (fun l' => map (Z.E.i : P →+* Z.E.Q) (yP l')) hKsN hLrN honto (fun a I => norm_coeff_lineSubstTaylor_le Z Ψ l hl a I)
    (fun a => constantCoeff_lineSubstTaylor Z Ψ l hl a) hRKs (fun a => hτ a) hb0le hb0unit hb0τ (variableImage_mem_compositumSubfield Z) hx hyQapp hyQind
  refine ⟨fun l' => R (z l'), fun l' => ⟨?_, fun I => (norm_coeff_lineSubstTaylor_le Z Ψ l hl _ I).trans (hz l').2⟩, hzind⟩
  exact mem_span_range_of_mem_closure Z.κ.fieldRange Z.N (groundImageSubring Z) hKsN hLrN R
    ((Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.mapAlgHom Z.E.i).toRingHom.comp Ψ.toRingHom) hRKs
    (by rintro a ⟨h, hh⟩; exact ⟨h, lineSubstTaylor_of_eq_embedding_comp Z Ψ l hl a h hh.symm⟩) (z l') (hz l').1

end

end FiberSystemReductions

open Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.ArtinSchreierFlows.FiberSystemReductions Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor in
theorem independentReductionsOfGoodFiber_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsEtaleExtensionContainingFrame.{u} p) (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p)
    (hRelC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusionAtFlatLevels p k) (hZleC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsSmallFrameCoordsAtFlatLevels p k)
    (hAlc : StartAnchorExists k p) (hAbs : ExistsNormDetectingResidueCoords.{u}) (hLift : ExistsLiftOfCentred k p) (hRes : DeckTransformations.RestrictionIsometricRingHom k p) :
    IndependentReductionsOfGoodFiber k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw W Z y Ψ hG
  obtain ⟨-, hfib, hdisp⟩ := hG
  let Ψ₂ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q := (Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.mapAlgHom Z.E.i).comp Ψ
  have hctr : IsContractingPolydisc (baseSubfield k t j) (Z.E.i.comp η) Ψ₂ := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · show constantCoeff (map (Z.E.i : P →+* Z.E.Q) (Ψ h)) = _
      rw [constantCoeff_map, hfib.ctr.const]; rfl
    · show ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (Ψ h))‖ ≤ ‖Z.E.i (η h)‖
      rw [coeff_map]
      show ‖Z.E.i _‖ ≤ _
      rw [Z.E.iso, Z.E.iso]; exact hfib.ctr.contr h I
    · show map (Z.E.i : P →+* Z.E.Q) (Ψ b) = _
      rw [hfib.ctr.cst b hb, map_C]; rfl
  obtain ⟨l, hl⟩ := hLift K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap W Z (n - j) Ψ₂ hctr
  exact independentReductions_of_isFiberSystem hT3 hON hAbs (hRes K P η n 0 (j + 1) (n - (j + 1)) Y.T) F Δ hw
    (hRelC K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw)
    (hZleC K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw) Z
    (hAlc K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw W Z) (by omega)
    y Ψ hfib hdisp l hl

end Desingularization.LogResolution.ArtinSchreierFlows
