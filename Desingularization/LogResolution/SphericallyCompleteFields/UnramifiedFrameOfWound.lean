module

public import Desingularization.LogResolution.OrthonormalPBasis.WoundnessInvariance
public import Desingularization.LogResolution.OrthonormalPBasis.TensorSpectrumFrameDistance
public import Desingularization.LogResolution.OrthonormalPBasis.TaylorBoundedHom
public import Desingularization.LogResolution.SphericallyCompleteFields.FrameDistance
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Desingularization.LogResolution.SphericallyCompleteFields.WoundFrameDescent
public import Desingularization.LogResolution.SphericallyCompleteFields.EmbeddingPairInvariance
public import Desingularization.LogResolution.SphericallyCompleteFields.GaussNormBoundedSeries
public import Desingularization.LogResolution.SphericallyCompleteFields.ValuationSubringMap
public import Desingularization.LogResolution.SphericallyCompleteFields.UnramifiedSeparableExtension
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
public import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension

@[expose] public section

section ShrinkingRadius

section SeparableAdjoin

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames IntermediateField

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb)

theorem adjoin_toSubfield_eq_sup_closure (S : Set Kb) :
    (adjoin Kc S).toSubfield = Kc ⊔ Subfield.closure S := by
  rw [adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have h : Set.range (algebraMap Kc Kb) = (Kc : Set Kb) := Subtype.range_coe
  rw [h, Subfield.closure_eq]

theorem isClosed_of_finiteDimensional [CompleteSpace Kb] (hcl : IsClosed (Kc : Set Kb))
    (hnt : ∃ x ∈ Kc, x ≠ 0 ∧ ‖x‖ ≠ 1) (I : IntermediateField Kc Kb) [FiniteDimensional Kc I] :
    IsClosed (I : Set Kb) := by
  obtain ⟨x, hx, hx0, hx1⟩ := hnt
  letI : NontriviallyNormedField Kc :=
    NontriviallyNormedField.ofNormNeOne ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h), hx1⟩
  haveI : CompleteSpace Kc := hcl.completeSpace_coe
  letI : NormedSpace Kc Kb :=
    { (inferInstance : Module Kc Kb) with
      norm_smul_le := fun c y => by show ‖(c : Kb) * y‖ ≤ ‖c‖ * ‖y‖; rw [norm_mul]; rfl }
  haveI : FiniteDimensional Kc I.toSubalgebra.toSubmodule := ‹FiniteDimensional Kc I›
  exact Submodule.closed_of_finiteDimensional I.toSubalgebra.toSubmodule

theorem isSeparable_of_mem (I : IntermediateField Kc Kb) [Algebra.IsSeparable Kc I] {x : Kb} (hx : x ∈ I) :
    IsSeparable Kc x := by
  have h := Algebra.IsSeparable.isSeparable Kc (⟨x, hx⟩ : I)
  unfold IsSeparable at h ⊢
  rwa [← minpoly.algHom_eq I.val I.val.toRingHom.injective (⟨x, hx⟩ : I)] at h

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

end SeparableAdjoin

section IsometryRangeSubfield

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

section
variable {Kb M1 : Type u} [NormedField Kb] [NormedField M1] (K1 : Subfield Kb) (f : K1 →+* M1)

def mapInterSubfield (S : Subfield Kb) : Subfield M1 := (S.comap K1.subtype).map f

def comapSubfield (Y : Subfield M1) : Subfield Kb := (Y.comap f).map K1.subtype

variable {K1 f}

theorem map_mem_mapInterSubfield {S : Subfield Kb} {x : Kb} (hx : x ∈ S) (h1 : x ∈ K1) : f ⟨x, h1⟩ ∈ mapInterSubfield K1 f S :=
  ⟨⟨x, h1⟩, hx, rfl⟩

theorem map_mem_mapInterSubfield_iff {S : Subfield Kb} (y : K1) : f y ∈ mapInterSubfield K1 f S ↔ (y : Kb) ∈ S := by
  refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
  rw [f.injective hwy] at hw
  exact hw

theorem mem_comapSubfield {Y : Subfield M1} {x : Kb} : x ∈ comapSubfield K1 f Y ↔ ∃ h : x ∈ K1, f ⟨x, h⟩ ∈ Y := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨h, hY⟩
    exact ⟨⟨x, h⟩, hY, rfl⟩

theorem mapInterSubfield_le_fieldRange (S : Subfield Kb) : mapInterSubfield K1 f S ≤ f.fieldRange := by
  rintro _ ⟨w, -, rfl⟩
  exact ⟨w, rfl⟩

theorem isClosed_range_of_isometry [CompleteSpace Kb] (hcl : IsClosed (K1 : Set Kb)) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    IsClosed (Set.range f) := by
  haveI : CompleteSpace K1 := hcl.completeSpace_coe
  have hi : Isometry f := AddMonoidHomClass.isometry_of_norm f hf
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem fieldRange_eq_closure_of_isometry (hf : ∀ x, ‖f x‖ = ‖x‖) (hclo : IsClosed (Set.range f)) (X : Subfield Kb)
    (hK1 : (K1 : Set Kb) = closure (X : Set Kb)) (Y : Subfield M1) (hXY : X ≤ comapSubfield K1 f Y)
    (hY : Y ≤ f.fieldRange) : ((f.fieldRange : Subfield M1) : Set M1) = closure (Y : Set M1) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : (x : Kb) ∈ closure (X : Set Kb) := by
      rw [← hK1]
      exact x.2
    obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨h1, hY'⟩ := mem_comapSubfield.1 (hXY hx')
    refine ⟨f ⟨x', h1⟩, hY', ?_⟩
    rw [dist_eq_norm, ← map_sub, hf]
    rw [dist_eq_norm] at hd
    exact hd
  · refine closure_minimal (fun y hy => hY hy) ?_
    have : ((f.fieldRange : Subfield M1) : Set M1) = Set.range f := rfl
    rw [this]
    exact hclo

end

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

end IsometryRangeSubfield

section AdditiveSystemDistance

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

variable {p : ℕ}

theorem mvPolynomial_eval_map {K R : Type u} [CommRing K] [CommRing R] (k : K →+* R) {e : ℕ} (s₁ : Fin e → K)
    (G : MvPolynomial (Fin e) K) :
    MvPolynomial.eval (fun i => k (s₁ i)) (MvPolynomial.map k G) = k (MvPolynomial.eval s₁ G) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem polynomial_eval_map {K R : Type u} [CommRing K] [CommRing R] (k : K →+* R) (x : K)
    (q : Polynomial K) : (q.map k).eval (k x) = k (q.eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem distLtOneOfAdditiveSystem_of_distLtOneOfSimpleRootClosure (hAdditivePolynomialDistReduction : DistLtOneOfSimpleRootClosure.{u} p) {Kb M1 : Type u} [NormedField Kb] [IsUltrametricDist Kb]
    [NormedField M1] [IsUltrametricDist M1] [CharP M1 p]
    (K'' K1 : Subfield Kb) (f : K1 →+* M1) (hf : ∀ x, ‖f x‖ = ‖x‖) (hclo : IsClosed (Set.range f))
    (j e : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (θ : Kb) (g : Polynomial Kb)
    (hK'' : K'' ≤ K1) (hs : ∀ i, s i ∈ K1) (hθ : θ ∈ K1)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete K'')
    (hvals : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K'', y ^ p ^ e = x)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'')
    (hG : ∀ G : MvPolynomial (Fin e) Kb, (∀ I, G.coeff I ∈ K'') → ∀ I,
      ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => f ⟨u'' a, hK'' (u'' a).2⟩) (fun i => f ⟨s i, hs i⟩)))
    (hmon : g.Monic)
    (hco : ∀ i, g.coeff i ∈ K'' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1)
    (hev : g.eval θ = 0) (hder : ‖(Polynomial.derivative g).eval θ‖ = 1)
    (hK1 : (K1 : Set Kb) =
      closure ((K'' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield Kb) : Set Kb))
    (himm : ∀ x : M1, x ≠ 0 → ∃ c ∈ f.fieldRange, ‖x - c‖ < ‖x‖) :
    DistLtOneOfAdditiveSystem p f.fieldRange := by
  set K'M := mapInterSubfield K1 f K'' with hK'M
  let φ : K'' →+* K'M := (f.comp (Subfield.inclusion hK'')).codRestrict K'M
    (fun x => map_mem_mapInterSubfield x.2 (hK'' x.2))
  have hφs : Function.Surjective φ := by
    rintro ⟨y, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := fun x => hf _
  have hsphM : Desingularization.AbsorbingWords.SphericallyComplete K'M := sphericallyComplete_of_surjective_isometry φ hφs
    (fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφn]) hsph
  have hvalsM : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'M, ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K'M, y ^ p ^ e = x := by
    intro r hr
    obtain ⟨x, hx, hxr, hroot⟩ := hvals r hr
    refine ⟨f ⟨x, hK'' hx⟩, map_mem_mapInterSubfield hx _, by rw [hf]; exact hxr, fun e' => ?_⟩
    obtain ⟨y, hy, hye⟩ := hroot e'
    exact ⟨f ⟨y, hK'' hy⟩, map_mem_mapInterSubfield hy _, by rw [← map_pow]; congr 1; exact Subtype.ext hye⟩
  let uM : Fin j → K'M := fun a => φ (u'' a)
  have huM : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p uM := isOrthonormalPBasis_map φ hφs hφn u'' hu
  let sM : Fin e → M1 := fun i => f ⟨s i, hs i⟩
  let θM : M1 := f ⟨θ, hθ⟩
  have hCoeffMemFieldRange : ∀ G : MvPolynomial (Fin e) M1, (∀ I, G.coeff I ∈ K'M) → ∀ I,
      ‖G.coeff I‖ ≤ ‖MvPolynomial.eval sM G‖ := by
    intro G hGc I
    have hr : G ∈ Set.range (MvPolynomial.map f) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact mapInterSubfield_le_fieldRange K'' (hGc n)
    obtain ⟨G₁, rfl⟩ := hr
    have h0 := hG (MvPolynomial.map K1.subtype G₁) (fun I' => by
      rw [MvPolynomial.coeff_map]
      have := hGc I'
      rw [MvPolynomial.coeff_map] at this
      exact (map_mem_mapInterSubfield_iff _).1 this) I
    rw [MvPolynomial.coeff_map, hf]
    rw [MvPolynomial.coeff_map] at h0
    have e1 : MvPolynomial.eval sM (MvPolynomial.map f G₁) =
        f (MvPolynomial.eval (fun i => (⟨s i, hs i⟩ : K1)) G₁) := mvPolynomial_eval_map f _ G₁
    have e2 := mvPolynomial_eval_map K1.subtype (fun i => (⟨s i, hs i⟩ : K1)) G₁
    have hs' : (fun i => K1.subtype (⟨s i, hs i⟩ : K1)) = s := funext fun i => rfl
    rw [hs'] at e2
    rw [e1, hf]; rw [e2] at h0; exact h0
  have hlift : g ∈ Polynomial.lifts K1.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hn : g.coeff n ∈ K1 := by
      refine (sup_le hK'' ?_ : K'' ⊔ Subfield.closure (Set.range s) ≤ K1) (hco n).1
      rw [Subfield.closure_le]; rintro _ ⟨i, rfl⟩; exact hs i
    exact ⟨⟨g.coeff n, hn⟩, rfl⟩
  obtain ⟨g₁, hg₁, -, hm₁⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon
  have hc₁ : ∀ i, ((g₁.coeff i : K1) : Kb) = g.coeff i := fun i => by
    rw [← hg₁, Polynomial.coeff_map]; rfl
  have hev₁ : ∀ q : Polynomial K1, ((q.eval ⟨θ, hθ⟩ : K1) : Kb) = (q.map K1.subtype).eval θ :=
    fun q => (polynomial_eval_map K1.subtype ⟨θ, hθ⟩ q).symm
  have hW1 : K'' ⊔ Subfield.closure (Set.range s) ≤ comapSubfield K1 f (K'M ⊔ Subfield.closure (Set.range sM)) := by
    refine sup_le (fun x hx => mem_comapSubfield.2 ⟨hK'' hx, (le_sup_left : K'M ≤ _) (map_mem_mapInterSubfield hx _)⟩) ?_
    rw [Subfield.closure_le]; rintro _ ⟨i, rfl⟩
    exact mem_comapSubfield.2 ⟨hs i, (le_sup_right : Subfield.closure _ ≤ _) (Subfield.subset_closure ⟨i, rfl⟩)⟩
  have hW2 : K'' ⊔ Subfield.closure (insert θ (Set.range s)) ≤
      comapSubfield K1 f (K'M ⊔ Subfield.closure (insert θM (Set.range sM))) := by
    refine sup_le (fun x hx => mem_comapSubfield.2 ⟨hK'' hx, (le_sup_left : K'M ≤ _) (map_mem_mapInterSubfield hx _)⟩) ?_
    rw [Subfield.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact mem_comapSubfield.2 ⟨hθ, (le_sup_right : Subfield.closure _ ≤ _)
        (Subfield.subset_closure (Set.mem_insert _ _))⟩
    · exact mem_comapSubfield.2 ⟨hs i, (le_sup_right : Subfield.closure _ ≤ _)
        (Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩
  have hY : K'M ⊔ Subfield.closure (insert θM (Set.range sM)) ≤ f.fieldRange := by
    refine sup_le (mapInterSubfield_le_fieldRange K'') ?_
    rw [Subfield.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hclM := fieldRange_eq_closure_of_isometry hf hclo _ hK1 _ hW2 hY
  have hDistReductionFieldRange := hAdditivePolynomialDistReduction M1 K'M f.fieldRange hsphM hvalsM j e uM sM θM (g₁.map f) huM hCoeffMemFieldRange hopb
    (hm₁.map f)
    (fun i => by
      rw [Polynomial.coeff_map, hf]
      refine ⟨?_, by show ‖((g₁.coeff i : K1) : Kb)‖ ≤ 1; rw [hc₁]; exact (hco i).2⟩
      obtain ⟨h, hYi⟩ := mem_comapSubfield.1 (hW1 (hco i).1)
      have : (⟨g.coeff i, h⟩ : K1) = g₁.coeff i := Subtype.ext (hc₁ i).symm
      rw [← this]; exact hYi)
    (by
      show (g₁.map f).eval (f ⟨θ, hθ⟩) = 0
      rw [polynomial_eval_map]
      have : (g₁.eval ⟨θ, hθ⟩ : K1) = 0 := Subtype.ext (by rw [hev₁, hg₁, hev]; rfl)
      rw [this, map_zero])
    (by
      show ‖(Polynomial.derivative (g₁.map f)).eval (f ⟨θ, hθ⟩)‖ = 1
      rw [Polynomial.derivative_map, polynomial_eval_map, hf]
      show ‖(((Polynomial.derivative g₁).eval ⟨θ, hθ⟩ : K1) : Kb)‖ = 1
      rw [hev₁, ← Polynomial.derivative_map, hg₁]; exact hder)
    hclM himm
  intro N c d α h1 h2 ξ h3 h4
  exact hDistReductionFieldRange N c d α h1 h2 ξ h3 h4

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

end AdditiveSystemDistance

section MappedEquations

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

variable {p : ℕ} [hp : Fact p.Prime]

theorem totalDegree_map_le {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (G : MvPolynomial (Fin m) R) : (MvPolynomial.map f G).totalDegree ≤ G.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f G)

theorem isUnit_det_map_of_lowerTriangular {K L : Type u} [Field K] [Field L] {m : ℕ} (φ : K →+* L)
    (M : Matrix (Fin m) (Fin m) K) (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) :
    IsUnit (M.map φ).det :=
  isUnit_det_of_lowerTriangular _ (fun a => by simpa using hd a) (fun a l h => by simp [ht a l h])

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

end MappedEquations

section ShrinkingRadius

namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

noncomputable def shrinkingRadius (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

theorem one_lt_shrinkingRadius (n : ℕ) : 1 < shrinkingRadius n := by
  unfold shrinkingRadius
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem shrinkingRadius_antitone : Antitone shrinkingRadius := by
  intro n n' h
  unfold shrinkingRadius
  have : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  linarith

theorem exists_shrinkingRadius_mul_self_le (r : ℝ) (hr : 1 < r) : ∃ n, shrinkingRadius n * shrinkingRadius n ≤ r := by
  set δ := min 1 ((r - 1) / 3) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (r - 1) / 3 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0
  refine ⟨n, ?_⟩
  have h0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hx1 : 1 / ((n : ℝ) + 1) ≤ 1 := by linarith
  have hxx : 1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) * 1 :=
    mul_le_mul_of_nonneg_left hx1 h0
  unfold shrinkingRadius
  nlinarith

theorem exists_shrinkingRadius_le (r : ℝ) (hr : 1 < r) : ∃ n, shrinkingRadius n ≤ r := by
  obtain ⟨n, hn⟩ := exists_shrinkingRadius_mul_self_le r hr
  exact ⟨n, le_trans (le_mul_of_one_le_right (by linarith [one_lt_shrinkingRadius n]) (one_lt_shrinkingRadius n).le) hn⟩

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

end ShrinkingRadius

end ShrinkingRadius

section WoundnessUnderMap

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction

variable {p : ℕ} [hp : Fact p.Prime]

theorem isWound_frameReduction_iff_map (hWoundInvariance : WoundnessInvariance.{u} p) {E S : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField S] [IsUltrametricDist S] (T : E →+* S) {j e m : ℕ} (u : Fin j → E) (b : Fin e → S)
    (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hub : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (u a)) b)) (hMd : ∀ a, M a a ≠ 0)
    (hMt : ∀ a l, a < l → M a l = 0) (hI : TotalDegreeBounded I) :
    IsWound (frameReduction M I) ↔ IsWound (frameReduction (M.map T) (MvPolynomial.map T '' I)) := by
  have hM : IsLowerTriangular M := hMt
  obtain ⟨d, G, β, hGV, hGle, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ (finiteDimensional_comap_linearSubst_span M hM hMd I hI) le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGle s)
  have hGV' : ∀ s, linearSubst M (G s) ∈ Submodule.span E I := fun s => hGV s
  have hGsp' : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s :=
    fun Q hQ => hGsp Q hQ
  set G' : Fin d → MvPolynomial (Fin m) S := fun s => map T (G s) with hG'
  have hGle' : ∀ s α, ‖AddMonoidAlgebra.coeff (G' s) α‖ ≤ 1 := fun s α => by
    rw [hG']; dsimp only; rw [coeff_map, hT]; exact hGle s α
  choose Gt' hGt' using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G' s) (hGle' s)
  have hGV'' : ∀ s, linearSubst (M.map T) (G' s) ∈ Submodule.span S (map T '' I) := fun s => by
    rw [hG']; dsimp only; rw [← map_linearSubst]; exact map_mem_span_image T (hGV' s)
  have hGp' : ∀ s s', AddMonoidAlgebra.coeff (G' s) (β s') = if s = s' then 1 else 0 := fun s s' => by
    rw [hG']; dsimp only; rw [coeff_map, hGp]; split_ifs <;> simp
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM hMd)
  have hGsp'' : ∀ Q, linearSubst (M.map T) Q ∈ Submodule.span S (map T '' I) →
      Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G' s := by
    intro Q hQ
    have h1 := linearSubst_inv_map_mem_span T I M huM G β hGsp' _ hQ
    rw [linearSubst_linearSubst, map_mul_map_inv_eq_one T M huM, linearSubst_one] at h1
    exact eq_sum_coeff_smul_of_mem_span G' β hGp' Q h1
  set φ := residueFieldMap T hT with hφ
  have hA := spanMap_frameReduction_eq_span φ M I G Gt β hGt hGV' hGsp'
  have hB := spanMap_frameReduction_eq_span (RingHom.id (Desingularization.NonarchimedeanAnalysis.NormResidueField S)) (M.map T) (map T '' I) G' Gt' β hGt' hGV'' hGsp''
  have hC : ∀ s, map (IsLocalRing.residue (normValuationSubring S)) (Gt' s) =
      map φ (map (IsLocalRing.residue (normValuationSubring E)) (Gt s)) := by
    intro s; ext α
    rw [coeff_map, coeff_map, coeff_map, hφ, residueFieldMap_residue]
    congr 1
    apply Subtype.ext
    rw [coe_valuationSubringMap]
    have h1 := congrArg (AddMonoidAlgebra.coeff · α) (hGt' s)
    have h2 := congrArg (AddMonoidAlgebra.coeff · α) (hGt s)
    rw [coeff_map] at h1 h2
    rw [hG'] at h1; dsimp only at h1; rw [coeff_map, ← h2] at h1
    exact h1
  have hspan : Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField S) (frameReduction (M.map T) (map T '' I)) =
      Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField S) (map φ '' frameReduction M I) := by
    rw [← spanMap_id, hB]
    change _ = spanMap φ (frameReduction M I)
    rw [hA]
    simp only [MvPolynomial.map_id, hC]
  have hW1 := isWound_congr_of_span_eq hspan
  haveI := charP_normResidueField (E := E) p
  haveI hSp : CharP S p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast T, CharP.cast_eq_zero, map_zero]
  have hBdd := totalDegreeBounded_frameReduction M I G Gt β hGt hGsp'
  have hPB1 := isPBasis_residue_pBasisInValuationSubring p hu
  have hPB2 := isPBasis_residue_pBasisInValuationSubring p hub
  have heq : (Sum.elim (fun s => φ (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s)))
      (fun i => IsLocalRing.residue (normValuationSubring S) (pBasisInValuationSubring p hub (Sum.inr i)))) =
      fun i => IsLocalRing.residue (normValuationSubring S) (pBasisInValuationSubring p hub i) := by
    funext i; rcases i with s | i
    · show φ (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s)) = IsLocalRing.residue (normValuationSubring S) (pBasisInValuationSubring p hub (Sum.inl s))
      rw [hφ, residueFieldMap_residue]
      rfl
    · rfl
  have hWS1 := (hWoundInvariance (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (Desingularization.NonarchimedeanAnalysis.NormResidueField S) φ j e m (fun s => IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s))
    (fun i => IsLocalRing.residue (normValuationSubring S) (pBasisInValuationSubring p hub (Sum.inr i))) (frameReduction M I) hPB1
    (by rw [heq]; exact hPB2) hBdd).1
  exact hWS1.trans hW1.symm

end Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction

end WoundnessUnderMap

section WoundnessUnderFrameChange

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction

variable {p : ℕ} [hp : Fact p.Prime]

lemma isReduction_linearSubst {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}
    (ht : Matrix (Fin m) (Fin m) (normValuationSubring E)) {G : MvPolynomial (Fin m) E}
    {Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)} (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) Gb) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((linearSubst (ht.map (normValuationSubring E).subtype) G : MvPolynomial (Fin m) E) : MvPowerSeries (Fin m) E)
      (linearSubst (ht.map (IsLocalRing.residue (normValuationSubring E))) Gb) := by
  obtain ⟨Gt, hGt, rfl⟩ := exists_lift_of_isReduction h
  rw [← hGt, ← map_linearSubst, ← map_linearSubst]
  exact isReduction_map_residue_of_map_subtype_eq rfl

theorem isWound_frameReduction_iff_of_isFrameDistLE (hWoundInvariance : WoundnessInvariance.{u} p) {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    {j m : ℕ} (u : Fin j → E) (c : Fin m → E) (M M' : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hc : ∀ a, c a ≠ 0)
    (hM : IsLowerTriangularOver ⊤ c M) (hM' : IsLowerTriangularOver ⊤ c M') (hW : IsFrameDistLE M M' 1) (hI : TotalDegreeBounded I) :
    IsWound (frameReduction M I) ↔ IsWound (frameReduction M' I) := by
  have hLM : IsLowerTriangular M := hM.2.1
  have hLM' : IsLowerTriangular M' := hM'.2.1
  have hMd : ∀ a, M a a ≠ 0 := fun a => by rw [hM.1]; exact hc a
  have hM'd : ∀ a, M' a a ≠ 0 := fun a => by rw [hM'.1]; exact hc a
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hLM hMd)
  have huM' : IsUnit M'.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hLM' hM'd)
  set g := M' * M⁻¹ with hg
  set gi := M * M'⁻¹ with hgi
  have hgUT : IsLowerUnitriangular g := isLowerUnitriangular_mul_inv_of_diag_eq hLM' hLM (fun a => by rw [hM'.1, hM.1]) hMd
  have hgM : g * M = M' := by
    rw [hg, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM, Matrix.mul_one]
  have hgiM' : gi * M' = M := by
    rw [hgi, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM', Matrix.mul_one]
  have hgig : gi * g = 1 := by
    rw [hgi, hg, Matrix.mul_assoc, ← Matrix.mul_assoc M'⁻¹, Matrix.nonsing_inv_mul _ huM',
      Matrix.one_mul, Matrix.mul_nonsing_inv _ huM]
  let gt : Matrix (Fin m) (Fin m) (normValuationSubring E) := fun a l => ⟨g a l, mem_normValuationSubring_iff.2 (hW a l).2⟩
  let git : Matrix (Fin m) (Fin m) (normValuationSubring E) := fun a l => ⟨gi a l, mem_normValuationSubring_iff.2 (hW a l).1⟩
  have hgt : gt.map (normValuationSubring E).subtype = g := by ext a l; rfl
  have hgit : git.map (normValuationSubring E).subtype = gi := by ext a l; rfl
  have hgigt : git * gt = 1 := by
    have h1 : (git * gt).map (normValuationSubring E).subtype = (1 : Matrix (Fin m) (Fin m) (normValuationSubring E)).map (normValuationSubring E).subtype := by
      rw [Matrix.map_mul, hgt, hgit, hgig, Matrix.map_one _ (map_zero _) (map_one _)]
    ext a l
    exact congrFun (congrFun h1 a) l
  set gb := gt.map (IsLocalRing.residue (normValuationSubring E)) with hgb
  set gib := git.map (IsLocalRing.residue (normValuationSubring E)) with hgib
  have hgbUT : IsLowerUnitriangular gb := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show IsLocalRing.residue (normValuationSubring E) (gt a a) = 1
      have : gt a a = 1 := Subtype.ext (hgUT.1 a)
      rw [this, map_one]
    · show IsLocalRing.residue (normValuationSubring E) (gt a l) = 0
      have : gt a l = 0 := Subtype.ext (hgUT.2 a l hal)
      rw [this, map_zero]
  have hgibgb : gib * gb = 1 := by
    rw [hgib, hgb, ← Matrix.map_mul, hgigt, Matrix.map_one _ (map_zero _) (map_one _)]
  have hset : frameReduction M I = linearSubst gb '' frameReduction M' I := by
    ext Gb; constructor
    · rintro ⟨G, hG, hR⟩
      refine ⟨linearSubst gib Gb, ⟨linearSubst gi G, ?_, ?_⟩, ?_⟩
      · rw [linearSubst_linearSubst, hgiM']; exact hG
      · rw [← hgit]; exact isReduction_linearSubst git hR
      · rw [linearSubst_linearSubst, hgibgb, linearSubst_one]
    · rintro ⟨Gb', ⟨G, hG, hR⟩, rfl⟩
      refine ⟨linearSubst g G, ?_, ?_⟩
      · rw [linearSubst_linearSubst, hgM]; exact hG
      · rw [← hgt]; exact isReduction_linearSubst gt hR
  obtain ⟨d, G, β, -, hGle, -, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ (finiteDimensional_comap_linearSubst_span M' hLM' hM'd I hI) le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGle s)
  have hBdd := totalDegreeBounded_frameReduction M' I G Gt β hGt (fun Q hQ => hGsp Q hQ)
  haveI := charP_normResidueField (E := E) p
  have hu0 := isOrthonormalPBasis_sumElim_empty u hu
  have hPB1 := isPBasis_residue_pBasisInValuationSubring p hu
  have hPB2 := isPBasis_residue_pBasisInValuationSubring p hu0
  have heq : (Sum.elim (fun s => (RingHom.id (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s)))
      (Fin.elim0 : Fin 0 → Desingularization.NonarchimedeanAnalysis.NormResidueField E)) = fun i => IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu0 i) := by
    funext i; rcases i with s | i
    · rfl
    · exact i.elim0
  have hWS2 := (hWoundInvariance (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (RingHom.id _) j 0 m (fun s => IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s))
    Fin.elim0 (frameReduction M' I) hPB1 (by rw [heq]; exact hPB2) hBdd).2 gb hgbUT
  rw [hset]
  exact hWS2.symm

end Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction

end WoundnessUnderFrameChange

section WoundnessTransfer

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem woundnessTransfer_of_woundnessInvariance {p : ℕ} [Fact p.Prime] (hWoundInvariance : WoundFrames.WoundnessInvariance.{u} p) : WoundnessTransfer.{u} p :=
  ⟨fun _ _ _ _ _ _ _ T _ _ _ u b M I hT hu hub hMd hMt hI =>
    WoundFrameReduction.isWound_frameReduction_iff_map hWoundInvariance T u b M I hT hu hub hMd hMt hI,
   fun _ _ _ _ _ _ u c M M' I hu hc hM hM' hW hI =>
    WoundFrameReduction.isWound_frameReduction_iff_of_isFrameDistLE hWoundInvariance u c M M' I hu hc hM hM' hW hI⟩

end Desingularization.LogResolution.AdditivePolynomials

end WoundnessTransfer

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
variable {p : ℕ} [Fact p.Prime]

theorem approxOfEmbeddingPairInvariant : ApproxOfEmbeddingPairInvariant.{u} p :=
  approxOfEmbeddingPairInvariant_of_amalgamationProperty existsIsometricCompleteAlgClosed amalgamationProperty

theorem frameApproxOfEmbeddingInvariant : FrameApproxOfEmbeddingInvariant.{u} p :=
  frameApproxOfEmbeddingInvariant_of_amalgamationProperty existsIsometricCompleteAlgClosed amalgamationProperty

theorem woundnessTransfer : WoundnessTransfer.{u} p :=
  woundnessTransfer_of_woundnessInvariance woundnessInvariance

theorem woundFrameDescentImmediate : WoundFrames.WoundFrameDescentImmediate.{u} p :=
  woundFrameDescentImmediate_of_characterSplits unipotentCoordinateTower_properties existsIntegralCharacterVanishingOnStabilizer characterSplitsAnisotropically_of_prime approxOfEmbeddingPairInvariant

theorem existsAmalgamationOrthoPBasis : WoundFrames.ExistsAmalgamationOrthoPBasis.{u} p :=
  existsAmalgamationOrthoPBasis_of_amalgamationProperty amalgamationProperty

end Desingularization.LogResolution.AdditivePolynomials
