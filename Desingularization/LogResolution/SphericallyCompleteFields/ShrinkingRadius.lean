import Desingularization.LogResolution.SphericallyCompleteFields.FrameDistance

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

theorem isSeparable_of_isSeparable_adjoin {θ₀ θ₁ : Kb} (h0 : IsSeparable Kc θ₀)
    (h1 : IsSeparable (adjoin Kc {θ₀}).toSubfield θ₁) : IsSeparable Kc θ₁ := by
  haveI : Algebra.IsSeparable Kc (adjoin Kc {θ₀}) :=
    (isSeparable_adjoin_simple_iff_isSeparable Kc Kb).2 h0
  have h1' : IsSeparable (adjoin Kc {θ₀}) θ₁ := h1
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable Kc h1'

theorem exists_primitive_element_of_pair {θ₀ θ₁ : Kb} (h0 : IsSeparable Kc θ₀) (h1 : IsSeparable Kc θ₁) :
    ∃ θ₂ : Kb, IsSeparable Kc θ₂ ∧ adjoin Kc {θ₂} = adjoin Kc {θ₀, θ₁} := by
  haveI : Algebra.IsSeparable Kc (adjoin Kc {θ₀, θ₁}) :=
    isSeparable_adjoin_pair_of_isSeparable Kc Kb h0 h1
  haveI : FiniteDimensional Kc (adjoin Kc {θ₀, θ₁}) := by
    refine finiteDimensional_adjoin fun y hy => ?_
    rcases hy with rfl | hy
    · exact h0.isIntegral
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h1.isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Kc (adjoin Kc {θ₀, θ₁})
  have e : adjoin Kc {(α : Kb)} = adjoin Kc {θ₀, θ₁} := by
    simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hα
  exact ⟨α, isSeparable_of_mem Kc (adjoin Kc {θ₀, θ₁}) α.2, e⟩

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

theorem totalDegree_map_of_injective {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (hf : Function.Injective f) (G : MvPolynomial (Fin m) R) :
    (MvPolynomial.map f G).totalDegree = G.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective G hf]

def mappedEquations {E M1 : Type u} [NormedField E] [NormedField M1] (F : PerfectPBasisTriangularFrame p E) (ψB : F.B →+* M1) :
    Set (MvPolynomial (Fin F.m) M1) :=
  {G | ∃ G₀ : MvPolynomial (Fin F.m) F.B, MvPolynomial.map F.B.subtype G₀ ∈ F.I ∧
    G = MvPolynomial.map ψB G₀}

theorem coeff_mem_fieldRange_of_mem_mappedEquations {E M1 : Type u} [NormedField E] [NormedField M1] (F : PerfectPBasisTriangularFrame p E) (ψB : F.B →+* M1) :
    ∀ G ∈ mappedEquations F ψB, ∀ α, G.coeff α ∈ ψB.fieldRange := by
  rintro G ⟨G₀, -, rfl⟩ α
  rw [MvPolynomial.coeff_map]
  exact ⟨_, rfl⟩

theorem totalDegreeBounded_mappedEquations {E M1 : Type u} [NormedField E] [NormedField M1] (F : PerfectPBasisTriangularFrame p E) (ψB : F.B →+* M1) :
    TotalDegreeBounded (mappedEquations F ψB) := by
  obtain ⟨N, hN⟩ := F.deg
  refine ⟨N, ?_⟩
  rintro G ⟨G₀, hG₀, rfl⟩
  refine (totalDegree_map_le ψB G₀).trans ?_
  rw [← totalDegree_map_of_injective F.B.subtype F.B.subtype_injective G₀]
  exact hN _ hG₀

theorem totalDegreeBounded_map_image_equations {E S : Type u} [NormedField E] [CommRing S] (F : PerfectPBasisTriangularFrame p E) (k : E →+* S) :
    TotalDegreeBounded (MvPolynomial.map k '' F.I) := by
  obtain ⟨N, hN⟩ := F.deg
  refine ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (totalDegree_map_le k G).trans (hN G hG)

theorem map_image_mappedEquations {E M1 S : Type u} [NormedField E] [NormedField M1] [CommRing S] (F : PerfectPBasisTriangularFrame p E)
    (ψB : F.B →+* M1) (h : M1 →+* S) (k : E →+* S) (hc : h.comp ψB = k.comp F.B.subtype) :
    MvPolynomial.map h '' mappedEquations F ψB = MvPolynomial.map k '' F.I := by
  ext G
  constructor
  · rintro ⟨_, ⟨G₀, hG₀, rfl⟩, rfl⟩
    exact ⟨_, hG₀, by rw [MvPolynomial.map_map, MvPolynomial.map_map, hc]⟩
  · rintro ⟨G, hG, rfl⟩
    have hr : G ∈ Set.range (MvPolynomial.map F.B.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc'
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc'
      exact ⟨⟨_, F.rat G hG n⟩, rfl⟩
    obtain ⟨G₀, rfl⟩ := hr
    exact ⟨_, ⟨G₀, hG, rfl⟩, by rw [MvPolynomial.map_map, MvPolynomial.map_map, hc]⟩

theorem isUnit_det_map_of_lowerTriangular {K L : Type u} [Field K] [Field L] {m : ℕ} (φ : K →+* L)
    (M : Matrix (Fin m) (Fin m) K) (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) :
    IsUnit (M.map φ).det :=
  isUnit_det_of_lowerTriangular _ (fun a => by simpa using hd a) (fun a l h => by simp [ht a l h])

theorem isOrthonormalPBasis_sum_elim_empty {S : Type u} [NormedField S] {n : ℕ} (w : Fin n → S) (hw : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim w (Fin.elim0 : Fin 0 → S)) := by
  have := isOrthonormalPBasis_comp_equiv (Equiv.sumEmpty (Fin n) (Fin 0)) w hw
  convert this using 1
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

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
