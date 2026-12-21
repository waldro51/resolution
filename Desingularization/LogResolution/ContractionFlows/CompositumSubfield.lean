module

public import Desingularization.LogResolution.ContractionFlows.UnitBallCoefficients

@[expose] public section

section CoefficientFieldEmbedding

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma charP_mvPowerSeries {σ : Type} (p : ℕ) [CharP Q p] : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

lemma constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ Q) :
    constantCoeff (subst a f) = constantCoeff f := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add ha, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero ha ha0 (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]

theorem eq_C_of_eq_C_on_pBasis {p : ℕ} [Fact p.Prime] [CharP Q p] {F : Type u} [Field F] {τ : Type}
    (φ : F →+* MvPowerSeries τ Q) (ι : F →+* Q) (hc : ∀ x, constantCoeff (φ x) = ι x)
    {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → F)
    (hu : ∀ x : F, ∃ a : (σ → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (hfix : ∀ m, φ (u m) = C (ι (u m))) (x : F) : φ x = C (ι x) := by
  classical
  haveI := charP_mvPowerSeries (σ := τ) (Q := Q) p
  have key : ∀ N : ℕ, ∀ x : F, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (φ x - C (ι x)) := by
    intro N
    induction N with
    | zero =>
      intro x J hJ
      have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by simpa using hJ)
      subst this
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc, constantCoeff_C, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hu x
      have hmon : ∀ I : σ → Fin p, φ (∏ m, u m ^ (I m : ℕ)) = C (ι (∏ m, u m ^ (I m : ℕ))) := by
        intro I
        simp only [map_prod, map_pow, hfix]
      have e : φ x - C (ι x) = ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * (φ (a I) - C (ι (a I))) ^ p := by
        have h1 : φ x = ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * φ (a I) ^ p := by
          rw [ha, map_sum]; exact Finset.sum_congr rfl fun I _ => by rw [map_mul, hmon, map_pow]
        have h2 : (C (ι x) : MvPowerSeries τ Q) = ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * C (ι (a I)) ^ p := by
          rw [ha, map_sum, map_sum]
          exact Finset.sum_congr rfl fun I _ => by rw [map_mul, map_mul, map_pow, map_pow]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ => by rw [sub_pow_char, mul_sub]
      rw [e]
      have : ∀ s : Finset (σ → Fin p),
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ (N + 1)) (∑ I ∈ s, C (ι (∏ m, u m ^ (I m : ℕ))) * (φ (a I) - C (ι (a I))) ^ p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro J _; simp
        | insert b s hb ihs =>
          rw [Finset.sum_insert hb]
          refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add ?_ ihs
          have h1 := (ih (a b)).pow p
          rw [← pow_succ] at h1
          exact h1.mul_left _
      exact this Finset.univ
  ext J
  have hlt : J.degree < p ^ J.degree := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have := key J.degree x J hlt
  rw [map_sub, sub_eq_zero] at this
  exact this

noncomputable def compSubst {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (φ : R →+* MvPowerSeries σ Q) : R →+* MvPowerSeries τ Q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero ha0)).toRingHom.comp φ

lemma compSubst_apply {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (φ : R →+* MvPowerSeries σ Q) (x : R) :
    compSubst ha0 φ x = subst a (φ x) := by
  simp [compSubst, coe_substAlgHom]

lemma norm_coeff_compSubst_le {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (a s)) (φ : R →+* MvPowerSeries σ Q) (x : R)
    {c : ℝ} (hc : 0 ≤ c) (hx : ∀ I, ‖coeff I (φ x)‖ ≤ c) (I : τ →₀ ℕ) :
    ‖coeff I (compSubst ha0 φ x)‖ ≤ c := by
  rw [compSubst_apply]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le ha0 ha hc hx I

lemma constantCoeff_compSubst {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (φ : R →+* MvPowerSeries σ Q) (x : R) :
    constantCoeff (compSubst ha0 φ x) = constantCoeff (φ x) := by
  rw [compSubst_apply, constantCoeff_subst_of_constantCoeff_eq_zero ha0]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_imageAmbientField {x : P} (hx : x ∈ Y.T.KK) : Z.E.i x ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, hx, rfl⟩

lemma embedding_mem_ambientField {x : P} (hx : x ∈ Y.T.KK) : Z.E.i x ∈ Z.N := by
  have := Z.Z.cst ⟨Z.E.i x, embedding_mem_imageAmbientField Z hx⟩ ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_imageAmbientField Z hx⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Z.mem ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_imageAmbientField Z hx⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rw [this] at h2; exact h2

lemma coeff_powerSeries_mk {R : Type*} [Semiring R] (g : ℕ → R) (I : Unit →₀ ℕ) :
    MvPowerSeries.coeff I (PowerSeries.mk g) = g (I ()) := rfl

noncomputable def alternatingFlowSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P), by
      rw [show (-1 : Z.E.Q) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P) =
        Z.E.i ((-1) ^ m * ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P)) by simp]
      exact embedding_mem_imageAmbientField Z (Y.T.le₂ (Y.T.K'.mul_mem (Y.T.K'.pow_mem (Y.T.K'.neg_mem Y.T.K'.one_mem) m)
        (PowerSeries.coeff m (W.ψ x)).2))⟩,
   ⟨‖x‖, fun I => by
      rw [coeff_powerSeries_mk]
      show ‖(-1 : Z.E.Q) ^ I () * Z.E.i _‖ ≤ _
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact W.le x (I ())⟩⟩

lemma coeffFieldEmbedding_eq_eval_alternatingFlowSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (alternatingFlowSeries Z x) :=
  Z.κ_eq x (alternatingFlowSeries Z x) fun m => by simp [alternatingFlowSeries, PowerSeries.coeff_mk]

lemma coeffFieldEmbedding_mem_ambientField (x : Y.T.K') : Z.κ x ∈ Z.N := by rw [coeffFieldEmbedding_eq_eval_alternatingFlowSeries]; exact Z.Z.mem _

lemma coeffFieldEmbedding_mem_coeffSubfield (x : Y.T.K') : Z.κ x ∈ Z.Kb := by
  rw [coeffFieldEmbedding_eq_eval_alternatingFlowSeries]
  exact Z.Kb_mem _ fun m => ⟨(-1) ^ m * PowerSeries.coeff m (W.ψ x), by simp [alternatingFlowSeries, PowerSeries.coeff_mk]⟩

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i x := by
  rw [coeffFieldEmbedding_eq_eval_alternatingFlowSeries]
  refine Z.Z.cst ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩ _ ?_
  refine PowerSeries.ext fun m => Subtype.ext ?_
  rcases m with _ | m <;> simp [alternatingFlowSeries, hx, PowerSeries.coeff_C]

lemma coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield (x : Y.T.K') (hx : (x : P) ∈ Y.T.P₀) : Z.κ x = Z.E.i x :=
  coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z x (W.apply_eq_C_of_mem_perfectSubfield x hx)

lemma coeffFieldEmbedding_lastCoord (x : Y.T.K') (hx : (x : P) = η (lastCoord t hj)) :
    Z.κ x = Z.E.i x - Z.E.i W.lam * Z.b₀ := by
  have hlK : ((W.lam : Y.T.K') : P) ∈ Y.T.KK := Y.T.le₂ W.lam.2
  set a : Z.N₀ := ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩
  set c : Z.N₀ := ⟨-Z.E.i W.lam, Z.N₀.neg_mem (embedding_mem_imageAmbientField Z hlK)⟩
  let f1 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩
  let fc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let f2 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fc.2 fX.2⟩
  have e1 : (alternatingFlowSeries Z x).1 = f1.1 + f2.1 := by
    refine PowerSeries.ext fun m => Subtype.ext ?_
    rcases m with _ | _ | m <;> simp [alternatingFlowSeries, f1, f2, a, c, W.mv x hx, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rw [coeffFieldEmbedding_eq_eval_alternatingFlowSeries, Z.Z.add f1 f2 _ e1, Z.Z.mul fc fX f2 rfl, Z.Z.cst a f1 rfl, Z.Z.cst c fc rfl,
    Z.b₀_eq fX rfl]
  simp [a, c]; ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

end CoefficientFieldEmbedding

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_coeffSubfield (x : Y.T.K') : Z.E.i x ∈ Z.Kb := by
  have hc := Z.Z.cst ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩
    ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ (fun m => by
    rcases m with _ | m
    · exact ⟨x, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C]⟩)
  rw [hc] at h2; exact h2

noncomputable def embeddingHom : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.E.i x, embedding_mem_coeffSubfield Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

noncomputable def kappaHom : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.κ x, coeffFieldEmbedding_mem_coeffSubfield Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] lemma coe_embeddingHom (x : Y.T.K') : ((embeddingHom Z x : Z.Kb) : Z.E.Q) = Z.E.i x := rfl
@[simp] lemma coe_kappaHom (x : Y.T.K') : ((kappaHom Z x : Z.Kb) : Z.E.Q) = Z.κ x := rfl

lemma norm_embeddingHom (x : Y.T.K') : ‖embeddingHom Z x‖ = ‖x‖ := Z.E.iso _
lemma norm_kappaHom (x : Y.T.K') : ‖kappaHom Z x‖ = ‖x‖ := Z.κ_iso x

noncomputable def startCoordinate : Z.Kb := Z.us (.inr 0)
lemma coe_startCoordinate : ((startCoordinate Z : Z.Kb) : Z.E.Q) = Z.b₀ := Z.us_eq.2 0

noncomputable def coeffFieldImage : Subfield Z.Kb := (kappaHom Z).fieldRange
noncomputable def coeffFieldAdjoinClosure : Subfield Z.Kb :=
  (coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => startCoordinate Z)).topologicalClosure

lemma kappaHom_mem_coeffFieldImage (x : Y.T.K') : kappaHom Z x ∈ coeffFieldImage Z := ⟨x, rfl⟩
lemma coeffFieldImage_le_coeffFieldAdjoinClosure : coeffFieldImage Z ≤ coeffFieldAdjoinClosure Z := le_sup_left.trans (Subfield.le_topologicalClosure _)
lemma startCoordinate_mem_coeffFieldAdjoinClosure : startCoordinate Z ∈ coeffFieldAdjoinClosure Z :=
  Subfield.le_topologicalClosure _ (le_sup_right (a := coeffFieldImage Z) (Subfield.subset_closure ⟨0, rfl⟩))

lemma embeddingHom_eq_kappaHom_of_mem_perfectSubfield (x : Y.T.K') (hx : (x : P) ∈ Y.T.P₀) : embeddingHom Z x = kappaHom Z x :=
  Subtype.ext (by simp [coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z x hx])

lemma mem_baseSubfield_of_lt (m : Fin n) (hm : (m : ℕ) < j + 1) : t m ∈ baseSubfield k t (j + 1) :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩

lemma eta_mem_coeffField_of_mem_baseSubfield {h : K} (hh : h ∈ baseSubfield k t (j + 1)) : η h ∈ Y.T.K' :=
  Y.T.B₀_le h (Y.B₀_eq ▸ hh)

def comapIntermediateField (A : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ A) : IntermediateField k K :=
  { A.comap (η : K →+* P) with
    algebraMap_mem' := fun c => by
      show η (algebraMap k K c) ∈ A
      rw [AlgHom.commutes]; exact hk c }

lemma embeddingHom_mem_coeffFieldAdjoinClosure_of_mem_baseSubfield {h : K} (hh : h ∈ baseSubfield k t (j + 1)) : embeddingHom Z ⟨η h, eta_mem_coeffField_of_mem_baseSubfield hh⟩ ∈ coeffFieldAdjoinClosure Z := by
  let A : Subfield P := ((coeffFieldAdjoinClosure Z).comap (embeddingHom Z)).map Y.T.K'.subtype
  have hA : ∀ x : Y.T.K', embeddingHom Z x ∈ coeffFieldAdjoinClosure Z → (x : P) ∈ A := fun x hx => ⟨x, hx, rfl⟩
  have hk : ∀ c : k, algebraMap k P c ∈ A := fun c => by
    have hP := Y.T.P₀_k c
    have := hA ⟨_, Y.T.le₁ hP⟩ (by rw [embeddingHom_eq_kappaHom_of_mem_perfectSubfield Z _ hP]; exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _))
    exact this
  have hle : baseSubfield k t (j + 1) ≤ comapIntermediateField (η := η) A hk := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    have hmK : η (t m) ∈ Y.T.K' := eta_mem_coeffField_of_mem_baseSubfield (mem_baseSubfield_of_lt m hm)
    show η (t m) ∈ A
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | heq
    · refine hA ⟨η (t m), hmK⟩ ?_
      have hB : t m ∈ baseSubfield k t j := IntermediateField.subset_adjoin _ _ ⟨m, hlt, rfl⟩
      have hfix := W.apply_eq_C_of_base ⟨η (t m), hmK⟩ (t m) hB rfl
      have : embeddingHom Z ⟨η (t m), hmK⟩ = kappaHom Z ⟨η (t m), hmK⟩ :=
        Subtype.ext (by simp [coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ hfix])
      rw [this]; exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _)
    · have hms : m = Fin.castLE hj (Fin.last j) := Fin.ext (by simp [heq])
      refine hA ⟨η (t m), hmK⟩ ?_
      have hlP : ((W.lam : Y.T.K') : P) ∈ Y.T.P₀ := W.lam_mem.1
      have e : embeddingHom Z ⟨η (t m), hmK⟩ = kappaHom Z ⟨η (t m), hmK⟩ + kappaHom Z W.lam * startCoordinate Z := by
        apply Subtype.ext
        have := coeffFieldEmbedding_lastCoord Z ⟨η (t m), hmK⟩ (by simp [lastCoord, hms])
        simp only [coe_embeddingHom, Subfield.coe_add, Subfield.coe_mul, coe_kappaHom, coe_startCoordinate]
        rw [this, coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z _ hlP]; ring
      rw [e]
      exact (coeffFieldAdjoinClosure Z).add_mem (coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _))
        ((coeffFieldAdjoinClosure Z).mul_mem (coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _)) (startCoordinate_mem_coeffFieldAdjoinClosure Z))
  obtain ⟨x, hx, hxe⟩ := hle hh
  have : x = ⟨η h, eta_mem_coeffField_of_mem_baseSubfield hh⟩ := Subtype.ext hxe
  rw [← this]; exact hx

noncomputable def groundImageSubring : Subring Z.E.Q := ((Z.E.i : P →+* Z.E.Q).comp (η : K →+* P)).range
noncomputable def compositumSubfield : Subfield Z.E.Q := Z.κ.fieldRange ⊔ Subfield.closure (groundImageSubring Z : Set Z.E.Q)
noncomputable def compositumClosure : Subfield Z.E.Q := (compositumSubfield Z).topologicalClosure

lemma coeffFieldEmbedding_mem_compositumSubfield (x : Y.T.K') : Z.κ x ∈ compositumSubfield Z := le_sup_left (a := Z.κ.fieldRange) ⟨x, rfl⟩
lemma embedding_eta_mem_compositumSubfield (h : K) : Z.E.i (η h) ∈ compositumSubfield Z :=
  le_sup_right (a := Z.κ.fieldRange) (Subfield.subset_closure ⟨h, rfl⟩)

lemma eta_lastCoord_mem_coeffField : η (lastCoord t hj) ∈ Y.T.K' := eta_mem_coeffField_of_mem_baseSubfield (mem_baseSubfield_of_lt _ (by simp))

lemma coeffFieldEmbedding_slope_ne_zero : Z.κ W.lam ≠ 0 := by
  rw [coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z _ W.lam_mem.1]
  exact (map_ne_zero Z.E.i).2 fun h => W.lam_mem.2 (Subtype.ext h)

lemma variableImage_eq : (Z.b₀ : Z.E.Q) = (Z.E.i (η (lastCoord t hj)) - Z.κ ⟨η (lastCoord t hj), eta_lastCoord_mem_coeffField⟩) / Z.κ W.lam := by
  have e := coeffFieldEmbedding_lastCoord Z ⟨η (lastCoord t hj), eta_lastCoord_mem_coeffField⟩ rfl
  rw [← coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z W.lam W.lam_mem.1] at e
  rw [eq_div_iff (coeffFieldEmbedding_slope_ne_zero Z)]
  linear_combination e

lemma variableImage_mem_compositumSubfield : (Z.b₀ : Z.E.Q) ∈ compositumSubfield Z := by
  rw [variableImage_eq Z]
  exact (compositumSubfield Z).div_mem ((compositumSubfield Z).sub_mem (embedding_eta_mem_compositumSubfield Z _) (coeffFieldEmbedding_mem_compositumSubfield Z _)) (coeffFieldEmbedding_mem_compositumSubfield Z _)

lemma coe_mem_compositumClosure_of_mem_coeffFieldAdjoinClosure : ∀ z ∈ coeffFieldAdjoinClosure Z, ((z : Z.Kb) : Z.E.Q) ∈ compositumClosure Z := by
  have hcl : IsClosed (((compositumClosure Z).comap Z.Kb.subtype : Subfield Z.Kb) : Set Z.Kb) :=
    (Subfield.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hle : coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => startCoordinate Z) ≤ (compositumClosure Z).comap Z.Kb.subtype := by
    refine sup_le ?_ (Subfield.closure_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact Subfield.le_topologicalClosure _ (coeffFieldEmbedding_mem_compositumSubfield Z x)
    · rintro _ ⟨_, rfl⟩
      show ((startCoordinate Z : Z.Kb) : Z.E.Q) ∈ compositumClosure Z
      rw [coe_startCoordinate]; exact Subfield.le_topologicalClosure _ (variableImage_mem_compositumSubfield Z)
  intro z hz
  exact Subfield.topologicalClosure_minimal _ hle hcl hz

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution
