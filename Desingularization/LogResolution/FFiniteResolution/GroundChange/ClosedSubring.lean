module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEnlargement

@[expose] public section

section RelationIdealRename

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

lemma isRestricted_restrictYZero_eval₂ (F : FrobeniusFiniteFrame p E κ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact isRestricted_restrictYZero_approxHomTaylor F c
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add, restrictYZero_add]; exact isRestricted_add hP hQ
  | mul_X P i hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, restrictYZero_mul]; exact isRestricted_mul hP (isRestricted_restrictYZero_frameLinearForms F i)

lemma isRestricted_relationsAtZero (F : FrobeniusFiniteFrame p E κ) (i : Fin F.nf) : Desingularization.NonarchimedeanAnalysis.IsRestricted (F.relationsAtZero i) := isRestricted_restrictYZero_eval₂ F (F.f i)

noncomputable def idealGenerators (F : FrobeniusFiniteFrame p E κ) : Fin (F.nf + 1) → MvPowerSeries (Fin F.m) E :=
  fun k => if h : (k : ℕ) < F.nf then F.relationsAtZero ⟨k, h⟩ else X ⟨0, F.m_pos⟩ - 1

lemma isRestricted_idealGenerators (F : FrobeniusFiniteFrame p E κ) (k : Fin (F.nf + 1)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (idealGenerators F k) := by
  unfold idealGenerators; split_ifs
  · exact isRestricted_relationsAtZero F _
  · exact isRestricted_sub (isRestricted_X _) isRestricted_one

lemma memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers (F : FrobeniusFiniteFrame p E κ) (G : MvPowerSeries (Fin F.m) E) : F.MemIdealRelationsAtZeroWithUnit G ↔ MemSpanRestrictedMultipliers (idealGenerators F) G := by
  constructor
  · rintro ⟨q, q0, hq, hq0, rfl⟩
    refine ⟨fun k => if h : (k : ℕ) < F.nf then q ⟨k, h⟩ else q0, fun k => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hq _
      · exact hq0
    · rw [Fin.sum_univ_castSucc]
      simp [idealGenerators]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun i => q (Fin.castSucc i), q (Fin.last _), fun i => hq _, hq _, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp [idealGenerators]

lemma memIdealRelationsAtZeroWithUnit_of_mem_span (F : FrobeniusFiniteFrame p E κ) {Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}
    (hQ : Q ∈ Ideal.span (Set.range F.f)) : F.MemIdealRelationsAtZeroWithUnit (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hQ
  refine ⟨fun i => restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (c i)), 0, fun i => isRestricted_restrictYZero_eval₂ F _,
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, ?_⟩
  rw [zero_mul, add_zero]
  change restrictYZero (MvPolynomial.eval₂Hom F.alT (frameLinearForms F.M F.a) _) = _
  rw [map_sum, restrictYZero_eq_setYZeroRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ← restrictYZero_eq_setYZeroRingHom, ← restrictYZero_eq_setYZeroRingHom]
  rfl

lemma isRestricted_rename {m m' : ℕ} (f : Fin m ↪ Fin m') {G : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (rename f G) := by
  intro δ hδ
  apply ((hG δ hδ).image (Finsupp.mapDomain f)).subset
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  by_contra hn
  have hK0 : K ∉ Set.range (Finsupp.mapDomain f) := by
    rintro ⟨I, rfl⟩
    refine hn ⟨I, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rwa [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename] at hK
  rw [coeff_rename_eq_zero _ _ hK0, norm_zero] at hK
  linarith

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]
variable {F : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {F' : FrobeniusFiniteFrame p E κ} {x' : Fin F'.m → Pf}
  {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}

lemma sumMap_comp_sumMap {a b c d g h : ℕ} (e : Fin a ↪ Fin b) (e1 : Fin c ↪ Fin d) (e' : Fin b ↪ Fin g)
    (e1' : Fin d ↪ Fin h) : (⇑(e'.sumMap e1') ∘ ⇑(e.sumMap e1)) = ⇑((e.trans e').sumMap (e1.trans e1')) := by
  funext i; rcases i with i | i <;> rfl

theorem FrameEnlargement.trans {F'' : FrobeniusFiniteFrame p E κ} {x'' : Fin F''.m → Pf} {e' : Fin F'.m ↪ Fin F''.m}
    {e1' : Fin F'.M1 ↪ Fin F''.M1} {ψ' : Fin F''.m ⊕ Fin F''.M1 → MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ}
    (h : FrameEnlargement F ι x F' x' e e1 ψ) (h' : FrameEnlargement F' ι x' F'' x'' e' e1' ψ') (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) :
    FrameEnlargement F ι x F'' x'' (e.trans e') (e1.trans e1') (fun i => MvPolynomial.aeval ψ (ψ' i)) where
  xe l := by simp only [Function.Embedding.trans_apply, h'.xe, h.xe]
  fv := h'.fv
  aacl := h'.aacl.trans h.aacl
  eP := h'.eP.trans h.eP
  eρ := h'.eρ.trans h.eρ
  eal := h'.eal.trans h.eal
  ej := by
    obtain ⟨hj, hu⟩ := h.ej
    obtain ⟨hj', hu'⟩ := h'.ej
    exact ⟨hj'.trans hj, fun s => by rw [← hu s, ← hu' (Fin.cast hj.symm s)]; rfl⟩
  es0 := by
    obtain ⟨hj, hu⟩ := h.es0
    obtain ⟨hj', hu'⟩ := h'.es0
    exact ⟨hj'.trans hj, fun s => by rw [← hu s, ← hu' (Fin.cast hj.symm s)]; rfl⟩
  ess := by
    obtain ⟨h1, hs, hi⟩ := h.ess
    obtain ⟨h1', hs', hi'⟩ := h'.ess
    refine ⟨h1'.trans h1, fun b => ?_, fun b => ?_⟩
    · rw [← hs b, ← hs' (Fin.cast h1.symm b)]; rfl
    · rw [show Fin.cast (h1'.trans h1).symm b = Fin.cast h1'.symm (Fin.cast h1.symm b) from rfl, hi', hi,
        Sum.map_map]
      rfl
  ent := by
    obtain ⟨hn, ht⟩ := h.ent
    obtain ⟨hn', ht'⟩ := h'.ent
    refine ⟨hn'.trans hn, fun i => ?_⟩
    rw [show Fin.cast (hn'.trans hn).symm i = Fin.cast hn'.symm (Fin.cast hn.symm i) from rfl, ht', ht]
    rfl
  ezero := by simp only [Function.Embedding.trans_apply, h.ezero, h'.ezero]
  eM l l' := by simp only [Function.Embedding.trans_apply, h'.eM, h.eM]
  eM0 l l'' hl := by
    by_cases hr : l'' ∈ Set.range e'
    · obtain ⟨k, rfl⟩ := hr
      have hk : k ∉ Set.range e := fun ⟨j, hj⟩ => hl ⟨j, by simp [hj]⟩
      simp only [Function.Embedding.trans_apply, h'.eM, h.eM0 l k hk]
    · exact h'.eM0 (e l) l'' hr
  ea r l := by simp only [Function.Embedding.trans_apply, h'.ea, h.ea]
  ea0 r l'' hl := by
    by_cases hr : l'' ∈ Set.range e'
    · obtain ⟨k, rfl⟩ := hr
      have hk : k ∉ Set.range e := fun ⟨j, hj⟩ => hl ⟨j, by simp [hj]⟩
      simp only [Function.Embedding.trans_apply, h'.ea, h.ea0 r k hk]
    · exact h'.ea0 (e1 r) l'' hr
  eτ := by
    obtain ⟨hτ, ht⟩ := h.eτ
    obtain ⟨hτ', ht'⟩ := h'.eτ
    refine ⟨hτ'.trans hτ, fun b => ?_⟩
    rw [show Fin.cast (hτ'.trans hτ).symm b = Fin.cast hτ'.symm (Fin.cast hτ.symm b) from rfl, ht', ht,
      MvPolynomial.rename_rename]
    rw [show (Sum.map ⇑e' ⇑e1' ∘ Sum.map ⇑e ⇑e1) = Sum.map ⇑(e.trans e') ⇑(e1.trans e1') from
      funext fun i => by rcases i with i | i <;> rfl]
  ψX i := by
    have : Sum.map (⇑(e.trans e')) (⇑(e1.trans e1')) i = Sum.map e' e1' (Sum.map e e1 i) := by
      rcases i with i | i <;> rfl
    simp only [this, h'.ψX, MvPolynomial.aeval_X, h.ψX]
  ideal Q := by
    have : MvPolynomial.aeval (fun i => MvPolynomial.aeval ψ (ψ' i)) Q =
        MvPolynomial.aeval ψ (MvPolynomial.aeval ψ' Q) := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [this, h.ideal, h'.ideal]
  ealT c := by
    rw [h'.ealT, h.ealT]
    simp only [rename_rename, sumMap_comp_sumMap]
  ehXY i := by
    have : Sum.map (⇑(e.trans e')) (⇑(e1.trans e1')) i = Sum.map e' e1' (Sum.map e e1 i) := by
      rcases i with i | i <;> rfl
    rw [this, h'.ehXY, h.ehXY]
    simp only [rename_rename, sumMap_comp_sumMap]
  val i := by rw [h'.val i, evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement h hι hx]

lemma rename_eval₂_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    rename (e.sumMap e1) (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q) =
      MvPolynomial.eval₂ F'.alT (frameLinearForms F'.M F'.a) (MvPolynomial.rename (Sum.map e e1) Q) := by
  rw [MvPolynomial.eval₂_rename]
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C, h.ealT]
  | add P Q hP hQ => simp only [MvPolynomial.eval₂_add, map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, map_mul, hP, MvPolynomial.eval₂_X, Function.comp_apply, h.ehXY]

lemma memIdealRelationsAtZeroWithUnit_rename_relationsAtZero (h : FrameEnlargement F ι x F' x' e e1 ψ) (i : Fin F.nf) : F'.MemIdealRelationsAtZeroWithUnit (rename e (F.relationsAtZero i)) := by
  change F'.MemIdealRelationsAtZeroWithUnit (rename e (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (F.f i))))
  rw [← restrictYZero_rename e e1, rename_eval₂_of_frameEnlargement h]
  refine memIdealRelationsAtZeroWithUnit_of_mem_span F' ((h.ideal _).1 ?_)
  rw [aeval_rename_of_frameEnlargement h]
  exact Ideal.subset_span ⟨i, rfl⟩

lemma memIdealRelationsAtZeroWithUnit_rename (h : FrameEnlargement F ι x F' x' e e1 ψ) {G : MvPowerSeries (Fin F.m) E} (hG : F.MemIdealRelationsAtZeroWithUnit G) :
    F'.MemIdealRelationsAtZeroWithUnit (rename e G) := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hG
  rw [memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers]
  rw [map_add, map_sum, map_mul, map_sub, map_one, rename_X, h.ezero]
  refine memSpanRestrictedMultipliers_add (memSpanRestrictedMultipliers_sum _ _ fun i _ => ?_) ?_
  · rw [map_mul]
    exact memSpanRestrictedMultipliers_mul _ (isRestricted_rename e (hq i)) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_rename_relationsAtZero h i))
  · refine memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hq0) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 ⟨fun _ => 0, 1, fun _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero,
      isRestricted_one, by simp⟩)

lemma memIdealRelationsAtZeroWithUnit_frameLinearForms_sub_rename (h : FrameEnlargement F ι x F' x' e e1 ψ) (i : Fin F'.m ⊕ Fin F'.M1) :
    F'.MemIdealRelationsAtZeroWithUnit (restrictYZero (frameLinearForms F'.M F'.a i) - rename e (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (ψ i)))) := by
  have hQ : (MvPolynomial.X i - MvPolynomial.rename (Sum.map e e1) (ψ i)) ∈ Ideal.span (Set.range F'.f) := by
    refine (h.ideal _).1 ?_
    rw [map_sub, MvPolynomial.aeval_X, aeval_rename_of_frameEnlargement h, sub_self]
    exact Ideal.zero_mem _
  have := memIdealRelationsAtZeroWithUnit_of_mem_span F' hQ
  rwa [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, ← rename_eval₂_of_frameEnlargement h, restrictYZero_sub, restrictYZero_rename] at this

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end RelationIdealRename

section EnlargedRelations

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E : Type u} [NormedField E] {m M1 m' M1' : ℕ}

lemma sum_elim_left_mapDomain_sumMap (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ((Finsupp.mapDomain (e.sumMap e1) I).sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) =
      I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i := by
  rw [Finsupp.sum_mapDomain_index (fun b => by rcases b <;> rfl) (fun b m1 m2 => by rcases b <;> simp)]
  refine Finsupp.sum_congr fun i _ => ?_
  rcases i <;> rfl

lemma sum_elim_right_mapDomain_sumMap (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ((Finsupp.mapDomain (e.sumMap e1) I).sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) =
      I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i := by
  rw [Finsupp.sum_mapDomain_index (fun b => by rcases b <;> rfl) (fun b m1 m2 => by rcases b <;> simp)]
  refine Finsupp.sum_congr fun i _ => ?_
  rcases i <;> rfl

lemma norm_coeff_rename_mul_pow_le (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') {G : MvPowerSeries (Fin m ⊕ Fin M1) E} {R ε r : ℝ}
    (hr : 0 ≤ r) (h : ∀ I, ‖coeff I G‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r) (K : Fin m' ⊕ Fin M1' →₀ ℕ) :
    ‖coeff K (rename (e.sumMap e1) G)‖ * R ^ (K.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ε ^ (K.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r := by
  classical
  by_cases hK : K ∈ Set.range (Finsupp.mapDomain (e.sumMap e1))
  · obtain ⟨I, rfl⟩ := hK
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain,
      sum_elim_left_mapDomain_sumMap, sum_elim_right_mapDomain_sumMap]
    exact h I
  · rw [coeff_rename_eq_zero _ _ hK, norm_zero, zero_mul, zero_mul]; exact hr

lemma isWeightedRestricted_rename (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') {G : MvPowerSeries (Fin m ⊕ Fin M1) E} {R ε : ℝ}
    (h : IsWeightedRestricted R ε G) : IsWeightedRestricted R ε (rename (e.sumMap e1) G) := by
  classical
  intro δ hδ
  apply ((h δ hδ).image (Finsupp.mapDomain (e.sumMap e1))).subset
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  by_cases hr : K ∈ Set.range (Finsupp.mapDomain (e.sumMap e1))
  · obtain ⟨I, rfl⟩ := hr
    have hc : coeff (Finsupp.mapDomain (e.sumMap e1) I) (rename (e.sumMap e1) G) = coeff I G := by
      rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
    refine ⟨I, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]
    change δ ≤ ‖coeff I G‖ * _ * _
    have := hK
    change δ ≤ ‖coeff (Finsupp.mapDomain (e.sumMap e1) I) (rename (e.sumMap e1) G)‖ * _ * _ at this
    rwa [hc, sum_elim_left_mapDomain_sumMap, sum_elim_right_mapDomain_sumMap] at this
  · exfalso
    change δ ≤ ‖coeff K (rename (e.sumMap e1) G)‖ * _ * _ at hK
    rw [coeff_rename_eq_zero _ _ hr, norm_zero, zero_mul, zero_mul] at hK
    linarith

end

section
variable {κ : Type u} [Field κ] {σ τ : Type}

lemma sub_rename_aeval_mem (f : σ → τ) (ψ : τ → MvPolynomial σ κ) (J : Ideal (MvPolynomial τ κ))
    (hgen : ∀ i, MvPolynomial.X i - MvPolynomial.rename f (ψ i) ∈ J) (P : MvPolynomial τ κ) :
    P - MvPolynomial.rename f (MvPolynomial.aeval ψ P) ∈ J := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]; exact J.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X]
    have : P * MvPolynomial.X i - MvPolynomial.rename f (MvPolynomial.aeval ψ P) * MvPolynomial.rename f (ψ i) =
        (P - MvPolynomial.rename f (MvPolynomial.aeval ψ P)) * MvPolynomial.X i +
          MvPolynomial.rename f (MvPolynomial.aeval ψ P) * (MvPolynomial.X i - MvPolynomial.rename f (ψ i)) := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_right _ hP) (J.mul_mem_left _ (hgen i))

lemma aeval_mem_span_iff_mem_span {n n' : ℕ} (f : σ → τ) (ψ : τ → MvPolynomial σ κ) (g : Fin n → MvPolynomial σ κ)
    (g' : Fin n' → MvPolynomial τ κ)
    (hf : ∀ i, MvPolynomial.rename f (g i) ∈ Ideal.span (Set.range g'))
    (hf' : ∀ k, MvPolynomial.aeval ψ (g' k) ∈ Ideal.span (Set.range g))
    (hgen : ∀ i, MvPolynomial.X i - MvPolynomial.rename f (ψ i) ∈ Ideal.span (Set.range g'))
    (Q : MvPolynomial τ κ) :
    MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range g) ↔ Q ∈ Ideal.span (Set.range g') := by
  constructor
  · intro hQ
    have h1 := sub_rename_aeval_mem f ψ _ hgen Q
    have h2 : MvPolynomial.rename f (MvPolynomial.aeval ψ Q) ∈ Ideal.span (Set.range g') := by
      have : Ideal.span (Set.range g) ≤ (Ideal.span (Set.range g')).comap (MvPolynomial.rename f) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hf i
      exact this hQ
    have := (Ideal.span (Set.range g')).add_mem h1 h2
    rwa [sub_add_cancel] at this
  · intro hQ
    have : Ideal.span (Set.range g') ≤ (Ideal.span (Set.range g)).comap (MvPolynomial.aeval ψ).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hf' k
    exact this hQ

end

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

noncomputable def enlargedRelations (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1')
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ) : Fin (F.nf + 1) → MvPolynomial (Fin m' ⊕ Fin M1') κ :=
  fun k => if h : (k : ℕ) < F.nf then MvPolynomial.rename (Sum.map e e1) (F.f ⟨k, h⟩) else gnew

lemma enlargedRelations_castSucc (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1')
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ) (i : Fin F.nf) :
    enlargedRelations F e e1 gnew (Fin.castSucc i) = MvPolynomial.rename (Sum.map e e1) (F.f i) := by
  simp [enlargedRelations]

lemma enlargedRelations_last (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1')
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ) : enlargedRelations F e e1 gnew (Fin.last _) = gnew := by
  simp [enlargedRelations]

noncomputable def enlarge (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (M' : Matrix (Fin m') (Fin m') E) (a' : Matrix (Fin M1') (Fin m') E)
    (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1') (hm' : 0 < m')
    (diag : ∀ i, M' i i ∈ F.P ∧ M' i i ≠ 0) (tri : ∀ i l, i < l → M' i l = 0)
    (M00 : M' ⟨0, hm'⟩ ⟨0, hm'⟩ = 1)
    (t_row : ∀ i (l : Fin m'), (l : ℕ) ≠ 0 → a' (e1 (F.tIdx i)) l = 0)
    (s0_t : ∀ i, ∃ i', F.al (F.s0 i) = a' (e1 (F.tIdx i')) ⟨0, hm'⟩)
    (hh : ∀ i, frameLinearForms M' a' (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i))
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ)
    (hpb : ∀ P : MvPolynomial (Fin m' ⊕ Fin M1') κ, ∃ Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ,
      P - MvPolynomial.rename (Sum.map e e1) Q ∈ Ideal.span (Set.range (enlargedRelations F e e1 gnew))) : FrobeniusFiniteFrame p E κ where
  P := F.P
  perf := F.perf
  onto := F.onto
  j := F.j
  u := F.u
  opb := F.opb
  m := m'
  M := M'
  diag := diag
  tri := tri
  e0 := F.e0
  e'' := F.e''
  s0 := F.s0
  ss := F.ss
  pbst := F.pbst
  al := F.al
  al_le := F.al_le
  ρ := F.ρ
  ρ_lt := F.ρ_lt
  M1 := M1'
  a := a'
  m_pos := hm'
  nt := F.nt
  tIdx := fun i => e1 (F.tIdx i)
  t_row := t_row
  s0_t := s0_t
  ssIdx := fun b => Sum.map e e1 (F.ssIdx b)
  alT := (rename (R := E) (e.sumMap e1)).toRingHom.comp F.alT
  alT_s0 i := by simp [F.alT_s0]
  alT_ss b := by
    simp only [RingHom.coe_comp, Function.comp_apply, F.alT_ss, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hh]
  alT_le c I := by
    classical
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change ‖coeff I (rename (e.sumMap e1) (F.alT c))‖ ≤ 1
    rw [coeff_rename_of_embedding]
    split_ifs
    · exact F.alT_le c _
    · rw [norm_zero]; exact zero_le_one
  alT_cong R ε hR hε hε1 hρ := by
    obtain ⟨r, hr1, hr⟩ := F.alT_cong R ε hR hε hε1 hρ
    have hr0 : 0 ≤ r := le_trans (by positivity) (hr 0 0)
    refine ⟨r, hr1, fun c I => ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show C (F.al c) = rename (R := E) (e.sumMap e1) (C (F.al c)) from (rename_C _ _).symm, ← map_sub]
    exact norm_coeff_rename_mul_pow_le e e1 hr0 (hr c) I
  nf := F.nf + 1
  f := enlargedRelations F e e1 gnew
  mτ := F.mτ
  Tpol := fun b => MvPolynomial.rename (Sum.map e e1) (F.Tpol b)
  pbA P := by
    obtain ⟨Q, hQ⟩ := hpb P
    obtain ⟨c, hc⟩ := F.pbA Q
    refine ⟨fun I J => MvPolynomial.rename (Sum.map e e1) (c I J), ?_⟩
    have hsp : Ideal.span (Set.range F.f) ≤
        (Ideal.span (Set.range (enlargedRelations F e e1 gnew))).comap (MvPolynomial.rename (Sum.map e e1)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨Fin.castSucc i, enlargedRelations_castSucc F e e1 gnew i⟩
    have h2 := hsp hc
    rw [Ideal.mem_comap] at h2
    have h3 := (Ideal.span (Set.range (enlargedRelations F e e1 gnew))).add_mem hQ h2
    convert h3 using 1
    simp only [map_sub, map_sum, map_mul, map_prod, map_pow, MvPolynomial.rename_X, Sum.map_inr]
    ring
  dg := 0
  Ibar := ∅
  alT_in R ε hR hε hε1 hρ c := by
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact isWeightedRestricted_rename e e1 (F.alT_in R ε hR hε hε1 hρ c)
  M00 := M00

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end EnlargedRelations

section ClosedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]

lemma sum_map_sub_mul {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (γ γ' : Fin m → E) :
    ∑ l, ι ((γ - γ') l) * x l = ∑ l, ι (γ l) * x l - ∑ l, ι (γ' l) * x l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.sub_apply, map_sub, sub_mul]

lemma norm_sum_map_mul_le {m : ℕ} (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin m → Pf) (hx1 : ∀ l, ‖x l‖ ≤ 1)
    (b : Fin m → E) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ l, ‖b l‖ ≤ r) : ‖∑ l, ι (b l) * x l‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun l _ => by
    rw [norm_mul, hι]
    calc ‖b l‖ * ‖x l‖ ≤ r * 1 := mul_le_mul (hb l) (hx1 l) (norm_nonneg _) hr
      _ = r := mul_one r

theorem exists_best_approximation {m : ℕ} (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin m → Pf) (hx1 : ∀ l, ‖x l‖ ≤ 1)
    (hon : ∀ b : Fin m → E, ∀ l, ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖)
    (hsc : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E)) (y : Pf) :
    ∃ β : Fin m → E, ∀ γ : Fin m → E, ‖y - ∑ l, ι (β l) * x l‖ ≤ ‖y - ∑ l, ι (γ l) * x l‖ := by
  set r : (Fin m → E) → ℝ := fun γ => ‖y - ∑ l, ι (γ l) * x l‖ with hr
  have key : ∀ γ γ' l, ‖γ l - γ' l‖ ≤ max (r γ) (r γ') := by
    intro γ γ' l
    have h1 := hon (γ - γ') l
    rw [sum_map_sub_mul] at h1
    have : ∑ l, ι (γ l) * x l - ∑ l, ι (γ' l) * x l =
        (y - ∑ l, ι (γ' l) * x l) - (y - ∑ l, ι (γ l) * x l) := by ring
    rw [this] at h1
    refine h1.trans ?_
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact (max_comm _ _).le
  have hpt : ∀ l, ∃ z : (⊤ : Subfield E), ∀ γ : Fin m → E, ‖(z : E) - γ l‖ ≤ r γ := by
    intro l
    obtain ⟨z, hz⟩ := hsc (Set.range fun γ : Fin m → E => ((⟨γ l, trivial⟩ : (⊤ : Subfield E)), r γ))
      ⟨_, ⟨0, rfl⟩⟩ (by
        rintro _ ⟨γ, rfl⟩ _ ⟨γ', rfl⟩
        rcases le_total (r γ) (r γ') with h | h
        · refine ⟨⟨γ l, trivial⟩, ?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg _
          · rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
            exact (key γ γ' l).trans (max_le h le_rfl)
        · refine ⟨⟨γ' l, trivial⟩, ?_, ?_⟩
          · rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, ← norm_neg, neg_sub]
            exact (key γ γ' l).trans (max_le le_rfl h)
          · rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg _)
    refine ⟨z, fun γ => ?_⟩
    have := Set.mem_iInter₂.1 hz _ ⟨γ, rfl⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at this
    exact this
  choose z hz using hpt
  refine ⟨fun l => (z l : E), fun γ => ?_⟩
  have h2 : ‖∑ l, ι ((γ - fun l => (z l : E)) l) * x l‖ ≤ r γ :=
    norm_sum_map_mul_le ι hι x hx1 _ (norm_nonneg _) fun l => by
      rw [Pi.sub_apply, ← norm_neg, neg_sub]; exact hz l γ
  rw [sum_map_sub_mul] at h2
  have : y - ∑ l, ι (z l : E) * x l =
      (y - ∑ l, ι (γ l) * x l) + (∑ l, ι (γ l) * x l - ∑ l, ι (z l : E) * x l) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h2)

end

section
variable {E Pf : Type u} [NormedField E] [NormedField Pf]

noncomputable def closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) : Subring Pf :=
  (Subring.closure (Set.range ι ∪ Set.range x)).topologicalClosure

lemma mem_closedSubring_iff {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (z : Pf) : z ∈ closedSubring ι x ↔ z ∈ closureAdjoinRange ι x := by
  unfold closedSubring closureAdjoinRange
  exact Iff.rfl

lemma closureAdjoinRange_subset_of_forall_mem {m m' : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (x' : Fin m' → Pf) (h : ∀ l, x' l ∈ closureAdjoinRange ι x) :
    closureAdjoinRange ι x' ⊆ closureAdjoinRange ι x := by
  have hcl : IsClosed (closureAdjoinRange ι x) := isClosed_closure
  refine closure_minimal ?_ hcl
  intro z hz
  rw [← mem_closedSubring_iff]
  refine (Subring.closure_le.2 ?_) hz
  rintro _ (⟨c, rfl⟩ | ⟨l, rfl⟩)
  · rw [SetLike.mem_coe, mem_closedSubring_iff]
    exact subset_closure (Subring.subset_closure (Or.inl ⟨c, rfl⟩))
  · rw [SetLike.mem_coe, mem_closedSubring_iff]; exact h l

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ]

lemma evalPolynomialAtGenerators_mem_closureAdjoinRange (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalPolynomialAtGenerators F ι x Q ∈ closureAdjoinRange ι x := by
  rw [← mem_closedSubring_iff]
  refine Subring.sum_mem _ fun s _ => Subring.mul_mem _ ?_ ?_
  · rw [mem_closedSubring_iff]; exact evalFrame_mem_closureAdjoinRange ι x _
  · unfold Finsupp.prod
    exact Subring.prod_mem _ fun j _ => Subring.pow_mem _ (by rw [mem_closedSubring_iff]; exact evalFrame_mem_closureAdjoinRange ι x _) _

lemma evalPolynomialAtGenerators_X (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (j : Fin F.m ⊕ Fin F.M1) :
    evalPolynomialAtGenerators F ι x (MvPolynomial.X j) = generatorValue F ι x j := by
  classical
  unfold evalPolynomialAtGenerators coeffValue
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X', if_pos rfl, map_one, restrictYZero_eq_setYZeroRingHom,
    map_one, evalFrame_one, one_mul, Finsupp.prod_single_index (by simp), pow_one]

lemma generatorValue_sumMap {F F' : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {x' : Fin F'.m → Pf}
    {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
    (hh : ∀ i, frameLinearForms F'.M F'.a (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i))
    (hx : ∀ l, x' (e l) = x l) (i : Fin F.m ⊕ Fin F.M1) : generatorValue F' ι x' (Sum.map e e1 i) = generatorValue F ι x i := by
  unfold generatorValue
  rw [hh, restrictYZero_rename, evalFrame_rename ι e x x' hx]

lemma evalFrame_frameCoord {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hx0 : x ⟨0, hm⟩ = 1) (l : Fin m) :
    evalFrame ι x (frameCoord l) = x l := by
  unfold frameCoord
  split_ifs with h
  · have : l = ⟨0, hm⟩ := Fin.ext h
    rw [this, hx0, evalFrame_one]
  · exact evalFrame_X ι x l

variable [CompleteSpace Pf]

lemma evalFrame_restrictYZero_frameLinearForms_inl {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (ι : E →+* Pf)
    (x : Fin m → Pf) (hm : 0 < m) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (hx0 : x ⟨0, hm⟩ = 1) (l : Fin m) :
    evalFrame ι x (restrictYZero (frameLinearForms M a (Sum.inl l))) = ∑ l', ι (M⁻¹ l l') * x l' := by
  rw [restrictYZero_eq_setYZeroRingHom]
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]
  rw [evalFrame_sum hι hx _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalFrame_mul hι hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), evalFrame_C, evalFrame_frameCoord ι x hm hx0]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end ClosedSubring
