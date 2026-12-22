module

public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
public import Desingularization.LogResolution.StableChartRefinement.LetterWords
public import Desingularization.LogResolution.ValuationCharts.AtlasOfChartsTrivialValuation

@[expose] public section

section AlgHomRingHomCorrespondence

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}

structure HasSameElements (R : Subring L) (B : Subalgebra k Ω) : Prop where
  mem : ∀ f : L, f ∈ R ↔ (f : Ω) ∈ B
  le : ∀ x ∈ B, x ∈ L

variable {R : Subring L} {B : Subalgebra k Ω}

def HasSameElements.ringEquiv (h : HasSameElements R B) : R ≃+* B where
  toFun f := ⟨((f : L) : Ω), (h.mem f).1 f.2⟩
  invFun x := ⟨⟨x, h.le x x.2⟩, (h.mem _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem HasSameElements.coe_equiv (h : HasSameElements R B) (f : R) : ((h.ringEquiv f : B) : Ω) = ((f : L) : Ω) := rfl
@[simp] theorem HasSameElements.coe_equiv_symm (h : HasSameElements R B) (x : B) : (((h.ringEquiv.symm x : R) : L) : Ω) = x := rfl

variable {F : Type u} [Field F] [Algebra k F]

def ringHomOfAlgHom (h : HasSameElements R B) (Q : B →ₐ[k] F) : R →+* F := (Q : B →+* F).comp h.ringEquiv.toRingHom

@[simp] theorem ringHomOfAlgHom_apply (h : HasSameElements R B) (Q : B →ₐ[k] F) (f : R) : ringHomOfAlgHom h Q f = Q (h.ringEquiv f) := rfl

def RespectsScalars (π : R →+* F) : Prop := ∀ (c : k) (f : R), ((f : L) : Ω) = algebraMap k Ω c → π f = algebraMap k F c

def algHomOfRingHom (h : HasSameElements R B) (π : R →+* F) (hk : RespectsScalars π) : B →ₐ[k] F :=
  { π.comp h.ringEquiv.symm.toRingHom with
    commutes' := fun c => hk c _ (by simp) }

@[simp] theorem algHomOfRingHom_apply (h : HasSameElements R B) (π : R →+* F) (hk : RespectsScalars π) (x : B) : algHomOfRingHom h π hk x = π (h.ringEquiv.symm x) := rfl

theorem ringHomOfAlgHom_algHomOfRingHom (h : HasSameElements R B) (π : R →+* F) (hk : RespectsScalars π) : ringHomOfAlgHom h (algHomOfRingHom h π hk) = π := by
  ext f; simp

theorem algHomOfRingHom_ringHomOfAlgHom (h : HasSameElements R B) (Q : B →ₐ[k] F) (hk : RespectsScalars (ringHomOfAlgHom h Q)) : algHomOfRingHom h (ringHomOfAlgHom h Q) hk = Q := by
  ext x; simp

theorem compatible_ringHomOfAlgHom (h : HasSameElements R B) (Q : B →ₐ[k] F) : RespectsScalars (ringHomOfAlgHom h Q) := by
  intro c f hf
  rw [ringHomOfAlgHom_apply]
  have : h.ringEquiv f = algebraMap k B c := Subtype.ext (by simpa using hf)
  rw [this, AlgHom.commutes]

theorem ringHomOfAlgHom_injective (h : HasSameElements R B) {Q Q' : B →ₐ[k] F} (he : ringHomOfAlgHom h Q = ringHomOfAlgHom h Q') : Q = Q' := by
  rw [← algHomOfRingHom_ringHomOfAlgHom h Q (compatible_ringHomOfAlgHom h Q), ← algHomOfRingHom_ringHomOfAlgHom h Q' (compatible_ringHomOfAlgHom h Q')]
  congr 1

noncomputable def algHomOfRingHomOrDefault (h : HasSameElements R B) (π : R →+* F) (Q : B →ₐ[k] F) : B →ₐ[k] F := by
  classical exact if hk : RespectsScalars π then algHomOfRingHom h π hk else Q

theorem ringHomOfAlgHom_algHomOfRingHomWithDefault (h : HasSameElements R B) {π : R →+* F} (hk : RespectsScalars π) (Q : B →ₐ[k] F) : ringHomOfAlgHom h (algHomOfRingHomOrDefault h π Q) = π := by
  classical
  simp only [algHomOfRingHomOrDefault, dif_pos hk]; exact ringHomOfAlgHom_algHomOfRingHom h π hk

end
end Desingularization.LogResolution.PushedBall.ChartPointTower

end AlgHomRingHomCorrespondence

section ProductChartAtlas

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

theorem mem_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ C.R, f ∈ K := by
  obtain ⟨κ, B, ⟨-, -, hB⟩, hR⟩ := C.aff
  intro f hf
  have hf' : f ∈ (C.R : Set Ω) := hf
  rw [hR] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hBK : ∀ b ∈ B, b ∈ K := fun b hb => (hB b).2 ⟨b, hb, 1, one_mem _, by simp⟩
  exact div_mem (hBK g hg) (hBK h hh)

theorem mem_adjoinTuple_of_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) : ∀ x ∈ centerSubalgebraSupAdjoin C a, x ∈ adjoinTuple K a := by
  have h1 : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple K a).toSubalgebra := by
    refine sup_le (fun f hf => ?_) ?_
    · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C f hf)
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)
  rintro x ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (h1 hg) (h1 hh)

theorem centerRing_le_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) : C.R ≤ centerSubalgebraSupAdjoin C a := fun f hf =>
  ⟨f, Algebra.mem_sup_left hf, 1, one_mem _, by simp, by simp⟩

structure ProductChartAtlas (κg : Subfield Ω) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  𝒜 : ChartAtlas k (adjoinTuple K a) (adjoinValuation K a)
  eG : 𝒜.ι ≃ {C : ValuationChart (normValuation Ω) K // C.IsCenterOfFiniteType κg}
  same' : ∀ i, HasSameElements (𝒜.R i) (centerSubalgebraSupAdjoin (eG i).1 a)
  memX' : ∀ i (x : adjoinTuple K a), x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (eG i).1.x
  le_iff' : ∀ i j, 𝒜.le i j ↔ (eG i).1.IsDominatedBy (eG j).1
  gr_iff : ∀ c, c ∈ 𝒜.gr ↔ (c : Ω) ∈ κg
  full : IsFull (normValuation Ω) K
  gLE : ∀ C C' : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κg → C.IsDominatedBy C' → C'.IsCenterOfFiniteType κg

theorem nonempty_setup [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) : Nonempty (ProductChartAtlas κg K a) := by
  obtain ⟨𝒜, eA, hR, hX, hle, hgr⟩ := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsAtlasOfCharts k Ω (normValuation Ω) K N a hV.1.1 hE hF hG
  exact ⟨⟨𝒜, eA, fun i => ⟨fun f => hR i f, fun x hx => mem_adjoinTuple_of_mem_centerSubalgebraAdjoin (eA i).1 x hx⟩, hX, hle, hgr, hF,
    fun _ _ h h' => isCenterOfFiniteType_of_isDominatedBy h h'⟩⟩

namespace ProductChartAtlas
variable (S : ProductChartAtlas κg K a)

abbrev chart (i : S.𝒜.ι) : ValuationChart (normValuation Ω) K := (S.eG i).1

abbrev index (C : ValuationChart (normValuation Ω) K) [h : Fact (C.IsCenterOfFiniteType κg)] : S.𝒜.ι := S.eG.symm ⟨C, h.out⟩

theorem chart_index (C : ValuationChart (normValuation Ω) K) [h : Fact (C.IsCenterOfFiniteType κg)] : S.chart (S.index C) = C :=
  congrArg Subtype.val (S.eG.apply_symm_apply ⟨C, h.out⟩)

theorem isCenterOfFiniteType_chart (i : S.𝒜.ι) : (S.chart i).IsCenterOfFiniteType κg := (S.eG i).2

theorem chartRing_eq_centerSubalgebraAdjoin (i : S.𝒜.ι) : HasSameElements (S.𝒜.R i) (centerSubalgebraSupAdjoin (S.chart i) a) := S.same' i

theorem mem_coordSet_iff (i : S.𝒜.ι) (x : adjoinTuple K a) : x ∈ S.𝒜.X i ↔ (x : Ω) ∈ Set.range (S.chart i).x := S.memX' i x

theorem chartIndex_le_iff_isDominatedBy (i j : S.𝒜.ι) : S.𝒜.le i j ↔ (S.chart i).IsDominatedBy (S.chart j) := S.le_iff' i j

theorem groundField_eq : S.𝒜.gr = groundComapSubfield κg (adjoinTuple K a) := Subfield.ext S.gr_iff

theorem isDominatedBy_refl (_S : ProductChartAtlas κg K a) (C : ValuationChart (normValuation Ω) K) : C.IsDominatedBy C := ValuationChart.IsDominatedBy.refl C

theorem isDominatedBy_trans (_S : ProductChartAtlas κg K a) {C₁ C₂ C₃ : ValuationChart (normValuation Ω) K} (h₁ : C₁.IsDominatedBy C₂) (h₂ : C₂.IsDominatedBy C₃) : C₁.IsDominatedBy C₃ :=
  h₁.trans h₂

theorem chartRing_index_eq_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] : HasSameElements (S.𝒜.R (S.index C)) (centerSubalgebraSupAdjoin C a) := by
  have h := S.chartRing_eq_centerSubalgebraAdjoin (S.index C)
  rw [S.chart_index] at h
  exact h

theorem mem_coordSet_index_iff (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] (x : adjoinTuple K a) : x ∈ S.𝒜.X (S.index C) ↔ (x : Ω) ∈ Set.range C.x := by
  rw [S.mem_coordSet_iff, S.chart_index]

theorem le_of_isDominatedBy {i j : S.𝒜.ι} (h : (S.chart i).IsDominatedBy (S.chart j)) : S.𝒜.le i j := (S.chartIndex_le_iff_isDominatedBy i j).2 h

theorem mem_points_iff_isPoint (i : S.𝒜.ι) (Q : centerSubalgebraSupAdjoin (S.chart i) a →ₐ[k] Ω) :
    ringHomOfAlgHom (S.chartRing_eq_centerSubalgebraAdjoin i) Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint (centerSubalgebraSupAdjoin (S.chart i) a) (S.chart i).x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X i := (S.mem_coordSet_iff i _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = (S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f := rfl
      rw [e, ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f : adjoinTuple K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ?_, fun f => ?_, fun x hx => ?_⟩
    · exact compatible_ringHomOfAlgHom (S.chartRing_eq_centerSubalgebraAdjoin i) Q c _ (by simp)
    · have := h1 ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinTuple K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (S.mem_coordSet_iff i x).1 hx
      have := h2 l ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv ⟨x, (S.𝒜.X_mem i x hx).1⟩) (by simp [hl])
      rw [ringHomOfAlgHom_apply]
      change ‖Q _‖₊ = ‖(x : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductChartAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower

end ProductChartAtlas

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

open Classical in
structure ChartTower (S : ProductChartAtlas κg K a) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) where
  hB : IsLargeHahnField k Ω
  hK : IsSmallFiniteTypeOverGround κg K
  hG : IsGaussTuple (normValuation Ω) K.val a 1
  hL : HasIsometricGaussPoints k (adjoinValuation K a) Ω
  grA : ∀ l, (ℓA l).gr = groundComapSubfield κg K
  j : ℕ → S.𝒜.ι
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  m : Fin (numLetters n nA) → (Fin e → Ω) → (S.𝒜.R (j 0) →+* Ω) → (S.𝒜.R (j 0) →+* Ω)
  hj : ∀ l, S.𝒜.le (j l) (j (l+1))
  ind : ∀ c, IsInducedPointMap S.𝒜 (letters Lt c) 31 j ρ (m c)
  ex : ∀ r, ∀ Q ∈ S.𝒜.extendablePoints Ω (j 0) (j 4), ∀ z : Fin (e + e) → Ω, (∀ c, ‖z c‖₊ ≤ ρ) →
    evalWord m (exactWordsLeft n nA e r) z Q = evalWord m (exactWordsRight n nA e r) z Q
  θ : ℝ≥0
  tt : Finset (adjoinTuple K a)
  tt_mem : ∀ i (f : adjoinTuple K a), (f : Ω) = Sum.elim (S.chart (j 0)).y (S.chart (j 0)).W i → f ∈ tt
  Lo' : Fin (1 + n + n + nA) → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (j 5)))
  hLo : ∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (j 5)))) (Lo' r l) = nearLowerTerms TH r l
  near : ∀ (h : S.𝒜.R (j 0) ≤ S.𝒜.R (j 5)), ∀ π ∈ S.𝒜.centredPoints Ω (j 5), ∀ r (z : Fin (e + e) → Ω) (z' : Fin e → Ω),
    (∀ c, ‖z c‖₊ ≤ ρ) → (∀ c, ‖z' c‖₊ ≤ ρ) → (∀ l, z' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo' r l) = 0) →
    IsCloseOnChart S.𝒜 (j 0) (tt.subtype _) θ (evalWord m (nearWordsLeft n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
      (evalWord m (nearWordsRight n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
  ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i
  Ctop : ValuationChart (normValuation Ω) K
  top : (S.chart (j 31)).IsDominatedBy Ctop
  g_mem : ∀ t, ∀ f ∈ (S.chart (j 0)).R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) ∧
    (FF t).g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)
  ψ_mem : ∀ t l jj i, (TH.ψ t l jj).coeff i ∈ centerSubalgebraSupAdjoin Ctop a ∧
    (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

abbrev baseChart : ValuationChart (normValuation Ω) K := S.chart (D.j 0)

abbrev hasSameElements_base : HasSameElements (S.𝒜.R (D.j 0)) (centerSubalgebraSupAdjoin D.baseChart a) := S.chartRing_eq_centerSubalgebraAdjoin (D.j 0)

def level (l : ℕ) : Set (centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) := {Q | ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 * l))}

noncomputable def thetaAction (b : Bool) (s : Fin e → Ω) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω :=
  algHomOfRingHomOrDefault D.hasSameElements_base (D.m (thetaLetterIndex n nA b) s (ringHomOfAlgHom D.hasSameElements_base Q)) Q
noncomputable def familyAction (b : Bool) (t : Fin n) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω :=
  algHomOfRingHomOrDefault D.hasSameElements_base (D.m (phiLetterIndex n nA b t) (fun _ => 0) (ringHomOfAlgHom D.hasSameElements_base Q)) Q
noncomputable def extraLetterAction (l : Fin nA) (c : Ω) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω :=
  algHomOfRingHomOrDefault D.hasSameElements_base (D.m (letterIndex n nA l) (fun _ => c) (ringHomOfAlgHom D.hasSameElements_base Q)) Q

theorem isCenterOfFiniteType_dominantChart : D.Ctop.IsCenterOfFiniteType κg := S.gLE _ _ (S.isCenterOfFiniteType_chart _) D.top
theorem isCenterOfFiniteType_of_isDominatedBy {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) : C.IsCenterOfFiniteType κg := S.gLE _ _ D.isCenterOfFiniteType_dominantChart hC

theorem le_index_of_le {l l' : ℕ} (h : l ≤ l') : S.𝒜.le (D.j l) (D.j l') := by
  induction l', h using Nat.le_induction with
  | base => exact S.𝒜.le_refl _
  | succ l' _ ih => exact S.𝒜.le_trans _ _ _ ih (D.hj l')

theorem atlasLevel_subset_of_le {l l' : ℕ} (h : l ≤ l') : S.𝒜.extendablePoints Ω (D.j 0) (D.j l') ⊆ S.𝒜.extendablePoints Ω (D.j 0) (D.j l) := by
  rintro Q ⟨h1, π, hπ, rfl⟩
  refine ⟨S.𝒜.le_R _ _ (D.le_index_of_le (Nat.zero_le l)), _, comp_inclusion_mem_centredPoints S.𝒜 (D.le_index_of_le h) hπ, ?_⟩
  ext f; rfl

theorem compatible_of_mem_level {l : ℕ} {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j l)) : RespectsScalars Q := by
  obtain ⟨h1, π, hπ, rfl⟩ := hQ
  intro c f hf
  have e : (Subring.inclusion h1 f) = ⟨_, S.𝒜.k_mem (D.j l) c⟩ := Subtype.ext (Subtype.ext (by simpa using hf))
  rw [RingHom.comp_apply, e]; exact hπ.1 c

theorem norm_mul_le_one {ν : Ω} {r : ℝ≥0} {s : Ω} (hν : ‖ν‖₊ = r) (hρ : D.ρ * r ≤ 1) (hs : ‖s‖₊ ≤ D.ρ) : ‖ν * s‖ ≤ 1 := by
  have : ‖ν * s‖₊ ≤ 1 := by
    rw [nnnorm_mul, hν]
    calc r * ‖s‖₊ ≤ r * D.ρ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = D.ρ * r := mul_comm _ _
      _ ≤ 1 := hρ
  exact_mod_cast this

theorem letterMap_comp_inclusion_mem_atlasLevel (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (L+1)))
    {π : S.𝒜.R (D.j (L+1)) →+* Ω} (hπ : π ∈ S.𝒜.centredPoints Ω (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s (π.comp (Subring.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c L hL
  have h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j L) := S.𝒜.le_R _ _ (D.le_index_of_le (Nat.zero_le L))
  rw [hm h h' π hπ s hs]
  exact ⟨h', _, hT.2.1 π hπ _ fun i => D.norm_mul_le_one (hπν π hπ) hρν (hs i), rfl⟩

theorem letterMap_mem_atlasLevel_of_mem_succ (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) {Q : S.𝒜.R (D.j 0) →+* Ω}
    (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  exact D.letterMap_comp_inclusion_mem_atlasLevel c hL h hπ hs

theorem ringHomOfAlgHom_shiftMap {b : Bool} {s : Fin e → Ω} {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    ringHomOfAlgHom D.hasSameElements_base (D.thetaAction b s Q) = D.m (thetaLetterIndex n nA b) s (ringHomOfAlgHom D.hasSameElements_base Q) ∧
      ringHomOfAlgHom D.hasSameElements_base (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_atlasLevel_of_mem_succ (thetaLetterIndex n nA b) hL hQ hs
  have h2 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem ringHomOfAlgHom_automorphismMap {b : Bool} {t : Fin n} {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) :
    ringHomOfAlgHom D.hasSameElements_base (D.familyAction b t Q) = D.m (phiLetterIndex n nA b t) (fun _ => 0) (ringHomOfAlgHom D.hasSameElements_base Q) ∧
      ringHomOfAlgHom D.hasSameElements_base (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_atlasLevel_of_mem_succ (phiLetterIndex n nA b t) hL hQ (s := fun _ => 0) (fun i => by simp)
  have h2 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem ringHomOfAlgHom_axisMap {l : Fin nA} {c : Ω} {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hc : ‖c‖₊ ≤ D.ρ) :
    ringHomOfAlgHom D.hasSameElements_base (D.extraLetterAction l c Q) = D.m (letterIndex n nA l) (fun _ => c) (ringHomOfAlgHom D.hasSameElements_base Q) ∧
      ringHomOfAlgHom D.hasSameElements_base (D.extraLetterAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_atlasLevel_of_mem_succ (letterIndex n nA l) hL hQ (s := fun _ => c) (fun i => hc)
  have h2 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem level_succ_subset (l : ℕ) : D.level (l+1) ⊆ D.level l := fun Q hQ =>
  D.atlasLevel_subset_of_le (by omega) hQ

theorem letterMaps_mem_level_of_mem_level_succ : ∀ l < 6, ∀ Q ∈ D.level (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q ∈ D.level l) ∧
    (∀ b t, D.familyAction b t Q ∈ D.level l) ∧ ∀ l' c, ‖c‖₊ ≤ D.ρ → D.extraLetterAction l' c Q ∈ D.level l := by
  intro l hl Q hQ
  have hQ' : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j ((5 * l + 4) + 1)) := by
    have e : 5 * (l + 1) = (5 * l + 4) + 1 := by ring
    have := hQ; simp only [level, Set.mem_ofPred_eq, e] at this; exact this
  have hL : 5 * l + 4 < 31 := by omega
  have hm : 5 * l ≤ 5 * l + 4 := by omega
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · exact D.atlasLevel_subset_of_le hm (D.ringHomOfAlgHom_shiftMap hL hQ' hs).2
  · exact D.atlasLevel_subset_of_le hm (D.ringHomOfAlgHom_automorphismMap hL hQ').2
  · exact D.atlasLevel_subset_of_le hm (D.ringHomOfAlgHom_axisMap hL hQ' hc).2

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
