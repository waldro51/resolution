module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

section UnitMonomialRadical

section ComapSpanRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def comapSpan (R : Subalgebra k K) (J : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R J)

lemma mem_comapSpan {R : Subalgebra k K} {J : Set K} (x : R) : x ∈ comapSpan R J ↔ (x : K) ∈ spanIn R J := Iff.rfl

lemma mem_radicalIn_iff {R : Subalgebra k K} {J : Set K} {f : K} :
    f ∈ radicalIn R J ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (comapSpan R J).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, (mem_comapSpan _).2 (by simpa using hn)⟩
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by simpa [mem_comapSpan] using hn⟩

lemma spanIn_subset_radicalIn {R : Subalgebra k K} {S J : Set K} (h : S ⊆ radicalIn R J) : spanIn R S ⊆ radicalIn R J := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact mem_radicalIn_iff.2 ⟨zero_mem _, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    obtain ⟨hy1, hy2⟩ := mem_radicalIn_iff.1 hy
    exact mem_radicalIn_iff.2 ⟨add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    refine mem_radicalIn_iff.2 ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]; exact mul_mem a.2 hx1
    · have := Ideal.mul_mem_left _ a hx2
      convert this using 1
      apply Subtype.ext
      simp [Subalgebra.smul_def]

lemma spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : R') hx
    convert this using 1
    simp [Subalgebra.smul_def]

lemma radicalIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h hn⟩

lemma subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

lemma radicalIn_subset_radicalIn_of_subset {R : Subalgebra k K} {I J : Set K} (h : I ⊆ radicalIn R J) : radicalIn R I ⊆ radicalIn R J := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨_, m, hm⟩ := spanIn_subset_radicalIn h hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

lemma radicalIn_subset {R : Subalgebra k K} {S : Set K} : radicalIn R S ⊆ R := fun _ h => h.1

lemma isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

lemma hasCoeffsIn_mono {σ : Type} {S S' : Set K} (h : S ⊆ S') {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) : HasCoeffsIn S' F :=
  fun d => h (hF d)

lemma presentationsCommute_mono {R R' : Subalgebra k K} (h : R ≤ R') {p q : LocalPresentation k K} (hc : PresentationsCommute R p q) : PresentationsCommute R' p q := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, fun i => ⟨hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).1, (h1 i).2⟩, h2, h3⟩

lemma isReparametrization_mono {R R' : Subalgebra k K} (h : R ≤ R') {N N' : ℕ} {c : Fin N → MvPowerSeries (Fin N') K}
    (hc : IsReparametrization R c) : IsReparametrization R' c := by
  obtain ⟨h1, e, h2⟩ := hc
  exact ⟨fun i => ⟨hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).1, (h1 i).2⟩, e, isUnitIn_mono h h2⟩

lemma le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

lemma exists_dominates_mem_spec_iff_le (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (hR : IsLocalSubalgebra R) :
    (∃ R₀ ∈ spec A, Dominates R R₀) ↔ A ≤ R := by
  constructor
  · rintro ⟨R₀, h0, hd⟩
    exact (le_of_mem_spec hB h0).trans hd.1
  · intro h
    obtain ⟨R₀, ⟨h0, hd⟩, _⟩ := hB.centre hR h
    exact ⟨R₀, h0, hd⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end ComapSpanRadical

section PresentationFamilyLift

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_finite_affineChart_cover_of_fg (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V' : BirationalSpace k K} (hV' : IsNormalSeparatedVariety V') {A : Subalgebra k K}
    (hA : A.FG) : ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, GlobalPresentations.IsAffineChart (g b) ∧ spec (g b) ⊆ V' ∧ A ≤ g b) ∧
      ∀ R ∈ V', A ≤ R → ∃ b, R ∈ spec (g b) := by
  set U : BirationalSpace k K := {R ∈ V' | A ≤ R} with hUdef
  have hU : IsOpenIn U V' := (hV.above hV' hA).1
  obtain ⟨s, hs, hcov⟩ := hV.subcover (W := V') (fun B : {B : Subalgebra k K // GlobalPresentations.IsAffineChart B ∧ spec B ⊆ U} => spec B.1)
    hV' (fun B => ⟨B.2.2.trans hU.1, fun R hR => ⟨B.1, B.2.1, hR, subset_rfl⟩⟩)
  obtain ⟨n, f, hf⟩ := hs.fin_embedding
  refine ⟨n, fun b => (f b).1, fun b => ⟨(f b).2.1, (f b).2.2.trans hU.1, ?_⟩, ?_⟩
  · intro x hx
    show x ∈ (f b).1
    rw [hB.mem_local]
    intro R hR
    exact ((f b).2.2 hR).2 hx
  · intro R hR hAR
    obtain ⟨B, hB1, hRB, hBU⟩ := hU.2 R ⟨hR, hAR⟩
    have h1 : R ∈ ⋃ i : {B : Subalgebra k K // GlobalPresentations.IsAffineChart B ∧ spec B ⊆ U}, spec i.1 :=
      Set.mem_iUnion.2 ⟨⟨B, hB1, hBU⟩, hRB⟩
    rw [hcov] at h1
    simp only [Set.mem_iUnion] at h1
    obtain ⟨i, his, hRi⟩ := h1
    rw [← hf] at his
    obtain ⟨b, rfl⟩ := his
    exact ⟨b, hRi⟩

lemma isAdaptedToChart_of_le (hAlg : CarrierBaseChange k) (hK : PreservationProperties k) {A A' : Subalgebra k K} (p : LocalPresentation k K) (hp : p.IsAdaptedToChart A)
    (hA : GlobalPresentations.IsAffineChart A) (hA' : GlobalPresentations.IsAffineChart A') (hAA : A ≤ A') (hkeep : Preserves p.τ A') : p.IsAdaptedToChart A' := by
  have hkA := (hK.kalg hp).1
  refine hAlg A A' A.val p p (Empty.elim : Empty → K) hp hA' (fun a => hAA a.2) ?_ (fun a => a.elim) ?_ hkeep
  · refine ⟨rfl, fun a => rfl, ⟨(hK.kalg hp).2, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
    · simpa using hkA f.1 f.2 d
    · simp
  · rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hA.2.1 x
    have h1 : ∀ y ∈ A, y ∈ IntermediateField.adjoin k (Set.range A.val ∪ Set.range (Empty.elim : Empty → K)) :=
      fun y hy => IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨y, hy⟩, rfl⟩)
    exact div_mem (h1 a ha) (h1 b hb)

lemma exists_presentationFamily_lift (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hAlg : CarrierBaseChange k) (hK : PreservationProperties k)
    {V V' : BirationalSpace k K} (hVv : IsNormalSeparatedVariety V) (hV' : IsNormalSeparatedVariety V') (hover : LiesOver V' V) (m : PresentationFamily V)
    (hkeep : ∀ R ∈ V', ∀ i, m.A i ≤ R → Preserves (m.p i).τ R) :
    ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hc : ∀ i, ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, GlobalPresentations.IsAffineChart (g b) ∧ spec (g b) ⊆ V' ∧ m.A i ≤ g b) ∧
      ∀ R ∈ V', m.A i ≤ R → ∃ b, R ∈ spec (g b) := fun i => exists_finite_affineChart_cover_of_fg hB hV hV' (m.chart i).1.1
  choose n g hg hcov using hc
  have := m.fin
  have halg : ∀ (x : Σ i, Fin (n i)), (m.p x.1).IsAdaptedToChart (g x.1 x.2) := fun x => by
    refine isAdaptedToChart_of_le hAlg hK (m.p x.1) (m.chart x.1).2.2.1 (m.chart x.1).1 (hg x.1 x.2).1 (hg x.1 x.2).2.2 ?_
    intro f hf d
    refine hB.mem_local.2 fun R hR => ?_
    have hR' : R ∈ V' := (hg x.1 x.2).2.1 hR
    have hle : g x.1 x.2 ≤ R := le_of_mem_spec hB hR
    exact hkeep R hR' x.1 ((hg x.1 x.2).2.2.trans hle) f (hle hf) d
  refine ⟨{ ι := (Σ i, Fin (n i)), fin := inferInstance, A := fun x => g x.1 x.2, p := fun x => m.p x.1,
             chart := fun x => ⟨(hg x.1 x.2).1, (hg x.1 x.2).2.1, halg x, (m.chart x.1).2.2.2⟩,
             cover := ?_, compat := ?_ }, ?_, ?_⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨i, hi⟩ := m.cover R₀ hR₀
    obtain ⟨b, hb⟩ := hcov i R hR ((le_of_mem_spec hB hi).trans hd.1)
    exact ⟨⟨i, b⟩, hb⟩
  · rintro ⟨i, b⟩ ⟨l, b'⟩ R ⟨h1, h2⟩
    have hR : R ∈ V' := (hg i b).2.1 h1
    obtain ⟨R1, ⟨hR1, hd1⟩, _⟩ := hB.centre (hloc R hR) ((hg i b).2.2.trans (le_of_mem_spec hB h1))
    obtain ⟨R2, ⟨hR2, hd2⟩, _⟩ := hB.centre (hloc R hR) ((hg l b').2.2.trans (le_of_mem_spec hB h2))
    have he : R1 = R2 := hV.dom_eq hVv ((m.chart i).2.1 hR1) ((m.chart l).2.1 hR2) (hloc R hR) hd1 hd2
    subst he
    obtain ⟨hT, c, hc, hf⟩ := m.compat i l R1 ⟨hR1, hR2⟩
    exact ⟨hT, c, isReparametrization_mono hd1.1 hc, hf⟩
  · intro R hR
    ext q
    simp only [PresentationFamily.presentationsAt, Set.mem_ofPred_eq, exists_dominates_mem_spec_iff_le hB (hloc R hR)]
    constructor
    · rintro ⟨⟨i, b⟩, rfl, h⟩
      exact ⟨i, rfl, (hg i b).2.2.trans h⟩
    · rintro ⟨i, rfl, h⟩
      obtain ⟨b, hb⟩ := hcov i R hR h
      exact ⟨⟨i, b⟩, rfl, le_of_mem_spec hB hb⟩
  · rintro ⟨i, b⟩
    exact ⟨i, rfl, fun R hR => ⟨(hg i b).2.1 hR, (hg i b).2.2.trans (le_of_mem_spec hB hR)⟩⟩

lemma exists_presentationFamily_lift_of_eq_empty {V V' : BirationalSpace k K} (hV' : V' = ∅) (m : PresentationFamily V) :
    ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
  subst hV'
  exact ⟨{ ι := Empty, fin := inferInstance, A := fun x => x.elim, p := fun x => x.elim,
            chart := fun x => x.elim, cover := fun R hR => hR.elim, compat := fun x => x.elim },
    fun R hR => hR.elim, fun x => x.elim⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end PresentationFamilyLift

section UnitMonomial

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

lemma unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

lemma unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  simp only [unitMonomial, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

lemma unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  simp only [unitMonomial, Pi.smul_apply, nsmul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

lemma unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  unfold unitMonomial
  rw [Fintype.prod_eq_single i]
  · simp
  · intro l hl
    simp [hl]

lemma unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

lemma exists_sub_of_mem_closure {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x : Fin r → ℤ}
    (hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ a ∈ Q, ∃ b ∈ Q, x = a - b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R :=
  (spanIn_subset_radicalIn (subset_radicalIn h)).trans radicalIn_subset

lemma pullback_eq_spanIn_of_dominates (hI : IdealSheafProperties k) (hM : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hVv : IsNormalSeparatedVariety V) {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) : pullback F.X F.π R = spanIn R (pullback F.X F.π R₀) := by
  have hov : LiesOver V F.X := fun R' hR' => (hM.var hW).2.2.1.1 R' (hVW.1 hR')
  rw [← hI.pull_pull F.var hVv hov hR ⟨R₀, hR₀, hd⟩]
  exact hI.pull_at hVv hR₀ hR hd

lemma pullback_subset (hI : IdealSheafProperties k) (hM : ModelProperties k) (hV : VarietyProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) : pullback F.X F.π R₀ ⊆ R₀ := by
  have hWv := (hM.var hW).1
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  exact (hI.at_pt hWo (hM.var hW).2.2.2.1.1 (hVW.1 hR₀)).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end UnitMonomial

section UnitMonomialRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma unitMonomial_mem {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : LogCoordinates R₀ π₀) {a : Fin C0.r → ℤ} (ha : a ∈ C0.Q) :
    (unitMonomial C0.e a : K) ∈ R₀ := by
  by_cases h : a = 0
  · subst h
    simp [unitMonomial_zero]
  · have h1 : (unitMonomial C0.e a : K) ∈ spanIn R₀ ({f | ∃ a ∈ C0.Q, a ≠ 0 ∧ f = ((∏ i, C0.e i ^ a i : Kˣ) : K)} ∪ Set.range C0.y) :=
      Submodule.subset_span (Or.inl ⟨a, ha, h, rfl⟩)
    rw [← C0.maxl] at h1
    exact h1.1

lemma subset_radicalIn_unitMonomial {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : LogCoordinates R₀ π₀) (hπ0 : π₀ ⊆ R₀) {a : Fin C0.r → ℤ}
    (ha : a ∈ C0.Q) : π₀ ⊆ radicalIn R₀ {(unitMonomial C0.e a : K)} := by
  obtain ⟨a₀, ha₀, h2, h3⟩ := C0.bdry
  intro f hf
  have h4 : f ∈ radicalIn R₀ π₀ := subset_radicalIn hπ0 hf
  rw [h3] at h4
  refine radicalIn_subset_radicalIn_of_subset ?_ h4
  rintro _ rfl
  obtain ⟨n, hn⟩ := h2 a ha
  refine ⟨unitMonomial_mem C0 ha₀, n, ?_⟩
  change (unitMonomial C0.e a₀ : K) ^ n ∈ spanIn R₀ {(unitMonomial C0.e a : K)}
  have h5 : (unitMonomial C0.e a₀ : K) ^ n = (unitMonomial C0.e (n • a₀ - a) : K) * unitMonomial C0.e a := by
    rw [← Units.val_pow_eq_pow_val, ← unitMonomial_nsmul, ← Units.val_mul, ← unitMonomial_add, sub_add_cancel]
  rw [h5]
  exact Submodule.smul_mem (Submodule.span R₀ {(unitMonomial C0.e a : K)}) (⟨_, unitMonomial_mem C0 hn⟩ : R₀)
    (Submodule.subset_span rfl : (unitMonomial C0.e a : K) ∈ Submodule.span R₀ {(unitMonomial C0.e a : K)})

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end UnitMonomialRadical

end UnitMonomialRadical

section UnitLogJacobian

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma wordExpansion_hasUnitLogJacobian_of_isUnitIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hK : PreservationProperties k)
    (hSubm : LogSubmersiveOfLogJacobianUnit k) {j} {F : TorusVarietyWithBoundary k K j} {W V V' : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hinv : F.G.IsCoveredByGradedCharts V) (hVv : IsNormalSeparatedVariety V) (hV' : IsNormalSeparatedVariety V') (heqv : IsEquivariant c V')
    (π' : IdealSheaf k K) {m : PresentationFamily V} (hm : m ∈ c.M) {R R₀ : Subalgebra k K} (hR : R ∈ V') (hR₀ : R₀ ∈ V)
    (hd : Dominates R R₀) {q : LocalPresentation k K} (hq : q ∈ m.presentationsAt R) (hU : IsUnitIn R q.T)
    (h1 : π' R ⊆ radicalIn R (pullback F.X F.π R)) (h2 : ∃ f ∈ π' R, f ≠ 0) (h3 : IsLogRegular (pullback F.X F.π) R)
    (h4 : pullback F.X F.π R ⊆ radicalIn R (π' R)) : IsLogSubmersive π' R (wordExpansion [c.tor, q]) := by
  set π := pullback F.X F.π with hπdef
  have hRpt : IsPoint R := by obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR; exact ⟨A, hA, hRA⟩
  have hRloc : IsLocalSubalgebra R := (hB.pt hRpt).1
  have hq0 : q ∈ m.presentationsAt R₀ := by rw [← hCh.at_dom m hVv hR₀ hRloc hd]; exact hq
  have hTA : q.T ∈ R₀ := by
    obtain ⟨i, rfl, R₁, hR₁, hd1⟩ := hq0
    exact hd1.1 (le_of_mem_spec hB hR₁ ((m.chart i).2.2.1.1))
  have hU0 : IsUnitIn R₀ q.T := by
    by_contra h
    exact (hd.2 ⟨hTA, h⟩).2 hU
  obtain ⟨c0, a, hdet⟩ := c.unit m hm R₀ hR₀ q hq0 hU0
  obtain ⟨C1⟩ := h3
  have hradeq : radicalIn R (π' R) = radicalIn R (π R) := Set.Subset.antisymm (radicalIn_subset_radicalIn_of_subset h1) (radicalIn_subset_radicalIn_of_subset h4)
  have hbd : ∃ a₀ ∈ C1.Q, (∀ a ∈ C1.Q, ∃ n : ℕ, n • a₀ - a ∈ C1.Q) ∧
      radicalIn R (π' R) = radicalIn R {((∏ i, C1.e i ^ a₀ i : Kˣ) : K)} := by
    obtain ⟨a₀, g1, g2, g3⟩ := C1.bdry
    exact ⟨a₀, g1, g2, hradeq.trans g3⟩
  have hgood' : IsLogRegular π' R := ⟨{ C1 with bdry := hbd }⟩
  have hkt : Preserves c.tor.τ R := heqv R hR c.tor (Or.inl rfl)
  have hkq : Preserves q.τ R := heqv R hR q (Or.inr ⟨m, hm, hq⟩)
  obtain ⟨τ, hτ, hτm⟩ := hSA.word_hom [c.tor, q]
  have hτf : (τ : K → MvPowerSeries (wordExpansion [c.tor, q]).σ K) = (wordExpansion [c.tor, q]).τ := funext hτ
  have hkτ : Preserves τ R := by
    rw [hτf]
    refine hSA.word_keeps _ (zero_mem R) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hkt
    · exact hkq
  have hπ0 : π R₀ ⊆ R₀ := pullback_subset hI hM hV hW hVW hR₀
  have hπR : π R = spanIn R (π R₀) := pullback_eq_spanIn_of_dominates hI hM hW hVW hVv hR₀ hRloc hd
  have hπsub : π R ⊆ R := by rw [hπR]; exact spanIn_subset (hπ0.trans hd.1)
  have hkrad : ∀ p, IsMember c R p → Preserves p.τ R → Preserves p.τ (radicalIn R (π R)) := fun p hp hkp =>
    hK.krad p.τ hkp hπsub (hCh.mono_eqv c hW hVW hinv R hRpt ⟨R₀, hR₀, hd⟩ p hp hkp).1
  have hkτr : Preserves τ (radicalIn R (π R)) := by
    rw [hτf]
    refine hSA.word_keeps _ ⟨zero_mem R, 1, by rw [pow_one]; exact zero_mem (Submodule.span R (π R))⟩ ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hkrad _ (Or.inl rfl) hkt
    · exact hkrad _ (Or.inr ⟨m, hm, hq⟩) hkq
  have hcoef : ∀ f ∈ π' R, HasCoeffsIn (radicalIn R (π' R)) (τ f) := by
    intro f hf
    rw [hradeq]
    exact hkτr f (h1 hf)
  have hmono : ∀ b ∈ c0.Q, (unitMonomial c0.e b : K) ∈ monomials π' R := by
    intro b hb
    refine ⟨hd.1 (unitMonomial_mem c0 hb), Units.ne_zero _, ?_⟩
    refine h1.trans (radicalIn_subset_radicalIn_of_subset ?_)
    rw [hπR]
    refine spanIn_subset_radicalIn ?_
    exact (subset_radicalIn_unitMonomial c0 hπ0 hb).trans (radicalIn_subset_of_le hd.1)
  have hy : ∀ i, c0.y i ∈ R := fun i => by
    have h5 : c0.y i ∈ spanIn R₀ ({f | ∃ a ∈ c0.Q, a ≠ 0 ∧ f = ((∏ i, c0.e i ^ a i : Kˣ) : K)} ∪ Set.range c0.y) :=
      Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    rw [← c0.maxl] at h5
    exact hd.1 h5.1
  have hWm : ∀ i, c0.W i ∈ R := fun i => by
    have h5 := Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift c0.dim.1 c0.res i
    rw [MvPolynomial.aeval_X] at h5
    exact hd.1 h5.1
  have he : ∀ i, ∃ m ∈ monomials π' R, ∃ m' ∈ monomials π' R, (c0.e i : K) = m / m' := by
    intro i
    have hs : (Pi.single i 1 : Fin c0.r → ℤ) ∈ AddSubgroup.closure (c0.Q : Set (Fin c0.r → ℤ)) := by
      rw [c0.gen]; trivial
    obtain ⟨b, hb, b', hb', hbb⟩ := exists_sub_of_mem_closure hs
    refine ⟨_, hmono b hb, _, hmono b' hb', ?_⟩
    rw [← unitMonomial_single c0.e i, hbb, unitMonomial_sub, Units.val_div_eq_div_val]
  let ε : (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let x : (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) → K := Sum.elim (fun i => (c0.e i : K)) (Sum.elim c0.y c0.W)
  have hx : ∀ i, if ε i then ∃ m ∈ monomials π' R, ∃ m' ∈ monomials π' R, x i = m / m' else x i ∈ R := by
    rintro (i | i | i)
    · simpa [ε, x] using he i
    · simpa [ε, x] using hy i
    · simpa [ε, x] using hWm i
  have htr : HasPDegree (ringExpChar K) K (Fintype.card (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d)) := by
    simpa [Fintype.card_sum, add_assoc] using c0.dim
  have hmat : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i))) =
      Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
        (Sum.elim (fun i => C ((c0.e i : K)⁻¹) * (wordExpansion [c.tor, q]).τ (c0.e i))
          (Sum.elim (fun i => (wordExpansion [c.tor, q]).τ (c0.y i)) (fun i => (wordExpansion [c.tor, q]).τ (c0.W i))) i) := by
    ext i l
    rcases i with i | i | i <;> simp [ε, x, hτ]
  refine hSubm π' R (wordExpansion [c.tor, q]) τ x ε a hRpt hgood' (h1.trans radicalIn_subset) h2 hτ hτm hkτ hcoef htr hx ?_
  rw [hmat]
  exact isUnitIn_mono hd.1 hdet

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant

end UnitLogJacobian

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace ChainLiftsToEquivariant
lemma forall₂_pmap_of_forall {α β : Type*} {P : α → Prop} {Rel : α → β → Prop} (f : ∀ a, P a → β) :
    ∀ (l : List α) (H : ∀ a ∈ l, P a), (∀ a (h : P a), a ∈ l → Rel a (f a h)) → List.Forall₂ Rel l (l.pmap f H)
  | [], _, _ => List.Forall₂.nil
  | a :: l, _, h => List.Forall₂.cons (h a _ List.mem_cons_self)
      (forall₂_pmap_of_forall f l _ fun b hb hbl => h b hb (List.mem_cons_of_mem _ hbl))
end ChainLiftsToEquivariant

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

private theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, by simp [ha], h⟩

private theorem pairwise_of_forall₂_of_pairwise {α β : Type*} {P : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ P l l') (hS : l.Pairwise S)
    (hT : ∀ a b a' b', P a a' → P b b' → S a b → S' a' b') : l'.Pairwise S' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab hrest ih =>
    rw [List.pairwise_cons] at hS ⊢
    refine ⟨fun b' hb' => ?_, ih hS.2⟩
    obtain ⟨b, hb, hbb⟩ := exists_mem_of_forall₂_of_mem_right hrest hb'
    exact hT _ _ _ _ hab hbb (hS.1 b hb)

theorem chainLiftsToEquivariant_of_chainProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k)
    (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hSubm : LogSubmersiveOfLogJacobianUnit k) : ChainLiftsToEquivariant k := by
  intro K _ _ j F V W F' V' c hW hVW hinv _hV'o hV'v hover heqv hG hyp
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt (hV'v ⟨R, hR⟩) hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hVvar : ∀ R ∈ V', IsNormalSeparatedVariety V := fun R hR => by
    obtain ⟨R₀, hR₀, _⟩ := hover R hR
    exact hV.openVar K V W (hM.var hW).1 hVW ⟨R₀, hR₀⟩
  have hex : ∀ m ∈ c.M, ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R ∈ spec (m'.A i), (m'.p i).T ∈ monomials (pullback F'.X F'.π) R := by
    intro m hm
    have hfam : ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
        ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
      rcases Set.eq_empty_or_nonempty V' with h0 | ⟨R, hR⟩
      · exact exists_presentationFamily_lift_of_eq_empty h0 m
      · refine exists_presentationFamily_lift hB hV hAlg hK (hVvar R hR) (hV'v ⟨R, hR⟩) hover m ?_
        intro R hR i hle
        exact heqv R hR (m.p i) (Or.inr ⟨m, hm, i, rfl, (exists_dominates_mem_spec_iff_le hB (hloc R hR)).2 hle⟩)
    obtain ⟨m', hAt, hp⟩ := hfam
    refine ⟨m', hAt, fun i => ?_⟩
    obtain ⟨l, hpl, hspec⟩ := hp i
    rw [hpl]
    rcases c.rad m hm l with h | h
    · exact Or.inl h
    · right
      intro R hR
      obtain ⟨hRV', hle⟩ := hspec R hR
      obtain ⟨R₀, ⟨hR₀, hd⟩, _⟩ := hB.centre (hloc R hRV') hle
      have hR₀V : R₀ ∈ V := (m.chart l).2.1 hR₀
      obtain ⟨hTR0, hTne, hTrad⟩ := h R₀ hR₀
      have hq : m.p l ∈ m.presentationsAt R := ⟨l, rfl, R₀, hR₀, hd⟩
      obtain ⟨-, h1, -, -⟩ := hyp R hRV' m hm (m.p l) hq
      refine ⟨hd.1 hTR0, hTne, h1.trans (radicalIn_subset_radicalIn_of_subset ?_)⟩
      rw [pullback_eq_spanIn_of_dominates hI hM hW hVW (hVvar R hRV') hR₀V (hloc R hRV') hd]
      exact spanIn_subset_radicalIn (hTrad.trans (radicalIn_subset_of_le hd.1))
  let f : ∀ m, m ∈ c.M → PresentationFamily V' := fun m hm => Classical.choose (hex m hm)
  have hf : ∀ m (hm : m ∈ c.M), (∀ R ∈ V', (f m hm).presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ((f m hm).p i).T = 0 ∨ ∀ R ∈ spec ((f m hm).A i), ((f m hm).p i).T ∈ monomials (pullback F'.X F'.π) R :=
    fun m hm => Classical.choose_spec (hex m hm)
  have hmem : ∀ m' ∈ c.M.pmap f (fun _ h => h), ∃ m ∈ c.M, ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R := by
    intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact ⟨m, hm, (hf m hm).1⟩
  have hdown : ∀ m ∈ c.M, ∀ R ∈ V', ∀ R₀ ∈ V, Dominates R R₀ → ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt R₀ := by
    intro m _ R hR R₀ hR₀ hd q hq
    rw [← hCh.at_dom m (hVvar R hR) hR₀ (hloc R hR) hd]
    exact hq
  have hdown' : ∀ m : PresentationFamily V, ∀ R ∈ V', ∀ R₀ ∈ V, Dominates R R₀ → ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt R₀ := by
    intro m R hR R₀ hR₀ hd q hq
    rw [← hCh.at_dom m (hVvar R hR) hR₀ (hloc R hR) hd]
    exact hq
  have hF : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) c.M
      (c.M.pmap f (fun _ h => h)) := forall₂_pmap_of_forall f c.M _ fun m hm _ => (hf m hm).1
  refine ⟨{ tor := c.tor, isTor := by rw [hG]; exact c.isTor, M := c.M.pmap f (fun _ h => h),
            πst := ?_, rad := ?_, commT := ?_, blk := c.blk, blk_le := by simpa using c.blk_le,
            comm := ?_, commB := ?_, abs := ?_, unit := ?_, rat := ?_ }, rfl, ?_⟩
  · intro m' hm' R hR p hp
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hp
    exact (hyp R hR m hm p hp).1
  · intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact (hf m hm).2
  · intro m' hm' R hR q hq
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact presentationsCommute_mono hd.1 (c.commT m hm R₀ hR₀ q (hdown m hm R hR R₀ hR₀ hd q hq))
  · exact pairwise_of_forall₂_of_pairwise (List.forall₂_drop c.blk hF) c.comm (fun m1 m2 m1' m2' h1 h2 hc => by
      intro R hR p hp q hq
      rw [h1 R hR] at hp
      rw [h2 R hR] at hq
      obtain ⟨R₀, hR₀, hd⟩ := hover R hR
      exact presentationsCommute_mono hd.1 (hc R₀ hR₀ p (hdown' m1 R hR R₀ hR₀ hd p hp) q (hdown' m2 R hR R₀ hR₀ hd q hq)))
  · intro m1' hm1' m2' hm2' R hR p hp q hq
    obtain ⟨m1, hm1, h1⟩ := exists_mem_of_forall₂_of_mem_right (List.forall₂_take c.blk hF) hm1'
    obtain ⟨m2, hm2, h2⟩ := exists_mem_of_forall₂_of_mem_right (List.forall₂_drop c.blk hF) hm2'
    rw [h1 R hR] at hp
    rw [h2 R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact presentationsCommute_mono hd.1 (c.commB m1 hm1 m2 hm2 R₀ hR₀ p (hdown' m1 R hR R₀ hR₀ hd p hp) q
      (hdown' m2 R hR R₀ hR₀ hd q hq))
  · intro hb R hR l' hl'
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    have key : ∀ (A : List (PresentationFamily V)) (B : List (PresentationFamily V')) (L : List (LocalPresentation k K)),
        List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) A B →
        List.Forall₂ (fun (m' : PresentationFamily V') p => p ∈ m'.presentationsAt R) B L →
        List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R₀) A L := by
      intro A B L hAB hBL
      induction hAB generalizing L with
      | nil => cases hBL; exact List.Forall₂.nil
      | cons hab _ ih =>
        cases hBL with
        | cons hbp hrest =>
          refine List.Forall₂.cons ?_ (ih _ hrest)
          rw [hab R hR] at hbp
          exact hdown' _ R hR R₀ hR₀ hd _ hbp
    exact c.abs hb R₀ hR₀ l' (key _ _ _ (List.forall₂_take c.blk hF) hl')
  · intro m' hm' R hR q hq hU
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨-, h1, h2, h34⟩ := hyp R hR m hm q hq
    obtain ⟨h3, h4, -⟩ := h34 hU
    exact wordExpansion_hasUnitLogJacobian_of_isUnitIn hB hV hI hM hCh hSA hK hSubm c hW hVW hinv (hVvar R hR) (hV'v ⟨R, hR⟩) heqv _ hm hR hR₀ hd hq hU
      h1 h2 h3 h4
  · intro m' hm' R hR q hq hU
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨-, -, -, h34⟩ := hyp R hR m hm q hq
    obtain ⟨-, h4, h5⟩ := h34 hU
    have hq₀ := hdown m hm R hR R₀ hR₀ hd q hq
    have hU₀ : IsUnitIn R₀ q.T := by
      have hT : q.T ∈ R₀ := (hCh.mapsCoeffsInto_of_isMember c (hVvar R hR) hinv hR₀ (Or.inr ⟨m, hm, hq₀⟩)).2.1
      by_contra hn
      exact (hd.2 ⟨hT, hn⟩).2 hU
    exact RationalScaling.isRationalAt_of_isMonomialLocalizationOver q.τ q.id0 hd.1 (c.rat m hm R₀ hR₀ q hq₀ hU₀) (h5 R₀ hR₀ hd)
      fun x hx => ⟨hx.1, hx.2.1, h4.trans (radicalIn_subset_radicalIn_of_subset hx.2.2)⟩
  · exact forall₂_pmap_of_forall f c.M _ fun m hm _ => (hf m hm).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
