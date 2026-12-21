module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogChartData
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogBlowupPoints

@[expose] public section

section RelativeRadical

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

section
variable {R : Subalgebra k K}

theorem mem_radicalIn_singleton_iff {f x : K} : f ∈ radicalIn R {x} ↔ f ∈ R ∧ ∃ n : ℕ, ∃ r ∈ R, f ^ n = r * x := by
  constructor
  · rintro ⟨hf, n, hn⟩
    obtain ⟨r, hr, e⟩ := (mem_spanIn_singleton (R := R)).1 hn
    exact ⟨hf, n, r, hr, e⟩
  · rintro ⟨hf, n, r, hr, e⟩
    exact ⟨hf, n, (mem_spanIn_singleton (R := R)).2 ⟨r, hr, e⟩⟩

theorem mem_radicalIn_singleton_mul {f x x' : K} (h : f ∈ radicalIn R {x}) (h' : f ∈ radicalIn R {x'}) : f ∈ radicalIn R {x * x'} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radicalIn_singleton_iff.1 h
  obtain ⟨-, n', r', hr', e'⟩ := mem_radicalIn_singleton_iff.1 h'
  exact mem_radicalIn_singleton_iff.2 ⟨hf, n + n', r * r', R.mul_mem hr hr', by rw [pow_add, e, e']; ring⟩

theorem mem_radicalIn_singleton_of_eq_mul {f x z x' : K} (h : f ∈ radicalIn R {x}) (hz : z ∈ R) (hx : x = z * x') : f ∈ radicalIn R {x'} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radicalIn_singleton_iff.1 h
  exact mem_radicalIn_singleton_iff.2 ⟨hf, n, r * z, R.mul_mem hr hz, by rw [e, hx]; ring⟩

theorem mem_radicalIn_of_mem_radicalIn_pow {f x : K} {n : ℕ} (hn : 0 < n) (h : f ∈ radicalIn R {x ^ n}) (hx : x ∈ R) : f ∈ radicalIn R {x} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact mem_radicalIn_singleton_of_eq_mul h (R.pow_mem hx m) (pow_succ x m)

theorem mem_radicalIn_of_le {R' : Subalgebra k K} (hRR' : R ≤ R') {f x : K} (h : f ∈ radicalIn R {x}) : f ∈ radicalIn R' {x} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radicalIn_singleton_iff.1 h
  exact mem_radicalIn_singleton_iff.2 ⟨hRR' hf, n, r, hRR' hr, e⟩

theorem mem_radicalIn_trans {f x z : K} (h : f ∈ radicalIn R {x}) (h' : x ∈ radicalIn R {z}) : f ∈ radicalIn R {z} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radicalIn_singleton_iff.1 h
  obtain ⟨-, n', r', hr', e'⟩ := mem_radicalIn_singleton_iff.1 h'
  exact mem_radicalIn_singleton_iff.2 ⟨hf, n * n', r ^ n' * r', R.mul_mem (R.pow_mem hr n') hr',
    by rw [pow_mul, e, mul_pow, e']; ring⟩

theorem mem_radicalIn_one {f : K} (hf : f ∈ R) : f ∈ radicalIn R {1} :=
  mem_radicalIn_singleton_iff.2 ⟨hf, 1, f, hf, by ring⟩
end

theorem isLocalizationOf_of_le {A B R : Subalgebra k K} (h : IsLocalizationOf A R) (h1 : A ≤ B) (h2 : B ≤ R) : IsLocalizationOf B R :=
  ⟨h2, fun x hx => by
    obtain ⟨a, ha, b, hb, u, e⟩ := h.2 x hx
    exact ⟨a, h1 ha, b, h1 hb, u, e⟩⟩

theorem mem_of_pow_mem {R : Subalgebra k K} (hN : IsNormal R) {x : K} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ R) :
    x ∈ R := by
  apply hN
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, h⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end RelativeRadical

section LaurentMonomialUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isUnitIn_div_laurentMonomial (L : CommutativeAlgebraHypotheses k) {π : IdealSheaf k K} {A3 y' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ spec A3) :
    ∀ m ∈ monomials π y', ∃ q ∈ Q, IsUnitIn y' (m / laurentMonomial e q) := by
  have hy'pt : IsPoint y' := ⟨A3, hLC.1, hy'⟩
  obtain ⟨C', φ, -, hCQ, -, hφu, -⟩ := L.chartGood K π A3 r c d e Q yy W a₀ hLC y' hy'
  intro m hm
  obtain ⟨b, hb, hbu⟩ := L.monoForm K π y' hy'pt C' m hm
  rw [hCQ] at hb
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 hb
  refine ⟨q, hq, ?_⟩
  have h1 := hφu q
  have key : m / laurentMonomial e q = (m / laurentMonomial C'.e (φ q)) * (laurentMonomial e q / laurentMonomial C'.e (φ q))⁻¹ := by
    have := laurentMonomial_ne_zero e q
    have := laurentMonomial_ne_zero C'.e (φ q)
    field_simp
  rw [key]
  exact LogBlowupPoints.isUnitIn_mul hbu (LogBlowupPoints.isUnitIn_inv h1)

theorem laurentMonomial_mem_and_mem_radicalIn {π : IdealSheaf k K} {A3 y' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hB : SubalgebraSpecProperties k) (hLC : IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ spec A3) (hπy' : π y' ⊆ y') :
    ∀ q ∈ Q, laurentMonomial e q ∈ A3 ∧ ∀ f ∈ π y', f ∈ radicalIn y' {laurentMonomial e q} := by
  obtain ⟨-, -, -, -, ⟨-, hPA, -⟩, -, ha₀, hord, hrad⟩ := hLC
  have hA3 : A3 ≤ y' := le_of_mem_spec hB hy'
  have hmem : ∀ q ∈ Q, laurentMonomial e q ∈ A3 := fun q hq => hPA (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  intro q hq
  refine ⟨hmem q hq, fun f hf => ?_⟩
  have h1 : f ∈ radicalIn y' (π y') := ⟨hπy' hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad y' hy'] at h1
  obtain ⟨n, hn⟩ := hord q hq
  refine mem_radicalIn_trans h1 (mem_radicalIn_singleton_iff.2 ⟨hA3 (hmem _ ha₀), n, laurentMonomial e (n • a₀ - q), hA3 (hmem _ hn), ?_⟩)
  rw [← laurentMonomial_nsmul, ← laurentMonomial_add, sub_add_cancel]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end LaurentMonomialUnits

section LaurentMonomialLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isLocalizationOf_adjoin_laurentMonomials (L : CommutativeAlgebraHypotheses k) {π : IdealSheaf k K} {A3 y' R' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ spec A3) (hπy' : π y' ⊆ y') (hLogBlowupPoint : IsLogBlowupPoint π y' R') :
    ∃ Q'' : AddSubmonoid (Fin r → ℤ), Q ≤ Q'' ∧
      IsLocalizationOf (Algebra.adjoin k ((A3 : Set K) ∪ {f | ∃ q ∈ Q'', f = laurentMonomial e q})) R' ∧
      ∀ q ∈ Q'', laurentMonomial e q ∈ R' ∧ ∀ f ∈ π y', f ∈ radicalIn R' {laurentMonomial e q} := by
  classical
  have hB := L.base
  have hA3y' : A3 ≤ y' := le_of_mem_spec hB hy'
  obtain ⟨hdom, E, hEf, hE, hR'⟩ := hLogBlowupPoint
  have hform := exists_isUnitIn_div_laurentMonomial L hLC hy'
  have hE' : ∀ x ∈ E, ∃ q ∈ Q, ∃ q' ∈ Q, ∃ w, IsUnitIn y' w ∧ x = w * laurentMonomial e (q - q') := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hE x hx
    obtain ⟨q, hq, hqu⟩ := hform a ha
    obtain ⟨q', hq', hq'u⟩ := hform b hb
    refine ⟨q, hq, q', hq', (a / laurentMonomial e q) / (b / laurentMonomial e q'), ?_, ?_⟩
    · rw [div_eq_mul_inv]; exact LogBlowupPoints.isUnitIn_mul hqu (LogBlowupPoints.isUnitIn_inv hq'u)
    · have := laurentMonomial_ne_zero e q; have := laurentMonomial_ne_zero e q'; have := hb.2.1
      rw [laurentMonomial_sub]; field_simp
  choose! qa hqa qb hqb w hw hxw using hE'
  let qd : K → Fin r → ℤ := fun x => qa x - qb x
  let E' : Set K := (fun x => laurentMonomial e (qd x)) '' E
  have hadj : Algebra.adjoin k ((y' : Set K) ∪ E) = Algebra.adjoin k ((y' : Set K) ∪ E') := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [hxw x hx]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hw x hx).1))
          (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨x0, hx0, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · have h := hxw x0 hx0
        have hw0 := (hw x0 hx0).2.1
        have : laurentMonomial e (qd x0) = (w x0)⁻¹ * x0 := by
          rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hw0]; exact h
        show laurentMonomial e (qd x0) ∈ _
        rw [this]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hw x0 hx0).2.2))
          (Algebra.subset_adjoin (Or.inr hx0))
  let Ex : Set (Fin r → ℤ) := qd '' E
  let Q'' : AddSubmonoid (Fin r → ℤ) := saturation (Q ⊔ AddSubmonoid.closure Ex)
  have hQQ'' : Q ≤ Q'' := le_sup_left.trans (le_saturation _)
  have hExQ'' : ∀ x ∈ E, qd x ∈ Q'' := fun x hx =>
    le_saturation _ (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨x, hx, rfl⟩))
  have hfg : Q''.FG := saturation_fg _ (AddSubmonoid.FG.sup hLC.2.1
    ((AddSubmonoid.fg_iff _).2 ⟨Ex, rfl, hEf.image _⟩))
  obtain ⟨hN, -⟩ := L.chartSat K π (fun _ => {laurentMonomial e a₀}) A3 r c d e Q Q'' yy W a₀ hLC hQQ'' hfg
    (mem_saturation_of_nsmul_mem _) (fun _ _ => rfl)
  have h1 : IsLocalizationOf A3 y' := (hB.spec_iff.1 hy').2
  have h3 := LogBlowupPoints.isLocalizationOf_normalization hB L.icl (LogBlowupPoints.isLocalizationOf_adjoin h1 E')
  have h4 : IsLocalizationOf (normalization (Algebra.adjoin k ((y' : Set K) ∪ E))) R' := (hB.spec_iff.1 hR').2
  have hR'N : IsNormal R' := LogBlowupPoints.isNormal_of_isLocalizationOf hB L.icl h4 (LogBlowupPoints.isNormal_normalization hB _)
  rw [hadj] at h4
  have h5 := LogBlowupPoints.isLocalizationOf_trans h3 h4
  set D'' := Algebra.adjoin k ((A3 : Set K) ∪ {f | ∃ q ∈ Q'', f = laurentMonomial e q}) with hD''
  have hle1 : normalization (Algebra.adjoin k ((A3 : Set K) ∪ E')) ≤ D'' := by
    refine LogBlowupPoints.normalization_le hB (Algebra.adjoin_le ?_) hN
    rintro x (hx | ⟨x0, hx0, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact Algebra.subset_adjoin (Or.inr ⟨qd x0, hExQ'' x0 hx0, rfl⟩)
  have hA3R' : A3 ≤ R' := hA3y'.trans hdom.1
  have hE'R' : ∀ x ∈ E, laurentMonomial e (qd x) ∈ R' := fun x hx =>
    h4.1 (LogBlowupPoints.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hch := laurentMonomial_mem_and_mem_radicalIn hB hLC hy' hπy'
  have hsup : ∀ p ∈ Q ⊔ AddSubmonoid.closure Ex, laurentMonomial e p ∈ R' ∧ ∀ f ∈ π y', f ∈ radicalIn R' {laurentMonomial e p} := by
    have hQp : ∀ p ∈ Q, laurentMonomial e p ∈ R' ∧ ∀ f ∈ π y', f ∈ radicalIn R' {laurentMonomial e p} := fun p hp =>
      ⟨hA3R' (hch p hp).1, fun f hf => mem_radicalIn_of_le hdom.1 ((hch p hp).2 f hf)⟩
    have hcl : ∀ p ∈ AddSubmonoid.closure Ex, laurentMonomial e p ∈ R' ∧ ∀ f ∈ π y', f ∈ radicalIn R' {laurentMonomial e p} := by
      intro p hp
      induction hp using AddSubmonoid.closure_induction with
      | mem p hp =>
        obtain ⟨x, hx, rfl⟩ := hp
        refine ⟨hE'R' x hx, fun f hf => ?_⟩
        refine mem_radicalIn_singleton_of_eq_mul ((hQp _ (hqa x hx)).2 f hf) (hQp _ (hqb x hx)).1 ?_
        rw [show qa x = qb x + qd x by simp [qd], laurentMonomial_add]
      | zero => rw [laurentMonomial_zero]; exact ⟨R'.one_mem, fun f hf => mem_radicalIn_one (hdom.1 (hπy' hf))⟩
      | add p p' _ _ hp hp' =>
        rw [laurentMonomial_add]; exact ⟨R'.mul_mem hp.1 hp'.1, fun f hf => mem_radicalIn_singleton_mul (hp.2 f hf) (hp'.2 f hf)⟩
    intro p hp
    obtain ⟨p1, hp1, p2, hp2, rfl⟩ := AddSubmonoid.mem_sup.1 hp
    rw [laurentMonomial_add]
    exact ⟨R'.mul_mem (hQp p1 hp1).1 (hcl p2 hp2).1,
      fun f hf => mem_radicalIn_singleton_mul ((hQp p1 hp1).2 f hf) ((hcl p2 hp2).2 f hf)⟩
  have hQ''R : ∀ q ∈ Q'', laurentMonomial e q ∈ R' ∧ ∀ f ∈ π y', f ∈ radicalIn R' {laurentMonomial e q} := by
    intro q hq
    obtain ⟨n, hn, hnq⟩ := mem_saturation.1 hq
    have h := hsup _ hnq
    rw [laurentMonomial_nsmul] at h
    have hm : laurentMonomial e q ∈ R' := mem_of_pow_mem hR'N hn h.1
    exact ⟨hm, fun f hf => mem_radicalIn_of_mem_radicalIn_pow hn (h.2 f hf) hm⟩
  have hD''R : D'' ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact hA3R' hx
    · exact (hQ''R q hq).1
  exact ⟨Q'', hQQ'', isLocalizationOf_of_le h5 hle1 hD''R, hQ''R⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end LaurentMonomialLocalization

section LogBlowupPointRestriction

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  cases w; cases w'
  simp only at h1 h2 h1' h2'
  have hR := h1.trans h1'.symm
  have hv := funext fun f => (h2 f).trans (h2' f).symm
  subst hR; subst hv; rfl

theorem isLogBlowupPoint_congr {K : Type u} [Field K] [Algebra k K] {π π' : IdealSheaf k K} {y R : Subalgebra k K}
    (h : π y = π' y) (hLogBlowupPoint : IsLogBlowupPoint π y R) : IsLogBlowupPoint π' y R := by
  obtain ⟨hd, E, hf, hE, hs⟩ := hLogBlowupPoint
  exact ⟨hd, E, hf, by simpa only [monomials, h] using hE, hs⟩

theorem mul_mem_radicalIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x m r : K}
    (h : x ∈ radicalIn R {m}) (hr : r ∈ R) : r * x ∈ radicalIn R {m} := by
  obtain ⟨hx, n, s, hs, e⟩ := mem_radicalIn_singleton_iff.1 h
  exact mem_radicalIn_singleton_iff.2 ⟨R.mul_mem hr hx, n, r ^ n * s, R.mul_mem (R.pow_mem hr n) hs,
    by rw [mul_pow, e]; ring⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end LogBlowupPointRestriction

section CubeBlowupTorusLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusLocalization_of_cubeBlowupLiesOver (L : CommutativeAlgebraHypotheses k) (h : CubeProperties k) (hCubeBlowupLiesOver : BallFamilies.CubeBlowupLiesOver k) : TorusLocalization k := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  classical
  have hB := L.base
  obtain ⟨y, hCy, hgood⟩ := hg
  have hdom : Dominates y' (y.map i) := by
    obtain ⟨-, -, -, -, -, -, hpts, -⟩ := h A B i Unit (fun _ => μ) (fun _ => N) hc
    obtain ⟨w₀, -, hr₀, -, -, hdm⟩ := hpts u hu
    rw [eq_of_isRestriction hr₀ hw] at hdm
    exact hdm s hs y y' hCy hy'
  have hQV : IsCubeVariables i (fun _ : Unit => μ) (fun _ => N) := ⟨hc.pos, hc.indep, hc.gen⟩
  have hy'mem : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N)) (pullbackIdeal i A.F.X s) := by
    rw [← hc.X_eq]; exact hy'.1
  obtain ⟨y₀, hy₀, hdom₀, huniq, ⟨g, hgy, hg0, hπy, hspec⟩, hpull⟩ :=
    hCubeBlowupLiesOver i Unit (fun _ => μ) (fun _ => N) A.F hQV A.pp s hs y' hy'mem
  have hyy := huniq y hCy.1 hdom
  subst hyy
  let v : Fin 1 → B.K := fun _ => μ
  let Nf : Fin 1 → ℕ := fun _ => N
  have hv : AlgebraicIndependent i.fieldRange v :=
    hc.indep.comp (fun _ => ()) (fun a b _ => Subsingleton.elim a b)
  have hrange : Set.range v = Set.range (fun _ : Unit => μ) := by simp [v]
  have hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ := by rw [hrange]; exact hc.gen
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  have hspec' : y' ∈ spec (cubeChartOfGenerator i y g v Nf) := by
    have : cubeChartOfGenerator i y g v Nf = cubeChartOfGenerator i y g (fun _ : Unit => μ) (fun _ => N) := by
      simp only [cubeChartOfGenerator, v, Nf, Set.range_const]
    rw [this]; exact hspec
  have hRpt : IsPoint y := LogBlowupPoints.isPoint_of_mem_normalizedBlowup L A.F.var hs.1 hCy.1
  obtain ⟨ch⟩ := nonempty_logChartData hB L.goodChart L.chartSat L.monoForm i v Nf hv hgen hv0 y (pullback A.F.X A.F.π) g hRpt
    hgy hg0 hπy hgood y' hspec' hdom
  let π₂ : IdealSheaf k B.K := fun S => spanIn S {i g}
  have hBπ : B.boundaryIdeal y' = π₂ y' := by
    have h1 : pullback B.F.X B.F.π y' = pullback B.F.X (pullbackIdeal i A.F.X A.F.π) y' := by
      unfold pullback
      congr 1
      ext f
      constructor
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [← hc.π_eq R hR]; exact hf⟩
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [hc.π_eq R hR]; exact hf⟩
    show pullback B.F.X B.F.π y' = _
    rw [h1, hc.X_eq, hpull A.F.π, hπy]
    show (Submodule.span y' (i '' spanIn y {g}) : Set B.K) = Submodule.span y' {i g}
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton (R := y)).1 hx
      rw [map_mul]
      exact (mem_spanIn_singleton (R := y')).2 ⟨i r, hdom.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨g, (mem_spanIn_singleton (R := y)).2 ⟨1, y.one_mem, by ring⟩, rfl⟩
  have higy' : i g ∈ y' := hdom.1 (Subalgebra.mem_map.2 ⟨g, hgy, rfl⟩)
  have hπy' : π₂ y' ⊆ y' := spanIn_subset y' (Set.singleton_subset_iff.2 higy')
  obtain ⟨Q'', hQQ'', hLoc, hQ''R⟩ := exists_isLocalizationOf_adjoin_laurentMonomials L ch.hLC ch.hy' hπy' (isLogBlowupPoint_congr hBπ hLogBlowupPoint)
  obtain ⟨hdR', E, -, -, hsp⟩ := hLogBlowupPoint
  have hR'loc : BirationalSubalgebras.IsLocalSubalgebra R' := (hB.spec_iff.1 hsp).1
  have hsub : B.boundaryIdeal R' ⊆ spanIn R' {i g} := by
    show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
      ((Submodule.span R' {i g} : Submodule R' B.K) : Set B.K)
    apply SetLike.coe_subset_coe.2
    rw [Submodule.span_le]
    rintro f ⟨R, hR, hdR, hfR⟩
    obtain ⟨R0, hR0, j, -, -, A', -, -, hd0⟩ := hy'.1
    have hRR0 : R = R0 := L.var.dom_eq B.F.var hR hR0 hR'loc hdR (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints.dominates_trans hdR' hd0)
    subst hRR0
    have hf' : f ∈ B.boundaryIdeal y' := Submodule.subset_span ⟨R, hR, hd0, hfR⟩
    rw [hBπ] at hf'
    obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton (R := y')).1 hf'
    exact (mem_spanIn_singleton (R := R')).2 ⟨r, hdR'.1 hr, rfl⟩
  let M : Set B.K := {f | ∃ q ∈ Q'', f = laurentMonomial (appendUnits i ch.e v hv0) q}
  refine ⟨M, ?_, ?_, hR'loc⟩
  · rintro m ⟨q, hq, rfl⟩
    refine ⟨⟨(hQ''R q hq).1, laurentMonomial_ne_zero _ _, fun f hf => ?_⟩, ?_⟩
    · have hig : i g ∈ radicalIn R' {laurentMonomial (appendUnits i ch.e v hv0) q} :=
        (hQ''R q hq).2 (i g) (Submodule.subset_span rfl)
      obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton (R := R')).1 (hsub hf)
      exact mul_mem_radicalIn hig hr
    · rw [laurentMonomial_appendUnits]
      refine ⟨laurentMonomial ch.e (fun j => q (Fin.castAdd 1 j)), q (Fin.natAdd ch.r 0), ?_⟩
      simp [v]
  · have hMR' : ∀ x ∈ M, x ∈ R' := by rintro x ⟨q, hq, rfl⟩; exact (hQ''R q hq).1
    have hA1y : ch.A1 ≤ y := le_of_mem_spec hB ch.hyA1
    have hμM : μ ∈ M := by
      refine ⟨zeroAppend ch.r 1 (Pi.single 0 1), hQQ'' (prodNonnegExponents_le_cubeChartMonoid _ _ _ ⟨?_, fun b => ?_⟩), ?_⟩
      · have : (fun j => zeroAppend ch.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) = 0 := by funext j; simp
        rw [this]; exact ch.Q.zero_mem
      · have : b = 0 := Subsingleton.elim b 0
        subst this; simp
      · rw [laurentMonomial_appendUnits]
        have : (fun j => zeroAppend ch.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) = 0 := by funext j; simp
        rw [this, laurentMonomial_zero]
        simp [v]
    refine isLocalizationOf_of_le hLoc ?_ ?_
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · have hB1 : cubeBase i ch.A1 v ≤ Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
          apply Algebra.adjoin_le
          rintro z (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inl ⟨⟨a, rfl⟩,
              hdR'.1 (hdom.1 (Subalgebra.mem_map.2 ⟨a, hA1y ha, rfl⟩))⟩)
          · exact Algebra.subset_adjoin (Or.inr hμM)
        have hA3 : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i ch.A1 ch.e v hv0 ch.Q ch.a Nf ≤ Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
          apply Algebra.adjoin_le
          rintro z (hz | ⟨q, hq, rfl⟩)
          · exact hB1 hz
          · exact Algebra.subset_adjoin (Or.inr ⟨q, hQQ'' hq, rfl⟩)
        exact hA3 hx
      · exact Algebra.subset_adjoin (Or.inr hx)
    · apply Algebra.adjoin_le
      rintro x (⟨-, hx⟩ | hx)
      · exact hx
      · exact hMR' x hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end CubeBlowupTorusLocalization

section CubeWeightIdealMonomial

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeWeightIdealMonomial_of_cubeProperties (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (h : CubeProperties k) (hCubeBlowupLiesOver : BallFamilies.CubeBlowupLiesOver k) : CubeWeightIdealMonomial k :=
  CubeWeightIdealMonomial.cubeWeightIdealMonomial_of_torusLocalization L (CubeWeightIdealMonomial.torusLocalization_of_cubeBlowupLiesOver L h hCubeBlowupLiesOver)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CubeWeightIdealMonomial
