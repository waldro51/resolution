module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

section KrullDimEqTrdeg

section KrullDimIntegralExtension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.KrullDimensionTrdeg

universe u

theorem trdeg_fractionRing (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] :
    Algebra.trdeg k (FractionRing A) = Algebra.trdeg k A := by
  have h1 : Algebra.trdeg A (FractionRing A) = 0 := by
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    exact trdeg_eq_zero
  have := trdeg_add_eq k A (A := FractionRing A)
  rw [h1, add_zero] at this
  exact this.symm

theorem trdeg_eq_of_isIntegral (k B A : Type u) [Field k] [CommRing B] [CommRing A] [IsDomain B]
    [IsDomain A] [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] :
    Algebra.trdeg k A = Algebra.trdeg k B := by
  have h1 : Algebra.trdeg B A = 0 := by
    have : Algebra.IsAlgebraic B A := Algebra.IsIntegral.isAlgebraic
    exact trdeg_eq_zero
  have := trdeg_add_eq k B (A := A)
  rw [h1, add_zero] at this
  exact this.symm

theorem trdeg_mvPolynomial (k : Type u) [Field k] (s : ℕ) :
    Algebra.trdeg k (MvPolynomial (Fin s) k) = s := by
  simp

theorem ringKrullDim_eq_of_isIntegral (B A : Type*) [CommRing B] [CommRing A] [Algebra B A]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] : ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A)) ?_
    intro I J h
    have := Ideal.IsIntegral.comap_lt_comap (R := B) h
    exact this
  · refine iSup_le fun l => ?_
    obtain ⟨⟨P, hP, hPl⟩⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver A))
    obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L

theorem height_add_ringKrullDim_quotient_le {R : Type*} [CommRing R] (q : Ideal R)
    [hq : q.IsPrime] : (q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ q) ≤ ringKrullDim R := by
  set x : PrimeSpectrum R := ⟨q, hq⟩
  have e1 : ringKrullDim (R ⧸ q) = (Order.coheight x : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    have : PrimeSpectrum.zeroLocus (q : Set R) = Set.Ici x := by
      ext p
      simp [PrimeSpectrum.mem_zeroLocus, x, ← PrimeSpectrum.asIdeal_le_asIdeal]
    rw [this]
  have e2 : q.height = Order.height x := PrimeSpectrum.height_eq_orderHeight x
  rw [e1, e2, ← WithBot.coe_add]
  have : Nonempty (PrimeSpectrum R) := ⟨x⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) x)

theorem height_map_quotient_add_one_le {R : Type*} [CommRing R] [IsDomain R] (q1 q : Ideal R)
    [q1.IsPrime] [hq : q.IsPrime] (h1 : q1 ≠ ⊥) (hle : q1 ≤ q) :
    (q.map (Ideal.Quotient.mk q1)).height + 1 ≤ q.height := by
  have hy : (q.map (Ideal.Quotient.mk q1)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  set y : PrimeSpectrum (R ⧸ q1) := ⟨_, hy⟩
  let g : PrimeSpectrum (R ⧸ q1) → PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk q1)
  have hg : StrictMono g := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
  let b : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hb : ∀ z, b < g z := fun z => by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr h1) ?_
    intro r hr
    change Ideal.Quotient.mk q1 r ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact z.asIdeal.zero_mem
  let f : WithBot (PrimeSpectrum (R ⧸ q1)) → PrimeSpectrum R := fun a => WithBot.recBotCoe b g a
  have hf : StrictMono f := by
    intro a c hac
    induction a using WithBot.recBotCoe with
    | bot =>
      induction c using WithBot.recBotCoe with
      | bot => exact absurd hac (lt_irrefl _)
      | coe c => exact hb c
    | coe a =>
      induction c using WithBot.recBotCoe with
      | bot => exact absurd hac (not_lt_bot)
      | coe c => exact hg (WithBot.coe_lt_coe.mp hac)
  have hgy : g y = ⟨q, hq⟩ := by
    ext1
    change Ideal.comap (Ideal.Quotient.mk q1) (q.map (Ideal.Quotient.mk q1)) = q
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hle]
  have := Order.height_le_height_apply_of_strictMono f hf (y : WithBot _)
  rw [Order.height_coe_withBot] at this
  rw [PrimeSpectrum.height_eq_orderHeight y, PrimeSpectrum.height_eq_orderHeight ⟨q, hq⟩, ← hgy]
  exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.KrullDimensionTrdeg

end KrullDimIntegralExtension

section KrullDimEqTrdeg

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.KrullDimensionTrdeg

universe u

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem le_height_of_isMaximal_mvPolynomial (k : Type u) [Field k] :
    ∀ (s : ℕ) (m : Ideal (MvPolynomial (Fin s) k)), m.IsMaximal → (s : ℕ∞) ≤ m.height
  | 0, m, _ => by simp
  | s + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv k s).toRingEquiv
    set M := m.map e
    have : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hMh : M.height = m.height := RingEquiv.height_map e m
    set p := M.under (MvPolynomial (Fin s) k)
    have hp : p.IsMaximal := by
      have := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
      simpa [p, Ideal.under_def, Polynomial.algebraMap_eq] using this
    have : M.LiesOver p := Ideal.over_under (A := MvPolynomial (Fin s) k) M
    have h1 := Polynomial.height_eq_height_add_one p M
    have h2 := le_height_of_isMaximal_mvPolynomial k s p hp
    rw [← hMh, h1]
    push_cast
    exact add_le_add h2 le_rfl

theorem height_eq_of_isMaximal_mvPolynomial (k : Type u) [Field k] (s : ℕ)
    (m : Ideal (MvPolynomial (Fin s) k)) [hm : m.IsMaximal] : m.height = s := by
  refine le_antisymm ?_ (le_height_of_isMaximal_mvPolynomial k s m hm)
  have := Ideal.height_le_ringKrullDim_of_ne_top (I := m) hm.ne_top
  rw [ringKrullDim_mvPolynomial_fin] at this
  exact_mod_cast this

theorem ringKrullDim_eq_trdeg (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ s : ℕ, ringKrullDim A = s ∧ Algebra.trdeg k A = s := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  refine ⟨s, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) A, ringKrullDim_mvPolynomial_fin]
  · rw [trdeg_eq_of_isIntegral k (MvPolynomial (Fin s) k) A, trdeg_mvPolynomial]

theorem ringKrullDim_le_quotient_add_one_of_isIntegral (k : Type u) [Field k] (s : ℕ) (A : Type u) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Algebra (MvPolynomial (Fin s) k) A]
    [FaithfulSMul (MvPolynomial (Fin s) k) A] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (q1 : Ideal A) [q1.IsPrime] (h1 : q1.height = 1) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ q1) + 1 := by
  set B := MvPolynomial (Fin s) k
  rw [ringKrullDim_eq_of_isIntegral B A, ringKrullDim_mvPolynomial_fin]
  set p1 := q1.under B
  have hq1 : q1 ≠ ⊥ := Ideal.ne_bot_of_height_eq_one h1
  have hp1 : p1 ≠ ⊥ := fun h => hq1 (Ideal.IsIntegral.eq_bot_of_comap_eq_bot (R := B) h)
  have hle : p1.height ≤ 1 := by
    rw [← h1, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p1 q1]
    exact le_self_add
  have hge : 1 ≤ p1.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hp1
  have hp1h : p1.height = 1 := le_antisymm hle hge
  obtain ⟨f, hf, hfp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p1.IsPrime) hp1
  have hspan : p1 = Ideal.span {f} := Ideal.eq_span_singleton_of_height_eq_one hp1h hf hfp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p1 Ideal.IsPrime.ne_top'
  have hmh : m.height = s := height_eq_of_isMaximal_mvPolynomial k s m
  have hK := height_le_ringKrullDim_quotient_add_spanFinrank (R := B) (p := m) hpm
  have hsf : p1.spanFinrank ≤ 1 := by
    rw [hspan]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton f)).trans (by simp)
  have hdim : ringKrullDim (B ⧸ p1) ≤ ringKrullDim (A ⧸ q1) :=
    (ringKrullDim_eq_of_isIntegral (B ⧸ p1) (A ⧸ q1)).ge
  rw [hmh] at hK
  have hsf' : ((p1.spanFinrank : ℕ) : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hsf
  calc ((s : ℕ) : WithBot ℕ∞) = (((s : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ ringKrullDim (B ⧸ p1) + ((p1.spanFinrank : ℕ) : WithBot ℕ∞) := hK
    _ ≤ ringKrullDim (A ⧸ q1) + 1 := add_le_add hdim hsf'

theorem ringKrullDim_le_quotient_add_one_of_height_eq_one (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (q1 : Ideal A) [q1.IsPrime] (h1 : q1.height = 1) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ q1) + 1 := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ringKrullDim_le_quotient_add_one_of_isIntegral k s A q1 h1

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.KrullDimensionTrdeg

end KrullDimEqTrdeg

end KrullDimEqTrdeg

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

universe u

namespace KrullDimensionTrdeg

theorem height_add_ringKrullDim_quotient_eq (k : Type u) [Field k] (n : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ringKrullDim A = n → ∀ (q : Ideal A) [q.IsPrime],
    (q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ q) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hA q hq
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine le_antisymm (hA ▸ height_add_ringKrullDim_quotient_le q) ?_
  by_cases hq0 : q = ⊥
  · subst hq0
    rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A), hA]
    simp
  obtain ⟨x, hxq, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
  obtain ⟨q1, hmin, hq1q⟩ :=
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem q).mpr hxq)
  have hq1p : q1.IsPrime := hmin.1.1
  have hxq1 : x ∈ q1 := (Ideal.span_singleton_le_iff_mem q1).mp hmin.1.2
  have hq1b : q1 ≠ ⊥ := fun h => hx0 (by rw [h] at hxq1; exact (Submodule.mem_bot A).mp hxq1)
  have hh1 : q1.height = 1 := by
    refine le_antisymm ?_ ?_
    · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) q1 hmin
    · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact hq1b
  have hK := ringKrullDim_le_quotient_add_one_of_height_eq_one k A q1 hh1
  have hU := height_add_ringKrullDim_quotient_le q1
  obtain ⟨d, hd, -⟩ := ringKrullDim_eq_trdeg k (A ⧸ q1)
  obtain ⟨e, he, -⟩ := ringKrullDim_eq_trdeg k (A ⧸ q)
  rw [hA, hd] at hK
  rw [hA, hd, hh1] at hU
  have hdn : d + 1 = n := by
    have h1 : ((n : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hK
    have h2 : ((1 + d : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by exact_mod_cast hU
    have h1' : n ≤ d + 1 := by exact_mod_cast h1
    have h2' : 1 + d ≤ n := by exact_mod_cast h2
    omega
  have hq' : (q.map (Ideal.Quotient.mk q1)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hq1q
  have hIH := ih d (by omega) (A ⧸ q1) hd (q.map (Ideal.Quotient.mk q1))
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hq1q), he] at hIH
  have hHeightQuotientAddOneLe := height_map_quotient_add_one_le q1 q hq1b hq1q
  rw [he]
  have hIH' : (q.map (Ideal.Quotient.mk q1)).height + (e : ℕ∞) = (d : ℕ∞) := by
    exact_mod_cast hIH
  have : ((n : ℕ) : ℕ∞) ≤ q.height + (e : ℕ∞) := by
    rw [← hdn, Nat.cast_add, ← hIH', Nat.cast_one, add_right_comm]
    exact add_le_add hHeightQuotientAddOneLe le_rfl
  exact_mod_cast this

end KrullDimensionTrdeg

theorem dimensionFormula (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : DimensionFormula k := by
  intro A _ _ _ _ n hn q hq
  obtain ⟨s, hsd, hst⟩ := KrullDimensionTrdeg.ringKrullDim_eq_trdeg k A
  obtain ⟨e, hed, het⟩ := KrullDimensionTrdeg.ringKrullDim_eq_trdeg k (A ⧸ q)
  rw [KrullDimensionTrdeg.trdeg_fractionRing, hst] at hn
  have hsn : s = n := by exact_mod_cast hn
  have key := KrullDimensionTrdeg.height_add_ringKrullDim_quotient_eq k s A hsd q
  rw [hed] at key
  have key' : q.height + (e : ℕ∞) = (s : ℕ∞) := by exact_mod_cast key
  have hne : q.height ≠ ⊤ := by
    intro h
    rw [h, top_add] at key'
    exact ENat.top_ne_natCast s key'
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hh] at key'
  have hsum : h + e = s := by exact_mod_cast key'
  exact ⟨h, e, hh.symm, by rw [KrullDimensionTrdeg.trdeg_fractionRing, het], by omega⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
