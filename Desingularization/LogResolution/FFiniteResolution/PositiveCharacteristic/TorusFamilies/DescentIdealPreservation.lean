module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedBlowupPoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusExpansions

@[expose] public section

section StrictlyStableIntegralClosure

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma principalIdeal_pow (μ : K) (M : ℕ) : principalIdeal (k := k) (μ ^ M) = powIdeal (principalIdeal μ) M := by
  funext R
  show spanIn R {μ ^ M} = (((Submodule.span R (spanIn R {μ})) ^ M : Submodule R K) : Set K)
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

lemma spanIn_pullback_powIdeal_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hJ : IsCoherentIdeal W J) {R'' Rs O' : Subalgebra k K} (hR'' : R'' ∈ W) (hRs : IsLocalSubalgebra Rs) (hd : Dominates Rs R'')
    (hO' : IsLocalSubalgebra O') (hle : Rs ≤ O') (M : ℕ) :
    spanIn O' (pullback W (powIdeal J M) Rs) = powIdeal (pullback W J) M O' := by
  rw [hI.pull_at hW hR'' hRs hd]
  show spanIn O' (spanIn Rs (((Submodule.span R'' (J R'')) ^ M : Submodule R'' K) : Set K)) =
    (((Submodule.span O' (pullback W J O')) ^ M : Submodule O' K) : Set K)
  rw [pullback_eq_spanIn_stalk hB hV hI hW hJ hR'' hO' (hd.1.trans hle), spanIn_spanIn_eq hle, Submodule.span_pow]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]
  exact spanIn_spanIn_eq (hd.1.trans hle)

lemma exists_mem_of_forall₂ {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {x : α} (hx : x ∈ l) : ∃ y ∈ l', P x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hp⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStrictlyStable_integralClosureIdeal_pullback_powIdeal (hN : NormalizedBlowupProperties k) (hChF : ChainProperties k) (hSt : StabilityProperties k) (hCF : CubeProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (quotientCenterIdeal A N M a b)) (hΞ : B.IsStable Ξ) :
    IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)) ∧
    IsStrictlyStable B.c (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback B.space (powIdeal Ξ M))) := by
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  obtain ⟨-, -, -, hpull, -, hprI, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have inv : ∀ {J}, B.IsStable J → IsStable B.c B.space J := fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hEqvX : IsEquivariant B.c B.space := (hChF.isEquivariant_and_blowup_of_isStable B.c hXB B.F.inv (inv hΞ)).1
  have ops := fun {I J : IdealSheaf k B.K} => (hSt.ops B.c hXB B.F.inv hEqvX (I := I) (J := J)).1
  have iμ : IsStable B.c B.space (principalIdeal (μ ^ M)) := by
    rw [principalIdeal_pow]; exact (ops (inv (hprI ()).1) (inv (hprI ()).1)).2.2 M
  have iw : IsStable B.c B.space (wallIdeal i A.space μ M a b) :=
    (ops (ops iμ (inv (hpull b hb))).2.1 (inv (hpull a ha))).1
  have iJ : IsStable B.c B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)) :=
    (ops (inv (hpull _ hs)) iw).2.1
  have hNv := hN.var hXB iJ.1
  have hWv := hNv.1
  have hWi := hNv.2.2.2 B.F.G B.F.inv iJ.2.1
  have hEqvW := (hChF.isEquivariant_and_blowup_of_isStable B.c hXB B.F.inv iJ).2
  have iP : IsStable B.c B.space (powIdeal Ξ M) := (ops (inv hΞ) (inv hΞ)).2.2 M
  have iPW := (hSt.pullI B.c hXB B.F.inv hWv hWi hNv.2.1.1 hEqvW).1 iP
  exact ⟨iJ.1, (hSt.icl_rad B.c hWv hWi hEqvW iPW).1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end StrictlyStableIntegralClosure

section DescentIdealPreservation

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace StrictlyStableIntegralClosure

theorem exists_localPresentation_lift (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeOneVariable A B i μ N) {R Rc Rx : Subalgebra k A.K} (hRloc : IsLocalSubalgebra R) (hRc : Rc ∈ A.space)
    (hdRc : Dominates R Rc) (hRx : Rx ∈ spec Rc) {R'' Rs : Subalgebra k B.K} (hR'' : R'' ∈ B.space)
    (hd'' : Dominates R'' (Rx.map i)) (hds : Dominates Rs R'') {p : LocalPresentation k A.K} (hp : IsMember A.c R p) :
    ∃ p', IsMember B.c Rs p' ∧ ∀ f : A.K, ∀ d, ∃ d', coeff d' (p'.τ (i f)) = i (coeff d (p.τ f)) := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact ⟨B.c.tor, Or.inl rfl, exists_coeff_torus_expansion_apply_eq hc⟩
  · obtain ⟨m', hm', hlift⟩ := exists_mem_of_forall₂ hc.lifts hm
    obtain ⟨i0, rfl, R0, hR0s, hdR0⟩ := hpm
    have hR0X : R0 ∈ A.space := (m.chart i0).2.1 hR0s
    have e : R0 = Rc := hV.dom_eq A.F.var hR0X hRc hRloc hdR0 hdRc
    subst e
    have hRxs : Rx ∈ spec (m.A i0) := hB.trans hR0s hRx
    have hdc : Dominates (R''.comap i) Rx := by
      refine ⟨fun x hx => hd''.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
      rintro x ⟨hx, hxu⟩
      have h1 : i x ∈ nonUnitsIn R'' :=
        hd''.2 ⟨Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩, fun h => hxu ((isUnitIn_map_iff i).mp h)⟩
      exact ⟨h1.1, fun h => h1.2 ((isUnitIn_comap_iff i).mp h)⟩
    obtain ⟨p', hp', hind⟩ := (hlift R'' hR'').2 (m.p i0) ⟨i0, rfl, Rx, hRxs, hdc⟩
    obtain ⟨i1, rfl, R1, hR1, hdR1⟩ := hp'
    refine ⟨m'.p i1, Or.inr ⟨m', hm', i1, rfl, R1, hR1, dominates_trans hds hdR1⟩, ?_⟩
    obtain ⟨⟨hN, -, -, hco⟩, -⟩ := hind
    intro f d
    refine ⟨Finsupp.equivMapDomain (finCongr hN).symm d, ?_⟩
    obtain ⟨hf, he⟩ := hco ⟨f, trivial⟩ (Finsupp.equivMapDomain (finCongr hN).symm d)
    have e2 : Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm d) = d := by
      ext x; simp
    have e3 : (i.comp (Subalgebra.val ⊤)) ⟨f, trivial⟩ = i f := rfl
    rw [← e3, he]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, e2]

end StrictlyStableIntegralClosure

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure in
theorem descentIdealPreserved_of_chainProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hChF : ChainProperties k)
    (hSt : StabilityProperties k) (hCF : CubeProperties k) (hQU : QuotientOpenLiesOver k) : DescentIdeals.DescentIdealPreserved k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R hR p hp h hh d
  obtain ⟨hs, -, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hEqvA : IsEquivariant A.c (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) :=
    (hChF.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hs.1.1, hs.1.2.1, hs.2⟩).2
  refine ⟨hEqvA R hR.1 p hp h hh.1 d, ?_⟩
  intro O hO
  obtain ⟨hJ, hSI⟩ := isStrictlyStable_integralClosureIdeal_pullback_powIdeal hN hChF hSt hCF hc ha hb hs hΞ
  obtain ⟨Rs, hRsW, hdORs, hall, R'', hR''X, hdRsR'', Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩ :=
    exists_normalizedBlowup_point_of_mem_wallValuationRings hB hV hI hN hc hM ha hb hs hJ hR hO
  have hRloc : IsLocalSubalgebra R := by
    obtain ⟨_, _, _, _, _, _, _, hRs, _⟩ := hR.1
    exact (hB.spec_iff.mp hRs).1
  obtain ⟨p', hp', hco⟩ := exists_localPresentation_lift hB hV hc hRloc hRc hdRc hRxs hR''X hdR''x hdRsR'' hp
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hΞI : IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hRsloc : IsLocalSubalgebra Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsW
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).1
  have hih : i h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rs (pullback B.space (powIdeal Ξ M) Rs) := by
    rw [hIc.val]
    intro O' hO'v hle
    rw [spanIn_pullback_powIdeal_eq hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO'v).1 hle M]
    exact hh.2 O' (hall O' hO'v hle)
  obtain ⟨d', hd'⟩ := hco h d
  have hc1 := hSI.2 Rs hRsW p' hp' (i h) hih d'
  rw [hd'] at hc1
  have hc2 := hIc.val.mp hc1 O hO.1 hdORs.1
  rwa [spanIn_pullback_powIdeal_eq hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO.1).1 hdORs.1 M] at hc2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end DescentIdealPreservation
