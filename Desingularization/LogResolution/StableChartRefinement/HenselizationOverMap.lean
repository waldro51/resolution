module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
public import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank

@[expose] public section

section TwistIsometry

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom
variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}
variable [IsUltrametricDist Ω] [CompleteSpace Ω] {p e : ℕ} [Fact p.Prime] [CharP κ p]

theorem image_sharpClosure_subset_of_isometry_of_isTwist {L' : Subfield Ω} (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (t : TaylorDatum κ p e) (σ : Fin e → Ω)
    (hσ : ∀ b, σ b ∈ sharpClosure κ L' ∧ ‖σ b‖ < 1) (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hχ : IsTwist t κ.subtype σ (g.toRingHom.comp κ.subtype)) (hL : ∀ x ∈ L, g x ∈ sharpClosure κ L') :
    g '' sharpClosure κ L ⊆ sharpClosure κ L' := by
  rintro _ ⟨_, ⟨S, y, j, hS, rfl⟩, rfl⟩
  have hG := (isSimpleZero_iff_isNondegenerateZero S y).1 hS
  let gL : L →+* sharpClosureSubfield κ L' := (g.toRingHom.comp L.subtype).codRestrict _ fun x => hL x x.2
  let arg' : ∀ l : Fin S.r, Fin (S.n l) ⊕ Fin e → Fin S.m ⊕ Fin e := fun l => Sum.map (S.arg l) id
  let y' : Fin S.m ⊕ Fin e → Ω := Sum.elim (fun a => g (y a)) σ
  let r : Fin S.m ⊕ Fin S.r → (Fin S.m ⊕ Fin e) ⊕ Fin S.r := Sum.map .inl id
  have ha : ∀ l, (fun i => y' (arg' l i)) = Sum.elim (fun i => g (y (S.arg l i))) σ := fun l => by
    funext i; rcases i with i | b <;> rfl
  have tv := fun l => evalSeries_taylorSeries_eq_map_evalSeries htr t σ (fun b => (hσ b).2) g hg hχ (S.φ l) (fun i => y (S.arg l i)) (hG.2.1 l)
  have hv : evalVars arg' (fun l => taylorSeries t (S.φ l)) y' ∘ r = g.toRingHom ∘ evalVars S.arg S.φ y := by
    funext v
    rcases v with a | l
    · rfl
    · change evalSeries (taylorSeries t (S.φ l)) (fun i => y' (arg' l i)) = _
      rw [ha, (tv l).1]; rfl
  have dm := fun w P => eval₂_map_and_directionalDeriv_map L.subtype (evalVars S.arg S.φ y) w gL (sharpClosureSubfield κ L').subtype g.toRingHom (fun _ => rfl) P
  have c1 : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  have key : IsNondegenerateZero (L := sharpClosureSubfield κ L') arg' (fun l => taylorSeries t (S.φ l))
      (Sum.elim (fun a => rename r (map gL (S.G a))) fun b => X (.inl (.inr b)) - C ⟨σ b, (hσ b).1⟩) y'
      (closure (L' : Set Ω)) := by
    refine ⟨?_, ?_, ?_, fun u hu => ?_⟩
    · rintro (a | b)
      · have h1 : g '' closure (L : Set Ω) ⊆ closure (closure (L' : Set Ω)) :=
          (image_closure_subset_closure_image c1).trans (closure_mono (by
            rintro _ ⟨x, hx, rfl⟩; exact sharpClosure_subset_closure (hL x hx)))
        rw [closure_closure] at h1
        exact h1 ⟨_, hG.1 a, rfl⟩
      · exact sharpClosure_subset_closure (hσ b).1
    · rintro l (i | b)
      · change ‖g _‖ < 1
        rw [hg]; exact hG.2.1 l i
      · exact (hσ b).2
    · rintro (a | b)
      · rw [Sum.elim_inl, eval₂_rename, hv, (dm 0 _).1, hG.2.2.1 a, map_zero]
      · simp [evalVars, y']
    · have h1 : ∀ b, u (.inr b) = 0 := fun b => by simpa [tangentVector] using hu (.inr b)
      have ht : tangentVector arg' (fun l => taylorSeries t (S.φ l)) y' u ∘ r =
          g.toRingHom ∘ tangentVector S.arg S.φ y fun a => g.symm (u (.inl a)) := by
        funext v
        rcases v with a | l
        · exact (g.apply_symm_apply _).symm
        · change ∑ i, evalPartialDeriv (taylorSeries t (S.φ l)) (fun i => y' (arg' l i)) i * u (arg' l i) =
            g (∑ i, evalPartialDeriv (S.φ l) (fun i => y (S.arg l i)) i * g.symm (u (.inl (S.arg l i))))
          rw [ha, Fintype.sum_sum_type, map_sum]
          simp [arg', h1, (tv l).2]
      have h2 := hG.2.2.2 (fun a => g.symm (u (.inl a))) fun a => by
        have := hu (.inl a)
        rw [Sum.elim_inl, directionalDeriv_rename, hv, ht, (dm _ _).2] at this
        exact g.injective (this.trans (map_zero g).symm)
      funext v
      rcases v with a | b
      · simpa using congrFun h2 a
      · exact h1 b
  exact mem_sharpClosure_of_coeffs_subset_sharpClosure (fun _ hx => hx) key (.inl j)

end Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros

namespace Desingularization.LogResolution.PushedBall.RelativeHenselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.ThickLocalUniformization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}
  {L L' : IntermediateField k Ω} [CompleteSpace Ω]

theorem mem_henselizationOver_of_isUniformlyNearId [Desingularization.LogResolution.IsPerfectPrimeField k] (hκ : IsSmallFiniteTypeOverGround κ L) (h' : ∀ c ∈ κ, c ∈ L') (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : IsUniformlyNearId κ g) (hL : ∀ x ∈ L, g x ∈ henselizationOver κ (normValuation Ω) L') :
    ∀ x ∈ henselizationOver κ (normValuation Ω) L, g x ∈ henselizationOver κ (normValuation Ω) L' := by
  obtain ⟨ρ, hρ, hl⟩ := hl
  have hF := hκ.isFFiniteSubfield
  have h := hκ.mem_of_mem_ground
  obtain ⟨e, ⟨t⟩⟩ := IsPresentedFunction.exists_taylorDatum_of_isFFiniteField hF
  haveI : Fact (ringChar κ).Prime := ⟨hF.2.1⟩
  haveI : CharP κ (ringChar κ) := ringChar.charP κ
  rw [henselizationOver_eq_sharpClosure h'] at hL ⊢
  rw [henselizationOver_eq_sharpClosure h]
  intro x hx
  refine NondegenerateZeros.image_sharpClosure_subset_of_isometry_of_isTwist (norm_eq_one_of_isAffineModel_of_ne_zero hκ.1.choose_spec) t (fun b => g (t.s b) - t.s b)
    (fun b => ⟨?_, (hl _ (t.s b).2).trans_lt hρ⟩) g.toRingEquiv hg
    ⟨fun b => by simp, ρ, hρ, fun c => hl c c.2⟩ hL ⟨x, hx, rfl⟩
  exact (NondegenerateZeros.sharpClosureSubfield κ L'.toSubfield).sub_mem (hL _ (h _ (t.s b).2)) (NondegenerateZeros.mem_sharpClosure_of_mem (h' _ (t.s b).2))

end Desingularization.LogResolution.PushedBall.RelativeHenselization

end TwistIsometry

section DominatingCharts

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_dominating_adapted {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ C' : ValuationChart (normValuation Ω) K, C.IsDominatedBy C' ∧ ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ := by
  classical
  obtain ⟨B, hB, hR'⟩ := hC
  have hR : C.R = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective (by rw [hR', coe_centerSubalgebra])
  obtain ⟨C', -, hD, hS⟩ := hE B hB (Ψ ∪ Finset.univ.image C.x) (by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hΨ ψ h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨C.mem_of_mem_centerRing (C.x_mem i).1, C.monomialCoords_ne_zero i⟩)
  refine ⟨C', ⟨?_, fun i => (hS _ (by simp)).1⟩, fun ψ hψ => hS ψ (by simp [hψ])⟩
  refine ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn hD ?_
    (fun g hg => ValuationChart.HasMonomialDenIn.of_mem (by rw [hR]; exact le_centerSubalgebra B hg))
  rw [hR, ← C'.centerSubalgebra_centerRing]
  exact centerSubalgebra_mono hD.1

theorem exists_dominating_pair (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (C₁ C₂ : ValuationChart (normValuation Ω) K) (h₁ : C₁.IsCenterOfFiniteType κg) (h₂ : C₂.IsCenterOfFiniteType κg) :
    ∃ C : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κg ∧ C₁.IsDominatedBy C ∧ C₂.IsDominatedBy C :=
  (hO κg K).2 hE C₁ C₂ h₁ h₂

theorem exists_dominating_finset (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    {ι : Type*} (s : Finset ι) (Cs : ι → ValuationChart (normValuation Ω) K) (hCs : ∀ i, (Cs i).IsCenterOfFiniteType κg) (C : ValuationChart (normValuation Ω) K)
    (hC : C.IsCenterOfFiniteType κg) : ∃ C' : ValuationChart (normValuation Ω) K, C'.IsCenterOfFiniteType κg ∧ C.IsDominatedBy C' ∧ ∀ i ∈ s, (Cs i).IsDominatedBy C' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C, hC, ValuationChart.IsDominatedBy.refl C, by simp⟩
  | insert j s _ ih =>
    obtain ⟨C', h0, h1, h2⟩ := ih
    obtain ⟨C'', h5, h3, h4⟩ := exists_dominating_pair hO hE C' (Cs j) h0 (hCs j)
    refine ⟨C'', h5, h1.trans h3, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h4
    · exact (h2 i hi).trans h3

theorem centerSubalgebraAdjoin_mono {K : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) K} (h : C.IsDominatedBy C') {N : ℕ} (a : Fin N → Ω) :
    centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a := centerSubalgebra_mono (sup_le_sup_right h.centerRing_le _)

theorem localHenselization_centerSubalgebraAdjoin_mono {K : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) K} (h : C.IsDominatedBy C') {N : ℕ} (a : Fin N → Ω) :
    localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) ⊆ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C' a) := LocalHenselization.localHenselization_mono (centerSubalgebraAdjoin_mono h a)

end DominatingCharts
end Desingularization.LogResolution.PushedBall

end DominatingCharts

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem map_henselizationOver_subset [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hl : IsUniformlyNearId κg j)
    (F L : IntermediateField k Ω) (hF : IsSmallFiniteTypeOverGround κg F) (hL : ∀ c ∈ κg, c ∈ L)
    (hFL : ∀ x ∈ F, j x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) {x : Ω}
    (hx : x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F) : j x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L :=
  RelativeHenselization.mem_henselizationOver_of_isUniformlyNearId hF hL j hj hl hFL x hx

theorem apply_mem_henselizationOver_of_mem_adjoinTuple [CompleteSpace Ω] (j : Ω ≃ₐ[k] Ω) (K L : IntermediateField k Ω) {N : ℕ}
    (a : Fin N → Ω) (hK : ∀ f ∈ K, j f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) (ha : ∀ i, j (a i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) :
    ∀ x ∈ adjoinTuple K a, j x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L :=
  RelativeHenselization.apply_mem_henselizationOver_of_generators j _ hK (by rintro _ ⟨i, rfl⟩; exact ha i)

theorem coeff_killCompl {σ τ R : Type*} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial τ R) (d : σ →₀ ℕ) : (killCompl hf P).coeff d = P.coeff (d.mapDomain f) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [killCompl_monomial_eq_monomial_comapDomain_of_subset hf c hs, coeff_monomial, coeff_monomial]
      have key : s.comapDomain f hf.injOn = d ↔ s = d.mapDomain f := by
        constructor
        · rintro rfl; exact (Finsupp.mapDomain_comapDomain f hf s hs).symm
        · rintro rfl; exact Finsupp.comapDomain_mapDomain f hf d
      by_cases h : s = d.mapDomain f
      · rw [if_pos (key.2 h), if_pos h]
      · rw [if_neg (mt key.1 h), if_neg h]
    · rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_monomial, if_neg]
      rintro rfl
      apply hs
      intro x hx
      have := Finsupp.mapDomain_support hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨y, rfl⟩
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

end DominatingCharts
end Desingularization.LogResolution.PushedBall
