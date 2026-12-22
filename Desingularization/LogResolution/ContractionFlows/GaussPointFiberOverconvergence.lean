module

public import Desingularization.LogResolution.ContractionFlows.OverconvergenceOfApproximableSolution
public import Desingularization.LogResolution.ContractionFlows.GaussPointRationalApproximation
public import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria
public import Desingularization.LogResolution.PurelyInseparableApproximation.TotalDegreeTruncation

@[expose] public section

section RationalApproxInPowRoot

section NormPreservingTsum

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k Q : Type u} [Field k] [NormedField Q] [Algebra k Q]

theorem continuous_of_norm_map_eq (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : Continuous h :=
  (AddMonoidHomClass.isometry_of_norm h hh).continuous

theorem norm_symm_apply_eq (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : ∀ x, ‖h.symm x‖ = ‖x‖ := by
  intro x
  have e := hh (h.symm x)
  rw [AlgEquiv.apply_symm_apply] at e
  exact e.symm

theorem map_tsum_of_norm_map_eq {ι : Type} (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : ι → Q) :
    h (∑' i, f i) = ∑' i, h (f i) :=
  Function.LeftInverse.map_tsum f (continuous_of_norm_map_eq h hh) (continuous_of_norm_map_eq h.symm (norm_symm_apply_eq h hh))
    (fun x => h.symm_apply_apply x)

theorem map_evalTsum_of_norm_map_eq {j : ℕ} {P : Type u} [Field P] (ι : P →+* Q) (h : Q ≃ₐ[k] Q)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (hfix : ∀ x, h (ι x) = ι x) (a : Fin j → Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    h (Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι f)) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => h (a m)) (map ι f) := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [map_tsum_of_norm_map_eq h hh]
  congr 1
  funext I
  rw [map_mul, coeff_map, hfix, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow]

end
end Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation

end NormPreservingTsum

section CommonDenominator

open Polynomial
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation

section
variable {k P Q : Type u} [Field k] [Field P] [Field Q] [Algebra k P] [Algebra k Q]

theorem exists_eq_div_eval₂_of_mem_adjoin (ι : P →ₐ[k] Q) (b : Q) {x : Q}
    (hx : x ∈ IntermediateField.adjoin k (Set.range ι ∪ {b})) :
    ∃ G H : Polynomial P, H.eval₂ (ι : P →+* Q) b ≠ 0 ∧
      x = G.eval₂ (ι : P →+* Q) b / H.eval₂ (ι : P →+* Q) b := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | hb
    · exact ⟨C c, 1, by simp, by simp⟩
    · rw [Set.mem_singleton_iff] at hb
      exact ⟨X, 1, by simp, by simp [hb]⟩
  | algebraMap c =>
    refine ⟨C (algebraMap k P c), 1, by simp, ?_⟩
    simp
  | add x y _ _ ihx ihy =>
    obtain ⟨G1, H1, h1, rfl⟩ := ihx
    obtain ⟨G2, H2, h2, rfl⟩ := ihy
    refine ⟨G1 * H2 + G2 * H1, H1 * H2, by simp [h1, h2], ?_⟩
    rw [div_add_div _ _ h1 h2]
    simp only [eval₂_add, eval₂_mul]
    ring
  | inv x _ ihx =>
    obtain ⟨G1, H1, h1, rfl⟩ := ihx
    by_cases hG : G1.eval₂ (ι : P →+* Q) b = 0
    · exact ⟨0, 1, by simp, by simp [hG]⟩
    · exact ⟨H1, G1, hG, by rw [inv_div]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨G1, H1, h1, rfl⟩ := ihx
    obtain ⟨G2, H2, h2, rfl⟩ := ihy
    refine ⟨G1 * G2, H1 * H2, by simp [h1, h2], ?_⟩
    simp only [eval₂_mul]
    rw [div_mul_div_comm]

end
section
variable {P Q : Type u} [Field P] [Field Q] {p : ℕ} [Fact p.Prime] [CharP P p] [CharP Q p]

theorem exists_eval₂_pow_char_pow_eq_eval₂_pow [IsAlgClosed P] (ι : P →+* Q) (T : Q) (e : ℕ) (G : Polynomial P) :
    ∃ G' : Polynomial P, (G'.eval₂ ι T) ^ p ^ e = G.eval₂ ι (T ^ p ^ e) := by
  have hs : Function.Surjective (iterateFrobenius P p e) := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos e)
    exact ⟨y, by rw [iterateFrobenius_def, hy]⟩
  obtain ⟨G', hG'⟩ := Polynomial.map_surjective _ hs G
  refine ⟨G', ?_⟩
  rw [← hG', eval₂_map, ← iterateFrobenius_def (R := Q) (p := p), hom_eval₂, iterateFrobenius_def]
  congr 1
  ext c
  simp [iterateFrobenius_def]

theorem eq_of_pow_char_pow_eq {x y : Q} (e : ℕ) (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  have : (x - y) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp this)

end

section
variable {P Q : Type u} [Field P] [Field Q]

theorem exists_common_denominator {j : ℕ} (ι : P →+* Q) (T : Q) (x : Fin j → Q) (G H : Fin j → Polynomial P)
    (hH : ∀ m, (H m).eval₂ ι T ≠ 0) (hx : ∀ m, x m = (G m).eval₂ ι T / (H m).eval₂ ι T) :
    ∃ (G' : Fin j → Polynomial P) (H' : Polynomial P), H'.eval₂ ι T ≠ 0 ∧
      ∀ m, x m = (G' m).eval₂ ι T / H'.eval₂ ι T := by
  classical
  refine ⟨fun m => G m * ∏ l ∈ Finset.univ.erase m, H l, ∏ l, H l, ?_, ?_⟩
  · rw [eval₂_finsetProd]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hH l
  · intro m
    rw [hx m, eval₂_mul, eval₂_finsetProd, eval₂_finsetProd,
      ← Finset.mul_prod_erase Finset.univ (fun l => (H l).eval₂ ι T) (Finset.mem_univ m)]
    have h2 : ∏ l ∈ Finset.univ.erase m, (H l).eval₂ ι T ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => hH l
    field_simp

end
end Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation

end CommonDenominator

section RationalApproxInPowRoot

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

variable (k : Type u) [Field k] (p : ℕ)

def RationalApproxInPowRoot : Prop := ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (j : ℕ)
    (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) (lam : P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) →
    (∀ (E : BigIsometricExtension k P) (a a' : Fin j → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E.i : P →+* E.Q) (β m))) → a = a') →
    ∀ (E : BigIsometricExtension k P) (b₀ : E.Q) (a : Fin j → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (β m)) =
        E.i (constantCoeff (β m)) + if m = i then E.i lam * b₀ else 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (e : ℕ) (T : E.Q) (G : Fin j → Polynomial P) (H : Polynomial P),
        T ^ p ^ e = b₀ ∧ H.eval₂ (E.i : P →+* E.Q) T ≠ 0 ∧
        ∀ m, ‖a m - (G m).eval₂ (E.i : P →+* E.Q) T / H.eval₂ (E.i : P →+* E.Q) T‖ ≤ ε

open Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation in
theorem rationalApproxInPowRoot_of_almostInvariant {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hI : AlmostInvariantNearPerfectClosure k p) : RationalApproxInPowRoot k p := by
  intro P _ _ _ j β i lam hBig _ hinj E b₀ a ha hev ε hε
  have : IsAlgClosed P := hBig.ac
  have : IsAlgClosed E.Q := E.big.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set M : IntermediateField k E.Q := IntermediateField.adjoin k (Set.range E.i ∪ {b₀}) with hM
  have hfix : ∀ h : E.Q ≃ₐ[k] E.Q, IsIsometryFixing (M : Set E.Q) h → ∀ m, h (a m) = a m := by
    intro h hh
    have hfi : ∀ x, h ((E.i : P →+* E.Q) x) = (E.i : P →+* E.Q) x := fun x =>
      hh.2 _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩))
    have hb : h b₀ = b₀ := hh.2 _ (IntermediateField.subset_adjoin _ _ (Or.inr rfl))
    have := hinj E (fun m => h (a m)) a (fun m => by simpa [hh.1] using ha m) ha (fun m => by
      rw [← map_evalTsum_of_norm_map_eq (E.i : P →+* E.Q) h hh.1 hfi, hev m, map_add]
      have h1 := hfi (constantCoeff (β m))
      have h2 := hfi lam
      simp only [AlgHom.coe_toRingHom] at h1 h2
      rw [h1]
      split_ifs
      · rw [map_mul, h2, hb]
      · rw [map_zero])
    exact fun m => congrFun this m
  have hx : ∀ m, ∃ (x : E.Q) (e : ℕ), x ^ p ^ e ∈ M ∧ ‖a m - x‖ ≤ ε := fun m =>
    hI E.Q E.big M (a m) 0 ε hε (fun h hh => by rw [hfix h hh m, sub_self, norm_zero])
  choose x e hxM hxd using hx
  set e0 := Finset.univ.sup e
  have hxM' : ∀ m, x m ^ p ^ e0 ∈ M := by
    intro m
    have hle : e m ≤ e0 := Finset.le_sup (Finset.mem_univ m)
    have : x m ^ p ^ e0 = (x m ^ p ^ e m) ^ p ^ (e0 - e m) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
    rw [this]
    exact pow_mem (hxM m) _
  obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq b₀ (pow_pos (Fact.out : p.Prime).pos e0)
  have hr : ∀ m, ∃ G0 H0 : Polynomial P, H0.eval₂ (E.i : P →+* E.Q) b₀ ≠ 0 ∧
      x m ^ p ^ e0 = G0.eval₂ (E.i : P →+* E.Q) b₀ / H0.eval₂ (E.i : P →+* E.Q) b₀ :=
    fun m => exists_eq_div_eval₂_of_mem_adjoin E.i b₀ (hxM' m)
  choose G0 H0 hH0 hGH using hr
  have hr2 : ∀ m, ∃ G1 H1 : Polynomial P, H1.eval₂ (E.i : P →+* E.Q) T ≠ 0 ∧
      x m = G1.eval₂ (E.i : P →+* E.Q) T / H1.eval₂ (E.i : P →+* E.Q) T := by
    intro m
    obtain ⟨G1, hG1⟩ := exists_eval₂_pow_char_pow_eq_eval₂_pow (p := p) (E.i : P →+* E.Q) T e0 (G0 m)
    obtain ⟨H1, hH1⟩ := exists_eval₂_pow_char_pow_eq_eval₂_pow (p := p) (E.i : P →+* E.Q) T e0 (H0 m)
    rw [hT] at hG1 hH1
    have hne : H1.eval₂ (E.i : P →+* E.Q) T ≠ 0 := by
      intro h0
      apply hH0 m
      rw [← hH1, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨G1, H1, hne, eq_of_pow_char_pow_eq (p := p) e0 ?_⟩
    rw [div_pow, hG1, hH1, hGH m]
  choose G1 H1 hH1 hx1 using hr2
  obtain ⟨G, H, hH, hGx⟩ := exists_common_denominator (E.i : P →+* E.Q) T x G1 H1 hH1 hx1
  exact ⟨e0, T, G, H, hT, hH, fun m => by rw [← hGx m]; exact hxd m⟩

end Desingularization.LogResolution.ArtinSchreierFlows

end RationalApproxInPowRoot

end RationalApproxInPowRoot

section EvalFlowIdentity

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

def EvalFlowIdentityOnPolydisc : Prop := ∀ (P Q : Type u) [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] [CompleteSpace Q] (ι : P →+* Q), (∀ x, ‖ι x‖ = ‖x‖) → ∀ (j : ℕ)
  (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) (lam : P) (φ : Fin j → MvPowerSeries (Option (Fin j)) P),
  (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) → Desingularization.LogResolution.AlgClosedValuedFields.IsFlow β i lam φ → ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
  (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (map ι (φ l))‖ < 1) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (map ι (φ l))) (map ι (β m)) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (map ι (β m)) + if m = i then ι lam * w none else 0

theorem evalFlowIdentityOnPolydisc : EvalFlowIdentityOnPolydisc := by
  intro P Q _ _ _ _ _ ι hι j β i lam φ hβ hφ w hw
  classical
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  have hψ0 : ∀ l, constantCoeff (map ι (φ l)) = 0 := fun l => by
    rw [constantCoeff_map, (hφ.1 l).2, map_zero]
  have hψ1 : ∀ l, IsIntegralSeries (map ι (φ l)) := fun l I => by rw [coeff_map, hι]; exact (hφ.1 l).1 I
  have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (β m)) := fun m => by
    obtain ⟨C, hC⟩ := hβ m
    exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hw
  refine ⟨fun l => (norm_evalTsum_le_of_constantCoeff_eq_zero (hψ0 l) (hψ1 l) hρ0 hρ1.le hρ).trans_lt hρ1,
    fun m => ?_⟩
  set X' : Fin j → MvPowerSeries (Option (Fin j)) Q := fun l => X (some l) with hX'
  have hX0 : ∀ l, constantCoeff (X' l) = 0 := fun l => by simp [hX']
  have hX1 : ∀ l, IsIntegralSeries (X' l) := fun l I => by
    simp only [hX', coeff_X]; split_ifs <;> simp
  have hsφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun l => (hφ.1 l).2
  have hsX : HasSubst (fun l => (X (some l) : MvPowerSeries (Option (Fin j)) P)) :=
    hasSubst_of_constantCoeff_zero fun l => by simp
  have key := congrArg (fun f => Desingularization.NonarchimedeanAnalysis.evalTsum w (map ι f)) (hφ.2.2 m)
  beta_reduce at key
  rw [map_subst hsφ, evalTsum_subst hψ0 hψ1 hw (hβQ m)] at key
  rw [key, map_add, map_subst hsX]
  have eX : (fun l => map ι (X (some l) : MvPowerSeries (Option (Fin j)) P)) = X' := by
    funext l; simp [hX']
  rw [eX]
  have hB2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (if m = i then C lam * X none else 0 :
      MvPowerSeries (Option (Fin j)) P)) := by
    split_ifs
    · rw [map_mul, map_C, map_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)
    · rw [map_zero]; exact ⟨0, fun I => by simp⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw (hasBoundedCoeffs_subst X' hX0 hX1 (hβQ m)) hB2, evalTsum_subst hX0 hX1 hw (hβQ m)]
  congr 1
  · congr 1; funext l; simp [hX', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · split_ifs
    · rw [map_mul, map_C, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    · rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]

end Desingularization.LogResolution.ArtinSchreierFlows

end EvalFlowIdentity

open MvPowerSeries Filter Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

lemma evalTsum_zero_eq_constantCoeff {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => (0 : P)) f = MvPowerSeries.constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push_neg at h
      exact hI (Finsupp.ext h)
    have hmono : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ => (0 : P)) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (zero_pow hm)
    rw [hmono, mul_zero]

theorem overconvergentOfGaussPointFiber_of_almostInvariant {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hI : AlmostInvariantNearPerfectClosure k p) : OverconvergentOfGaussPointFiber k := by
  intro P _ _ _ j β i lam φ hBig hlam0 hbdd hJ hinj hflow E b₀ a hb₀ ha hsol
  classical
  haveI : IsAlgClosed P := hBig.ac
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hBig.sph
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set ι : P →+* E.Q := (E.i : P →+* E.Q) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := E.iso
  have hbdd' := hbdd
  choose C hC using hbdd
  set B := 1 + ‖lam‖ + ∑ m, |C m| with hBdef
  have hsum : 0 ≤ ∑ m, |C m| := Finset.sum_nonneg fun m _ => abs_nonneg _
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    linarith [norm_nonneg lam]
  have hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B := fun m I => by
    refine (hC m I).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ m)
    rw [hBdef]
    linarith [norm_nonneg lam]
  have hlam : ‖lam‖ ≤ B := by
    rw [hBdef]
    linarith
  have hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1 := fun l I => (hflow.1 l).1 I
  have hinjQ : ∀ x x' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) →
        x = x' :=
    fun x x' hx hx' h => hinj E x x' hx hx' h
  have hflowQ := fun w hw => evalFlowIdentityOnPolydisc P E.Q ι hι j β i lam φ hbdd' hflow w hw
  let E₀ : BigIsometricExtension k P := { Q := P, big := hBig, i := AlgHom.id k P, iso := fun _ => rfl }
  have hinjP : ∀ x x' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (β m)) → x = x' :=
    fun x x' hx hx' h => hinj E₀ x x' hx hx' (by
      intro m
      have e1 : MvPowerSeries.map (E₀.i : P →+* E₀.Q) (β m) = β m := by
        ext I
        simp [E₀]
      rw [e1]
      exact h m)
  have hflowP : ∀ b : P, ‖b‖ < 1 →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l)‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l))
          (β m) =
        MvPowerSeries.constantCoeff (β m) + if m = i then lam * b else 0 := by
    intro b hb
    have hw : ∀ o : Option (Fin j), ‖Option.elim o b (fun _ => (0 : P))‖ < 1 := by
      intro o
      cases o with
      | none => exact hb
      | some l => simp
    obtain ⟨h1, h2⟩ :=
      evalFlowIdentityOnPolydisc P P (RingHom.id P) (fun _ => rfl) j β i lam φ hbdd' hflow _ hw
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at h1 h2
    refine ⟨h1, fun m => ?_⟩
    rw [h2 m]
    simp only [Option.elim]
    rw [evalTsum_zero_eq_constantCoeff]
  exact isOverconvergent_of_approximable_solution (ι := ι) hι hBig.onto β i lam φ hB1 hB hlam hJ hinjQ hflowQ hφ b₀ hb₀ a ha hsol
    (fun ε hε => rationalApproxInPowRoot_of_almostInvariant hI P j β i lam hBig hbdd' hinj E b₀ a ha hsol ε hε)
    (fun ρ₀ h0 h1 => isOverconvergent_of_rational_approx_at_gaussPoint ι hι hBig.onto β i lam φ hB1 hB hlam hJ hinjQ hinjP hflowP hφ h0 h1)

end Desingularization.LogResolution.ArtinSchreierFlows
