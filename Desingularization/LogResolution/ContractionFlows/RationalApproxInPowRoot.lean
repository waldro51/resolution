module

public import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria

@[expose] public section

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
