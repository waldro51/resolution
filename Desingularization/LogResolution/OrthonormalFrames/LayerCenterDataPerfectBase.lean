module

public import Desingularization.LogResolution.OrthonormalFrames.FrobeniusRootSpanSet

@[expose] public section

section MonomialMulPowBasis

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

noncomputable def monomialMulPowBasis {d : ℕ} (bas : Fin d → O) (J : Fin n → Fin p) (i : Fin d) : O :=
  (∏ m, boundedCoeffsX hO m ^ (J m : ℕ)) * bas i ^ p

include hc in
lemma frobeniusRootHom_monomialMulPowBasis {d : ℕ} (bas : Fin d → O) (J : Fin n → Fin p) (i : Fin d) :
    frobeniusRootHom hO hc e hroot ξ (monomialMulPowBasis hO bas J i) =
      Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * frobeniusRootHom hO hc e hroot ξ (bas i) ^ p := by
  simp only [monomialMulPowBasis, map_mul, map_prod, map_pow, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval]

include hc in
lemma norm_frobeniusRootHom_X (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (m : Fin n) :
    ‖frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)‖ = 1 := by
  rw [norm_frobeniusRootHom hO hc e hroot ξ hξ]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m

include hc e hroot in
lemma supNorm_monomialMulPowBasis_le_one (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1) (J : Fin n → Fin p) (i : Fin d) :
    Desingularization.NonarchimedeanAnalysis.supNorm (monomialMulPowBasis hO bas J i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1 := by
  rw [← norm_frobeniusRootHom hO hc e hroot ξ hξ, frobeniusRootHom_monomialMulPowBasis hO hc e hroot ξ, norm_mul, norm_pow]
  have h1 := norm_monomialEval_le_one (z := fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m))
    (fun m => (norm_frobeniusRootHom_X hO hc e hroot ξ hξ m).le) J
  have h2 : ‖frobeniusRootHom hO hc e hroot ξ (bas i)‖ ≤ 1 := by
    rw [norm_frobeniusRootHom hO hc e hroot ξ hξ]
    exact hint i
  exact mul_le_one₀ h1 (by positivity) (pow_le_one₀ (norm_nonneg _) h2)

include hc in
theorem exists_coeffs_monomialEval_mul_pow_eq_sum (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (hort : ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))) :
    ∃ ρ : (Fin n → Fin p) → Fin d → Fin d → (Fin n → Fin p) → Q,
      (∀ J i i' I, ρ J i i' I ∈ ξ.range) ∧ (∀ J i i' I, ‖ρ J i i' I‖ ≤ 1) ∧
      ∀ J i, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * frobeniusRootHom hO hc e hroot ξ (bas i) ^ p =
        ∑ i', (∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) I * ρ J i i' I ^ p) *
          frobeniusRootHom hO hc e hroot ξ (bas i') := by
  have key : ∀ (J : Fin n → Fin p) (i : Fin d), ∃ ρ' : Fin d → (Fin n → Fin p) → O,
      (∀ i' I, Desingularization.NonarchimedeanAnalysis.supNorm (ρ' i' I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1) ∧
      Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * frobeniusRootHom hO hc e hroot ξ (bas i) ^ p =
        ∑ i', (∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) I * ξ (ρ' i' I) ^ p) *
          frobeniusRootHom hO hc e hroot ξ (bas i') := by
    intro J i
    have hg1 := supNorm_monomialMulPowBasis_le_one hO hc e hroot ξ hξ bas hint J i
    obtain ⟨α, hα, hgα⟩ := hdec (monomialMulPowBasis hO bas J i) ((hO _).1 (monomialMulPowBasis hO bas J i).2)
    have hαb : ∀ i', Desingularization.NonarchimedeanAnalysis.supNorm (α i') ≤ 1 := fun i' =>
      (hort α hα i').trans (by rw [← hgα]; exact hg1)
    let αO : Fin d → O := fun i' => ⟨α i', (hO _).2 (hα i')⟩
    choose r hr hre using fun i' => exists_map_eq_sum_monomialEval_mul_pow hO ξ (αO i')
    refine ⟨r, fun i' I => ?_, ?_⟩
    · have h := (hr i' I).trans (hαb i')
      exact (pow_le_one_iff_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hp.out.ne_zero).1 h
    · rw [← frobeniusRootHom_monomialMulPowBasis hO hc e hroot ξ bas J i]
      have hsum : monomialMulPowBasis hO bas J i = ∑ i', substCoord hO hc (αO i') * bas i' := by
        apply Subtype.ext
        rw [hgα, AddSubmonoidClass.coe_finset_sum]
        rfl
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [map_mul, frobeniusRootHom_eq_of_eq_subst hO hc e hroot ξ (αO i') (substCoord hO hc (αO i')) rfl, hre]
  choose ρ' hρ1 hρe using key
  refine ⟨fun J i i' I => ξ (ρ' J i i' I), fun J i i' I => ⟨_, rfl⟩, fun J i i' I => ?_, hρe⟩
  rw [hξ]
  exact hρ1 J i i' I

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end MonomialMulPowBasis

section SeriesPBasisSum

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma sum_pow_mul_monomial_eq_sum_sum_pow {d : ℕ} (bL : Fin d → Q) (mε mz : (Fin n → Fin p) → Q)
    (ρ : (Fin n → Fin p) → Fin d → Fin d → (Fin n → Fin p) → Q)
    (hρ : ∀ J i, mε J * bL i ^ p = ∑ i', (∑ I, mz I * ρ J i i' I ^ p) * bL i')
    (cv : (Fin n → Fin p) × Fin d → Q) :
    ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p) =
      ∑ i', (∑ I, mz I * (∑ r, cv r * ρ r.1 r.2 i' I) ^ p) * bL i' := by
  have lhs : ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p) =
      ∑ r, ∑ i', ∑ I, cv r ^ p * mz I * ρ r.1 r.2 i' I ^ p * bL i' := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have rhs : ∑ i', (∑ I, mz I * (∑ r, cv r * ρ r.1 r.2 i' I) ^ p) * bL i' =
      ∑ i', ∑ I, ∑ r, cv r ^ p * mz I * ρ r.1 r.2 i' I ^ p * bL i' := by
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sum_pow_char, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [lhs, rhs]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i' _ => Finset.sum_comm)

omit [IsAlgClosed P] [IsUltrametricDist Q] [PerfectRing Q p] in
lemma coe_sum_substCoord_pow_mul_eq_seriesPBasisSum {d : ℕ} (bas : Fin d → O) (f : (Fin n → Fin p) × Fin d → O) :
    ((∑ r, substCoord hO hc (f r) ^ p * monomialMulPowBasis hO bas r.1 r.2 : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) =
      Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.seriesPBasisSum (fun J => ∑ i, subst c (f (J, i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := by
  haveI := charP_polydiscSeries (n := n) (P := P) (p := p)
  rw [AddSubmonoidClass.coe_finset_sum, Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.seriesPBasisSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [monomialMulPowBasis, substCoord, boundedCoeffsX, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finset_prod,
    Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.monomialX]
  ring

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end SeriesPBasisSum

section MonomialEvalNormBound

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

include hc in
theorem norm_pow_le_norm_sum_monomialEval_mul_pow (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N)
    (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (hzX : ∀ m, (zN m : Q) = ξ (boundedCoeffsX hO m))
    {d : ℕ} (bas : Fin d → O) (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (hort : ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)))
    (hT2 : ∀ cN : Fin d → Q, (∀ i, cN i ∈ N) →
      ∀ i, ‖cN i‖ ≤ ‖∑ i', cN i' * frobeniusRootHom hO hc e hroot ξ (bas i')‖)
    (a : (Fin n → Fin p) → Q) (ha : ∀ J, a J ∈ spanSet N (fun i => frobeniusRootHom hO hc e hroot ξ (bas i)))
    (J0 : Fin n → Fin p) :
    ‖a J0‖ ^ p ≤ ‖∑ J, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * a J ^ p‖ := by
  haveI : Nonempty (Fin n → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
  have hp0 : p ≠ 0 := hp.out.ne_zero
  set bL : Fin d → Q := fun i => frobeniusRootHom hO hc e hroot ξ (bas i) with hbL
  set mε : (Fin n → Fin p) → Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) with hmε
  set mz : (Fin n → Fin p) → Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) with hmz
  obtain ⟨ρ, hρR, hρ1, hρ⟩ := exists_coeffs_monomialEval_mul_pow_eq_sum hO hc e hroot ξ hξ bas hint hdec hort
  have hbL1 : ∀ i, ‖bL i‖ ≤ 1 := fun i => by
    rw [hbL]; simp only; rw [norm_frobeniusRootHom hO hc e hroot ξ hξ]; exact hint i
  have hz1 : ∀ m, ‖ξ (boundedCoeffsX hO m)‖ ≤ 1 := fun m => by rw [← hzX]; exact norm_le_one_of_isOrthonormalPBasis N zN hz m
  let A : (Fin n → Fin p) × Fin d → Fin d × (Fin n → Fin p) → Q := fun r col => ρ r.1 r.2 col.1 col.2
  let ℓ : ((Fin n → Fin p) × Fin d → Q) → Fin d × (Fin n → Fin p) → Q :=
    fun cv col => ∑ r, cv r * A r col
  let Xc : ((Fin n → Fin p) × Fin d → Q) → Q := fun cv => ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p)
  have hId : ∀ cv : (Fin n → Fin p) × Fin d → Q, Xc cv = ∑ i', (∑ I, mz I * ℓ cv (i', I) ^ p) * bL i' := fun cv =>
    sum_pow_mul_monomial_eq_sum_sum_pow bL mε mz ρ hρ cv
  have hii : ∀ cv : (Fin n → Fin p) × Fin d → Q, (∀ r, cv r ∈ N) → ∀ col, ‖ℓ cv col‖ ^ p ≤ ‖Xc cv‖ := by
    intro cv hcv col
    have hℓN : ∀ col, ℓ cv col ∈ N := fun col => N.sum_mem fun r _ => N.mul_mem (hcv r) (by
      obtain ⟨f, hf⟩ := hρR r.1 r.2 col.1 col.2; simp only [A]; rw [← hf]; exact hξN f)
    have hzz : (fun m => (zN m : Q)) = fun m => ξ (boundedCoeffsX hO m) := funext hzX
    have hw : ∀ i', ∑ I, mz I * ℓ cv (i', I) ^ p ∈ N := fun i' => N.sum_mem fun I _ =>
      N.mul_mem (by rw [hmz, ← hzz]; exact N.prod_mem fun m _ => N.pow_mem (zN m).2 _)
        (N.pow_mem (hℓN _) _)
    have h1 := norm_pow_char_le_norm_sum_monomialEval N zN hz (fun I => ℓ cv (col.1, I)) (fun I => hℓN _) col.2
    rw [hzz] at h1
    refine h1.trans ?_
    have h2 := hT2 (fun i' => ∑ I, mz I * ℓ cv (i', I) ^ p) hw col.1
    rw [hId]; exact h2
  have hiii : ∀ cv : (Fin n → Fin p) × Fin d → Q, (∀ r, cv r ∈ ξ.range) →
      ∀ r, ∃ col, ‖cv r‖ ≤ ‖∑ r', cv r' * A r' col‖ := by
    intro cv hcv r
    choose f hf using hcv
    let F : O := ∑ r, substCoord hO hc (f r) ^ p * monomialMulPowBasis hO bas r.1 r.2
    have hXF : frobeniusRootHom hO hc e hroot ξ F = Xc cv := by
      simp only [F, Xc, map_sum, map_mul, map_pow, frobeniusRootHom_eq_of_eq_subst hO hc e hroot ξ (f _) (substCoord hO hc (f _)) rfl,
        frobeniusRootHom_monomialMulPowBasis hO hc e hroot ξ, hf]
      rfl
    have hG : ∀ J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i, subst c (f (J, i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := fun J =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_subst hc ((hO _).1 (f _).2)) ((hO _).1 (bas i).2)
    have hlow : ‖cv r‖ ^ p ≤ ‖Xc cv‖ := by
      rw [← hf r, hξ, ← hXF, norm_frobeniusRootHom hO hc e hroot ξ hξ, coe_sum_substCoord_pow_mul_eq_seriesPBasisSum hO hc bas f]
      refine (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
        (hort (fun i => (f (r.1, i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (fun i => (hO _).1 (f _).2) r.2) p).trans ?_
      exact Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.supNorm_pow_le_seriesPBasisSum hG r.1
    have : Nonempty (Fin d) := ⟨r.2⟩
    obtain ⟨i0, hi0⟩ := exists_norm_sum_le_norm (fun i' => (∑ I, mz I * ℓ cv (i', I) ^ p) * bL i')
    obtain ⟨I0, hI0⟩ := exists_norm_sum_le_norm (fun I => mz I * ℓ cv (i0, I) ^ p)
    refine ⟨(i0, I0), ?_⟩
    have hup : ‖Xc cv‖ ≤ ‖ℓ cv (i0, I0)‖ ^ p := by
      rw [hId]
      refine hi0.trans ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hbL1 i0)).trans (hI0.trans ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (norm_monomialEval_le_one hz1 I0)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp0).1 (hlow.trans hup)
  choose cc hcc hacc using ha
  let cv : (Fin n → Fin p) × Fin d → Q := fun r => cc r.1 r.2
  have hx : ∑ J, mε J * a J ^ p = Xc cv := by
    simp only [Xc, cv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hacc J, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hx, ← norm_pow, hacc J0, sum_pow_char]
  refine norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun i _ => ?_
  obtain ⟨col, hcol⟩ := exists_norm_le_norm_sum_mul_of_subring ξ.range A (fun r col => hρR _ _ _ _) (fun r col => hρ1 _ _ _ _) hiii cv
    (J0, i)
  rw [mul_pow, norm_mul, norm_pow, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hbL1 i))).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) hcol p).trans (hii cv (fun r => hcc _ _) col)

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

end MonomialEvalNormBound

section LayerCenterDataPerfectBase

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

lemma hasBoundedCoeffs_and_supNorm_eq_of_isVirtualCoordinates {k F P : Type u} [Field k] [Field F] [Algebra k F] [NormedField P] [Algebra k P] {p n : ℕ}
    {η : F →ₐ[k] P} {Φ : F →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (h : F) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Φ h) = ‖η h‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) := ⟨_, hΦ.contr h⟩
  refine ⟨hb, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΦ.contr h)) ?_⟩
  have h0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΦ.const] at h0

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

theorem layerCenterDataExists_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration k p) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) : TaylorCenterDataExists k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hfr hsj hP hJ hsm _ hst E L
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hP.ac
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : IsAlgClosed E.Q := E.big.ac
  obtain ⟨ΦL, c₀, hvc, hrad, hc₀, hlast⟩ := exists_isVirtualCoordinates_extending_seriesMap hSep hVC hFiberExtendsInsep hFV hD0 v ι t G hv hfr hP hsm S
  obtain ⟨e₀, he⟩ := exists_pow_eq_subst_of_isRadicialSubst hrad hP.onto
  set e := max e₀ S.a with he_def
  have hroot := he e (le_max_left _ _)
  have hO := L.O_eq
  have hc := hrad.1
  set ξL := frobeniusRootHom hO hc e hroot L.ξ with hξL
  obtain ⟨d, bas, hbasI, hdec, hort⟩ := hrad.2.2
  let basO : Fin d → L.O := fun i => ⟨bas i, (hO _).2 (hbasI i).hasBoundedCoeffs⟩
  have hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (basO i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1 := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbasI i)
  have hzX : ∀ m, (L.εj m : E.Q) = L.ξ (boundedCoeffsX hO m) := fun m => L.εj_eq m (boundedCoeffsX hO m) rfl
  have hT2 := norm_coeff_le_norm_sum_mul_frobeniusRootHom hO hc e hroot L.ξ L.ξ_iso L.KKj L.O_le L.εj L.opbKj hzX basO hint hort
  have hΦO : ∀ h : K, ΦL h ∈ L.O := fun h => (hO _).2 (hasBoundedCoeffs_and_supNorm_eq_of_isVirtualCoordinates hvc h).1
  have hξLL : ∀ h : K, ξL ⟨ΦL h, hΦO h⟩ = L.η h := by
    intro h
    have hq : h ^ p ^ e ∈ S.M := by
      have hpe : p ^ e = p ^ S.a * p ^ (e - S.a) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
      rw [hpe, pow_mul]
      exact _root_.pow_mem (S.pow_mem h) (p ^ (e - S.a))
    let hM : S.M := ⟨h ^ p ^ e, hq⟩
    have hgO : S.Φ hM ∈ L.O := (hO _).2 ⟨_, S.vc.contr hM⟩
    apply eq_of_pow_char_pow_eq (Q := E.Q) e
    rw [frobeniusRootHom_pow_eq_of_pow_eq_subst hO hc e hroot L.ξ ⟨ΦL h, hΦO h⟩ ⟨S.Φ hM, hgO⟩ (by
      rw [← map_pow]; exact hc₀ hM), L.ξ_L hM ⟨S.Φ hM, hgO⟩ rfl, ← map_pow]
  have hKKj : L.KKj ≤ L.KK := by rw [L.KK_eq]; exact le_sup_left
  have hηKK : ∀ h : K, L.η h ∈ L.KK := fun h => by
    rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩
  have hmem : ∀ f : L.O, ξL f ∈ L.KK := by
    intro f
    obtain ⟨r, a, h, ha, hf⟩ := hlast f ((hO f).1 f.2)
    let aO : Fin r → L.O := fun s => ⟨a s, (hO _).2 (ha s)⟩
    have hfe : f = ∑ s, substCoord hO hc (aO s) * ⟨ΦL (h s), hΦO (h s)⟩ := by
      apply Subtype.ext; rw [hf, AddSubmonoidClass.coe_finset_sum]; rfl
    rw [hfe, map_sum]
    refine L.KK.sum_mem fun s _ => ?_
    rw [map_mul, frobeniusRootHom_eq_of_eq_subst hO hc e hroot L.ξ (aO s) (substCoord hO hc (aO s)) rfl, hξLL]
    exact L.KK.mul_mem (hKKj (L.O_le _)) (hηKK _)
  set bL : Fin d → E.Q := fun i => ξL (basO i) with hbL
  have hSp : ∀ f : L.O, ξL f ∈ spanSet L.KKj bL := frobeniusRootHom_mem_spanSet hO hc e hroot L.ξ L.KKj L.O_le basO hdec
  have h1 : (1 : E.Q) ∈ spanSet L.KKj bL := by have h1' := hSp 1; rwa [map_one] at h1'
  have hmul : ∀ i i', bL i * bL i' ∈ spanSet L.KKj bL := fun i i' => by
    have hm := hSp (basO i * basO i'); rwa [map_mul] at hm
  have hq : ∀ i, bL i ^ p ^ e ∈ L.KKj := fun i => by
    simp only [hbL, hξL, frobeniusRootHom_apply, frobeniusRoot_pow]; exact L.O_le _
  have hKKeq : (L.KK : Set E.Q) = spanSet L.KKj bL := by
    apply Set.Subset.antisymm
    · have hle : L.KK ≤ spanSubfield e h1 hmul hq := by
        rw [L.KK_eq]
        refine sup_le (fun x hx => mem_spanSet_of_mem h1 hx) ?_
        rintro _ ⟨h, rfl⟩
        show L.η h ∈ spanSet L.KKj bL
        rw [← hξLL]; exact hSp _
      exact hle
    · rintro x ⟨cc, hcc, rfl⟩
      exact L.KK.sum_mem fun i _ => L.KK.mul_mem (hKKj (hcc i)) (hmem _)
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hKKmem : ∀ x, x ∈ L.KK ↔ x ∈ spanSet L.KKj bL := fun x => by
    rw [← hKKeq]; rfl
  let ε : Fin n → L.KK := fun m => ⟨ξL (boundedCoeffsX hO m), hmem _⟩
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
    · obtain ⟨a, haSp, hx⟩ := exists_spanSet_eq_sum_monomialEval_mul_pow hO hc e hroot L.ξ L.KKj L.O_le L.εj L.opbKj hzX basO hdec x
        ((hKKmem x).1 x.2)
      refine ⟨fun I => ⟨a I, (hKKmem _).2 (haSp I)⟩, ?_⟩
      apply Subtype.ext
      rw [hx]
      simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, ε]
      rfl
    · have h := norm_pow_le_norm_sum_monomialEval_mul_pow hO hc e hroot L.ξ L.ξ_iso L.KKj L.O_le L.εj L.opbKj hzX basO hint hdec hort hT2
        (fun I => (a I : E.Q)) (fun I => (hKKmem _).1 (a I).2) J
      have e1 : ((∑ I, (∏ m, ε m ^ (I m : ℕ)) * a I ^ p : L.KK) : E.Q) =
          ∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξL (boundedCoeffsX hO m)) I * (a I : E.Q) ^ p := by
        simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, ε]
      calc ‖a J‖ ^ p = ‖(a J : E.Q)‖ ^ p := rfl
        _ ≤ _ := h
        _ = ‖((∑ I, (∏ m, ε m ^ (I m : ℕ)) * a I ^ p : L.KK) : E.Q)‖ := by rw [e1]
    · show ‖ξL (boundedCoeffsX hO m)‖ ≤ 1
      rw [norm_frobeniusRootHom_X hO hc e hroot L.ξ L.ξ_iso m]
  exact ⟨{
    iso := fun h => by
      rw [← hξLL, norm_frobeniusRootHom hO hc e hroot L.ξ L.ξ_iso]; exact (hasBoundedCoeffs_and_supNorm_eq_of_isVirtualCoordinates hvc h).2
    closed := by rw [hKKeq]; exact isClosed_spanSet L.KKj_closed hT2
    ΦL := ΦL
    vc := hvc
    c₀ := c₀
    rad := hrad
    c₀_eq := hc₀
    ξL := ξL
    ξL_iso := norm_frobeniusRootHom hO hc e hroot L.ξ L.ξ_iso
    ξL_mem := hmem
    ξL_c := fun f f' hf => frobeniusRootHom_eq_of_eq_subst hO hc e hroot L.ξ f f' hf
    ξL_L := fun h f hf => by
      have hfe : f = ⟨ΦL h, hΦO h⟩ := Subtype.ext hf
      rw [hfe]; exact hξLL h
    ε := ε
    ε_eq := fun m f hf => by
      have hfe : f = boundedCoeffsX hO m := Subtype.ext hf
      rw [hfe]
    opb := hopb }⟩

end Desingularization.LogResolution.DeckTransformations

end LayerCenterDataPerfectBase
