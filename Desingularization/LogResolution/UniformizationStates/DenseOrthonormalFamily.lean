module

public import Desingularization.LogResolution.UniformizationStates.PullbackPolynomial
public import Desingularization.CompleteValuedFields.AmalgamationDefs

@[expose] public section

section ClosureAdjoinRangeMap

open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] (ι : M →+* Ω) {K' : Subfield M} {e : ℕ} {s : Fin e → M}

theorem map_mem_adjoinRange {x : M} (hx : x ∈ K' ⊔ Subfield.closure (Set.range s)) :
    ι x ∈ adjoinRange (K'.map ι) (fun i => ι (s i)) := by
  have h : K' ⊔ Subfield.closure (Set.range s) ≤ (adjoinRange (K'.map ι) (fun i => ι (s i))).comap ι := by
    refine sup_le (fun y hy => le_sup_left (a := K'.map ι) (Subfield.mem_map.2 ⟨y, hy, rfl⟩)) ?_
    rw [Subfield.closure_le]
    rintro _ ⟨i, rfl⟩
    exact le_sup_right (a := K'.map ι) (Subfield.subset_closure ⟨i, rfl⟩)
  exact h hx

theorem exists_map_eq_of_mem_adjoinRange {y : Ω} (hy : y ∈ adjoinRange (K'.map ι) (fun i => ι (s i))) :
    ∃ x ∈ K' ⊔ Subfield.closure (Set.range s), ι x = y := by
  have h : adjoinRange (K'.map ι) (fun i => ι (s i)) ≤ (K' ⊔ Subfield.closure (Set.range s)).map ι := by
    refine sup_le (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      exact Subfield.mem_map.2 ⟨y, le_sup_left (a := K') hy, rfl⟩) ?_
    rw [Subfield.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subfield.mem_map.2 ⟨s i, le_sup_right (a := K') (Subfield.subset_closure ⟨i, rfl⟩), rfl⟩
  exact Subfield.mem_map.1 (h hy)

theorem isSeparable_map {θ : M} (hsep : IsSeparable (K' ⊔ Subfield.closure (Set.range s) : Subfield M) θ) :
    IsSeparable (closureAdjoinRange (K'.map ι) (fun i => ι (s i))) (ι θ) := by
  set E := (K' ⊔ Subfield.closure (Set.range s) : Subfield M)
  set Kc := closureAdjoinRange (K'.map ι) (fun i => ι (s i))
  let ψ : E →+* Kc :=
    { toFun := fun x => ⟨ι x, adjoinRange_le_closureAdjoinRange (map_mem_adjoinRange ι x.2)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hq : ((minpoly E θ).map ψ).Separable :=
    Polynomial.Separable.map (show (minpoly E θ).Separable from hsep)
  have hev : aeval (ι θ) ((minpoly E θ).map ψ) = 0 := by
    have h0 := minpoly.aeval E θ
    have h1 : aeval (ι θ) ((minpoly E θ).map ψ) = ι (aeval θ (minpoly E θ)) := by
      rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
      rfl
    rw [h1, h0, map_zero]
  exact hq.of_dvd (minpoly.dvd Kc (ι θ) hev)

theorem sup_closure_range_le_sup_closure_insert {θ : M} {F : Subfield M} (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s))) :
    K' ⊔ Subfield.closure (Set.range s) ≤ F := by
  rw [hF]; exact sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) _

theorem mem_sup_closure_insert {θ : M} {F : Subfield M} (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s))) :
    θ ∈ F := by
  rw [hF]; exact le_sup_right (a := K') (Subfield.subset_closure (Set.mem_insert _ _))

theorem map_mem_adjoin_closureAdjoinRange {θ : M} {F : Subfield M} (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s)))
    {x : M} (hx : x ∈ F) : ι x ∈ (closureAdjoinRange (K'.map ι) (fun i => ι (s i)))⟮ι θ⟯ := by
  set Kc := closureAdjoinRange (K'.map ι) (fun i => ι (s i))
  have h : F ≤ ((Kc⟮ι θ⟯).toSubfield).comap ι := by
    rw [hF]
    refine sup_le (fun y hy => ?_) ?_
    · exact IntermediateField.algebraMap_mem (Kc⟮ι θ⟯)
        (⟨ι y, le_closureAdjoinRange (Subfield.mem_map.2 ⟨y, hy, rfl⟩)⟩ : Kc)
    · rw [Subfield.closure_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact mem_adjoin_simple_self Kc (ι _)
      · exact IntermediateField.algebraMap_mem (Kc⟮ι θ⟯) (⟨ι (s i), apply_mem_closureAdjoinRange i⟩ : Kc)
  exact h hx

theorem exists_norm_sub_map_lt (hι : ∀ x, ‖ι x‖ = ‖x‖) {θ : M} {F : Subfield M}
    (hF : F = K' ⊔ Subfield.closure (insert θ (Set.range s)))
    (hint : IsIntegral (closureAdjoinRange (K'.map ι) (fun i => ι (s i))) (ι θ)) {z : Ω}
    (hz : z ∈ (closureAdjoinRange (K'.map ι) (fun i => ι (s i)))⟮ι θ⟯) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ F, ‖z - ι x‖ < ε := by
  classical
  set Kc := closureAdjoinRange (K'.map ι) (fun i => ι (s i))
  have hz' : z ∈ (Kc⟮ι θ⟯).toSubalgebra := hz
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨P, rfl⟩ := hz'
  set N := P.natDegree
  set B := (max 1 ‖ι θ‖) ^ N
  have hB : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  set δ := ε / (2 * B)
  have hδ : 0 < δ := by positivity
  have happ : ∀ k : ℕ, ∃ x ∈ K' ⊔ Subfield.closure (Set.range s),
      ‖((P.coeff k : Kc) : Ω) - ι x‖ < δ := by
    intro k
    obtain ⟨y, hy, hyd⟩ := exists_mem_adjoinRange_norm_sub_lt (P.coeff k).2 hδ
    obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_mem_adjoinRange ι hy
    exact ⟨x, hx, hyd⟩
  choose ex hex hexd using happ
  refine ⟨∑ k ∈ Finset.range (N + 1), ex k * θ ^ k, sum_mem fun k _ =>
    mul_mem (sup_closure_range_le_sup_closure_insert hF (hex k)) (pow_mem (mem_sup_closure_insert hF) _), ?_⟩
  have hz2 : (aeval (ι θ)).toRingHom P =
      ∑ k ∈ Finset.range (N + 1), ((P.coeff k : Kc) : Ω) * (ι θ) ^ k := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]; rfl
  rw [hz2, map_sum, ← Finset.sum_sub_distrib]
  have hbound : ∀ k ∈ Finset.range (N + 1),
      ‖((P.coeff k : Kc) : Ω) * (ι θ) ^ k - ι (ex k * θ ^ k)‖ ≤ δ * B := by
    intro k hk
    rw [map_mul, map_pow, ← sub_mul, norm_mul, norm_pow]
    refine mul_le_mul (hexd k).le ?_ (by positivity) hδ.le
    calc ‖ι θ‖ ^ k ≤ (max 1 ‖ι θ‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ B := pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  refine lt_of_le_of_lt
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hbound) ?_
  have hδB : δ * B = ε / 2 := by simp only [δ]; field_simp
  rw [hδB]; linarith

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end ClosureAdjoinRangeMap

open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

open Desingularization.LogResolution.AlgClosedValuedFields.ClosureOfAdjoinRange

theorem existsDenseOrthonormalFamily_of_existsIsometricCompleteAlgClosed {p : ℕ} [Fact p.Prime] (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hI : CoordinateDegreeBoundOfIntegral.{u} p) : ExistsDenseOrthonormalFamily.{u} p := by
  classical
  intro M _ _ _ K' F K1 hsph honto j e u s θ hAlmostOrthogonalPBasis hG hs1 hsep hF hK1
  obtain ⟨Ω, iNF, iU, iC, iAC, ι, hι⟩ := hA M
  haveI : CharP Ω p := charP_of_injective_ringHom ι.injective p
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set K₀ := K'.map ι
  set sΩ : Fin e → Ω := fun i => ι (s i)
  let g : K' → K₀ := fun x => ⟨ι x, Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩
  have hsph0 : Desingularization.AbsorbingWords.SphericallyComplete K₀ := sphericallyComplete_of_isometry_of_surjective g
    (fun x y => by
      change dist (ι x) (ι y) = dist (x : M) y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hι])
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩) hsph
  have honto0 : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := honto r hr
    exact ⟨ι x, Subfield.mem_map.2 ⟨x, hx, rfl⟩, by rw [hι, hxr]⟩
  set uΩ : Fin j → Ω := fun i => ι (u i)
  have hu : ∀ i, uΩ i ∈ K₀ := fun i => Subfield.mem_map.2 ⟨u i, (u i).2, rfl⟩
  have hu1 : ∀ i, ‖uΩ i‖ ≤ 1 := fun i => by
    rw [hι]; exact ((hAlmostOrthogonalPBasis.2 0 (fun _ => ⟨0, hp0⟩)).2 i)
  have hsumι : ∀ a : (Fin j → Fin p) → K',
      ι ((∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p : K') : M) = ∑ I, (∏ m, uΩ m ^ (I m : ℕ)) * ι (a I) ^ p := by
    intro a
    have := map_sum (ι.comp K'.subtype) (fun I => (∏ m, u m ^ (I m : ℕ)) * a I ^ p) Finset.univ
    simp only [RingHom.coe_comp, Function.comp_apply, Subfield.coe_subtype, map_mul, map_pow,
      map_prod] at this
    rw [this]
  have hpb1 : ∀ x ∈ K₀, ∃ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) ∧
      x = ∑ I, (∏ i, uΩ i ^ (I i : ℕ)) * a I ^ p := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨a, ha⟩ := hAlmostOrthogonalPBasis.1 ⟨x₀, hx₀⟩
    refine ⟨fun I => ι (a I), fun I => Subfield.mem_map.2 ⟨a I, (a I).2, rfl⟩, ?_⟩
    rw [← hsumι, ← ha]
  have hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, uΩ i ^ (I i : ℕ)) * a I ^ p‖ := by
    intro a ha J
    choose a₀ ha₀ hια using fun I => Subfield.mem_map.1 (ha I)
    have h := (hAlmostOrthogonalPBasis.2 (fun I => ⟨a₀ I, ha₀ I⟩) J).1
    have e1 : a = fun I => ι (((⟨a₀ I, ha₀ I⟩ : K') : M)) := funext fun I => (hια I).symm
    rw [e1, ← hsumι, hι, hι]
    exact h
  have hGΩ : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I,
      ‖G.coeff I‖ ≤ ‖MvPolynomial.eval sΩ G‖ := by
    intro G hGK I
    obtain ⟨h1, h2⟩ := coeff_pullbackPolynomial_mem_and_map_eq ι K' G hGK
    rw [← h2, MvPolynomial.coeff_map, hι, eval_map_eq_apply_eval ι s, hι]
    exact hG _ h1 I
  have hs1Ω : ∀ i, ‖sΩ i‖ ≤ 1 := fun i => by simp only [sΩ]; rw [hι]; exact hs1 i
  have hsepΩ := isSeparable_map ι hsep
  obtain ⟨f, z, hz, hprop⟩ := exists_residually_independent_basis_adjoin_of_isSeparable p hI hsph0 honto0 uΩ hu hu1 hpb1 hpb2 hGΩ hs1Ω hsepΩ
  set Kc := closureAdjoinRange K₀ sΩ
  have hint : IsIntegral Kc (ι θ) := hsepΩ.isIntegral
  have hβ : ∀ i, ∃ x ∈ F, ‖z i - ι x‖ < 1 := fun i => exists_norm_sub_map_lt ι hι hF hint (hz i).1 one_pos
  choose β hβF hβd using hβ
  set y : Fin f → Ω := fun i => ι (β i)
  have hyK : ∀ i, y i ∈ Kc⟮ι θ⟯ := fun i => map_mem_adjoin_closureAdjoinRange ι hF (hβF i)
  have hyz : ∀ i, ‖y i - z i‖ < 1 := fun i => by rw [← norm_neg, neg_sub]; exact hβd i
  obtain ⟨hON, hSpans⟩ := hprop y (fun i => ⟨hyK i, hyz i⟩)
  have hβ1 : ∀ i, ‖β i‖ ≤ 1 := fun i => by
    rw [← hι]
    have e1 : y i = (y i - z i) + z i := by ring
    calc ‖ι (β i)‖ = ‖y i‖ := rfl
      _ = ‖(y i - z i) + z i‖ := by rw [← e1]
      _ ≤ max ‖y i - z i‖ ‖z i‖ := norm_add_le_max _ _
      _ ≤ 1 := max_le (hyz i).le (hz i).2.le
  let ψK : K' →+* K₀ :=
    { toFun := g
      map_one' := Subtype.ext (by simp [g])
      map_mul' := fun a b => Subtype.ext (by simp [g])
      map_zero' := Subtype.ext (by simp [g])
      map_add' := fun a b => Subtype.ext (by simp [g]) }
  have haev : ∀ a : MvPolynomial (Fin e) K',
      MvPolynomial.aeval sΩ (MvPolynomial.map ψK a) = ι (MvPolynomial.aeval s a) := by
    intro a
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left]
    rfl
  refine ⟨f, β, hβF, fun i => ⟨?_, hβ1 i⟩, ?_, ?_⟩
  · show β i ∈ (K1 : Set M); rw [hK1]; exact subset_closure (hβF i)
  · intro a i I
    have h0 := hON (fun k => MvPolynomial.map ψK (a k)) i I
    rw [MvPolynomial.coeff_map] at h0
    simp only [haev] at h0
    have e2 : ∑ k, y k * ι (MvPolynomial.aeval s (a k)) =
        ι (∑ k, β k * MvPolynomial.aeval s (a k)) := by
      simp [y, map_sum, map_mul]
    rw [e2, hι] at h0
    have e3 : ‖((ψK ((a i).coeff I) : K₀) : Ω)‖ = ‖(((a i).coeff I : K') : M)‖ := hι _
    rw [e3] at h0
    exact h0
  · intro x hx ε hε
    have hx' : x ∈ closure (F : Set M) := by rw [← hK1]; exact hx
    obtain ⟨x', hx'F, hxx'⟩ := Metric.mem_closure_iff.1 hx' (ε / 2) (by positivity)
    obtain ⟨c, hc⟩ := hSpans (ι x') (map_mem_adjoin_closureAdjoinRange ι hF hx'F)
    have happ : ∀ i, ∃ e₀ ∈ K' ⊔ Subfield.closure (Set.range s), ‖((c i : Kc) : Ω) - ι e₀‖ < ε / 4 := by
      intro i
      obtain ⟨y0, hy0, hd⟩ := exists_mem_adjoinRange_norm_sub_lt (c i).2 (by positivity : (0 : ℝ) < ε / 4)
      obtain ⟨e₀, he₀, rfl⟩ := exists_map_eq_of_mem_adjoinRange ι hy0
      exact ⟨e₀, he₀, hd⟩
    choose ev hev hevd using happ
    obtain ⟨a, h, hh, hab⟩ := ApproximateSpan.exists_common_denominator_norm_eq_one ev
      (fun i => ApproximateSpan.sup_closure_range_le_unitFractionField hG hs1 (hev i))
    refine ⟨a, h, hh, ?_⟩
    have hsum : ∑ i, β i * MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h = ∑ i, β i * ev i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hab i, mul_div_assoc]
    rw [hsum]
    have h2 : ‖x' - ∑ i, β i * ev i‖ ≤ ε / 4 := by
      rw [← hι, map_sub, hc, map_sum, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      have e4 : ((c i : Kc) : Ω) * y i - ι (β i * ev i) = (((c i : Kc) : Ω) - ι (ev i)) * y i := by
        simp only [y, map_mul]; ring
      rw [e4, norm_mul]
      have hy1 : ‖y i‖ ≤ 1 := by simp only [y]; rw [hι]; exact hβ1 i
      calc ‖((c i : Kc) : Ω) - ι (ev i)‖ * ‖y i‖ ≤ ε / 4 * 1 :=
            mul_le_mul (hevd i).le hy1 (norm_nonneg _) (by positivity)
        _ = ε / 4 := mul_one _
    have h1 : ‖x - x'‖ < ε / 2 := by rw [← dist_eq_norm]; exact hxx'
    have e5 : x - ∑ i, β i * ev i = (x - x') + (x' - ∑ i, β i * ev i) := by ring
    rw [e5]
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (by linarith) (by linarith))

end Desingularization.LogResolution.AlgClosedValuedFields
