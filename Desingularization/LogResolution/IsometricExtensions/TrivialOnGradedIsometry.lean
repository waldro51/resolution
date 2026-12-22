module

public import Desingularization.LogResolution.IsometricExtensions.SphericallyCompleteOrthonormalFamily
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.SetTheory.Cardinal.Subfield

@[expose] public section

section PowerSeriesCardinality

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

theorem infinite_finsupp_fin {m : ℕ} (hm : 0 < m) : Infinite (Fin m →₀ ℕ) :=
  Infinite.of_injective (fun n : ℕ => Finsupp.single (⟨0, hm⟩ : Fin m) n)
    (fun a b h => by simpa using congrArg (fun f : Fin m →₀ ℕ => f ⟨0, hm⟩) h)

theorem mk_nat_arrow_prod_le_mk_mvPowerSeries {m : ℕ} (hm : 0 < m) (P : Type u) :
    Cardinal.mk (ℕ → MvPowerSeries (Fin m) P × MvPowerSeries (Fin m) P) ≤
      Cardinal.mk (MvPowerSeries (Fin m) P) := by
  have := infinite_finsupp_fin hm
  have hD : Cardinal.mk (Fin m →₀ ℕ) = Cardinal.mk ((ℕ × Bool) × (Fin m →₀ ℕ)) := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_eq_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.1 hD
  let e1 : (ℕ → MvPowerSeries (Fin m) P × MvPowerSeries (Fin m) P) ≃
      ((ℕ × Bool) → MvPowerSeries (Fin m) P) :=
    (Equiv.arrowCongr (Equiv.refl ℕ)
      (Equiv.boolArrowEquivProd (MvPowerSeries (Fin m) P)).symm).trans
      (Equiv.curry ℕ Bool (MvPowerSeries (Fin m) P)).symm
  let e2 : ((ℕ × Bool) → MvPowerSeries (Fin m) P) ≃ ((ℕ × Bool) × (Fin m →₀ ℕ) → P) :=
    (Equiv.curry (ℕ × Bool) (Fin m →₀ ℕ) P).symm
  let e3 : ((ℕ × Bool) × (Fin m →₀ ℕ) → P) ≃ MvPowerSeries (Fin m) P :=
    Equiv.arrowCongr e.symm (Equiv.refl P)
  exact (Cardinal.mk_congr (e1.trans (e2.trans e3))).le

theorem mk_field_le_mk_mvPowerSeries {p m : ℕ} {P : Type u} [NormedField P] (hm : 0 < m) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) :
    Cardinal.mk G.E ≤ Cardinal.mk (MvPowerSeries (Fin m) P) := by
  have hc : ∀ (x : G.E) (n : ℕ), ∃ ab : G.O × G.O,
      ‖x - G.ψ ab.1 / G.ψ ab.2‖ < 1 / ((n : ℝ) + 1) := by
    intro x n
    obtain ⟨a, b, h⟩ := G.dense x (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(a, b), h⟩
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
    have h1 := hf x n
    have h2 := hf y n
    rw [hxy] at h1
    have h3 := norm_sub_le_norm_sub_add_norm_sub x (G.ψ (f y n).1 / G.ψ (f y n).2) y
    rw [norm_sub_rev (G.ψ (f y n).1 / G.ψ (f y n).2) y] at h3
    linarith
  let g : (ℕ → G.O × G.O) → (ℕ → MvPowerSeries (Fin m) P × MvPowerSeries (Fin m) P) :=
    fun s n => (((s n).1 : MvPowerSeries (Fin m) P), ((s n).2 : MvPowerSeries (Fin m) P))
  have hg : Function.Injective g := by
    intro s t h
    funext n
    have hn := congrFun h n
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hn)) (Subtype.ext (congrArg Prod.snd hn))
  exact (Cardinal.mk_le_of_injective hinj).trans
    ((Cardinal.mk_le_of_injective hg).trans (mk_nat_arrow_prod_le_mk_mvPowerSeries hm P))

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end PowerSeriesCardinality

section TrivialOnGradedAutomorphism

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

theorem exists_algEquiv_trivialOnGraded_comp_eq {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q]
    [IsUltrametricDist Q] [Algebra k Q] [IsAlgClosed Q] (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (η₀ η₁ : L →ₐ[k] Q)
    (hnear : ∀ h : L, h ≠ 0 → ‖η₁ h - η₀ h‖ < ‖η₀ h‖) :
    ∃ g : Q ≃ₐ[k] Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h, g (η₀ h) = η₁ h := by
  classical
  set f₀ : L →+* Q := η₀.toRingHom with hf₀
  have hinj : Function.Injective f₀.rangeRestrictField := by
    intro a b hab
    have := congrArg (fun x : f₀.fieldRange => (x : Q)) hab
    exact f₀.injective this
  have hsurj : Function.Surjective f₀.rangeRestrictField := by
    rintro ⟨x, hx⟩
    obtain ⟨h, rfl⟩ := RingHom.mem_fieldRange.1 hx
    exact ⟨h, rfl⟩
  set e : L ≃+* f₀.fieldRange := RingEquiv.ofBijective f₀.rangeRestrictField ⟨hinj, hsurj⟩ with he
  have he_coe : ∀ h, ((e h : f₀.fieldRange) : Q) = η₀ h := fun h => rfl
  set σ : f₀.fieldRange →+* Q := η₁.toRingHom.comp e.symm.toRingHom with hσ
  have hσx : ∀ x : f₀.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : Q)‖ := by
    intro x hx
    obtain ⟨h, rfl⟩ := e.surjective x
    have hh : h ≠ 0 := by rintro rfl; exact hx (map_zero e)
    have : σ (e h) = η₁ h := by simp [σ]
    rw [this, he_coe]
    exact hnear h hh
  obtain ⟨ρ, hρ1, hρ2⟩ := hSmallEmbeddingExtends Q hsph f₀.fieldRange σ hσx
  have hρη : ∀ h, ρ (η₀ h) = η₁ h := by
    intro h
    have := hρ2 (e h)
    rw [he_coe] at this
    rw [this, hσ]
    show η₁ (e.symm (e h)) = η₁ h
    rw [RingEquiv.symm_apply_apply]
  let g : Q ≃ₐ[k] Q := AlgEquiv.ofCommutes (e := ρ) fun c => by
    rw [← η₀.commutes c, hρη, η₁.commutes]
    exact (η₀.commutes c).symm
  exact ⟨g, fun a ha => hρ1 a ha, hρη⟩

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end TrivialOnGradedAutomorphism

section IsometricRingHomExtension

open scoped NNReal Cardinal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

theorem exists_isometric_ringHom_extending_norm_le {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
    [IsUltrametricDist Q] (hP : IsMaximalValuedField P) (hQ : IsMaximalValuedField Q) (hTM : TensorNormMultiplicative.{u}) (hUE : SmallExtensionEmbeds.{u})
    (E : Type u) [NormedField E] [IsUltrametricDist E] (iE : P →+* E) (hiE : IsIsometric iE)
    (i : P →+* Q) (hi : IsIsometric i) {d : ℕ} (x : Fin d → E)
    (hx : ∀ (c : Fin d → P) s, ‖c s‖ ≤ ‖∑ s', iE (c s') * x s'‖)
    (c' : Fin d → Q) (κ : Cardinal.{u}) (hEκ : #E ≤ κ) (hPκ : #P ≤ κ) (hωκ : ℵ₀ ≤ κ)
    (hκ : κ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) :
    ∃ ξ : E →+* Q, IsIsometric ξ ∧ (∀ c, ξ (iE c) = i c) ∧
      ∀ s, ‖c' s‖ ≤ ‖∑ s', c' s' * ξ (x s')‖ := by
  classical
  set N : Subfield Q := Subfield.closure (Set.range i ∪ Set.range c') with hN
  let j : P →+* N := i.codRestrict N fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hj : IsIsometric j := fun c => hi c
  obtain ⟨H, _, _, a, b, ha, hb, hab, hcard, horth⟩ := hTM P E N iE j hP hiE hj
  have hNκ : #N ≤ κ := by
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ hωκ)
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hωκ ?_ ?_)
    · exact Cardinal.mk_range_le.trans hPκ
    · exact (Set.finite_range c').lt_aleph0.le.trans hωκ
  have hHκ : #H ≤ κ := hcard.trans (max_le hωκ (max_le hEκ hNκ))
  obtain ⟨ι, hι, hιb⟩ := hUE Q hQ N H N.subtype b (fun x => rfl) hb (hωκ.trans_lt hκ)
    (hHκ.trans_lt hκ)
  refine ⟨ι.comp a, fun y => by simp [hι (a y), ha y], fun c => ?_, fun s => ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hab, hιb]; rfl
  · let cN : Fin d → N := fun s => ⟨c' s, Subfield.subset_closure (Or.inr ⟨s, rfl⟩)⟩
    have h1 := horth d x hx cN s
    have h2 : ‖∑ s', b (cN s') * a (x s')‖ = ‖∑ s', c' s' * (ι.comp a) (x s')‖ := by
      rw [← hι, map_sum]
      simp only [map_mul, hιb, RingHom.coe_comp, Function.comp_apply]
      rfl
    rw [h2] at h1
    exact h1

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end IsometricRingHomExtension

section TaylorSupNormIdentity

open scoped NNReal Cardinal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

lemma coeffNormLe_det {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (MvPowerSeries σ F)) (hA : ∀ a b, CoeffNormLe 1 (A a b)) : CoeffNormLe 1 A.det := by
  rw [Matrix.det_apply]
  refine coeffNormLe_sum _ zero_le_one _ fun τ _ => ?_
  have hp : CoeffNormLe 1 (∏ i, A (τ i) i) := coeffNormLe_prod _ _ fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact hp.neg

lemma sum_smul_sum_smul_eq {Q M : Type*} [Field Q] [AddCommGroup M] [Module Q M] {r d : ℕ} (c : Fin r → Q)
    (D : Fin r → Fin d → Q) (T : Fin d → M) :
    ∑ s, c s • ∑ b, D s b • T b = ∑ b, (∑ s, c s * D s b) • T b := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

section
variable {k L P Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ}
  [NormedField Q] [IsUltrametricDist Q]

theorem supNorm_sum_smul_taylor_eq_supNorm_map (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) [CharP G.E p]
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hΨb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ)
    (i : P →+* Q) (hi : IsIsometric i) (ξ : G.E →+* Q) (hξ : IsIsometric ξ)
    (hξc : ∀ c, ξ (G.ψ (algebraMap P G.O c)) = i c)
    (Ψ₁ : L → MvPowerSeries (Fin m) Q)
    (hΨ₁ : ∀ h I, coeff I (Ψ₁ h) = ξ (coeff I (G.taylor (G.ψ ⟨Ψ h, (G.O_eq _).2 (hΨb h)⟩))))
    {r₀ : ℕ} (c₀ : Fin r₀ → Q) (h₀ : Fin r₀ → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c₀ s • Ψ₁ (h₀ s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c₀ s • map i (Ψ (h₀ s))) := by
  classical
  obtain ⟨d, y'', D, -, h1, ho, hD⟩ := exists_orthonormal_family_of_sphericallyComplete hsph hon G.O G.O_eq G.E G.ψ G.iso (spanRange Ψ) hAtt
    (fun s => Ψ (h₀ s)) (fun s => Submodule.subset_span ⟨h₀ s, rfl⟩) (fun s => hΨb _)
  let yO : Fin d → G.O := fun b => ⟨y'' b, (G.O_eq _).2 ⟨1, h1 b⟩⟩
  let T : Fin d → MvPowerSeries (Fin m) Q := fun b => map ξ (G.taylor (G.ψ (yO b)))
  have hΨ₁D : ∀ s, Ψ₁ (h₀ s) = ∑ b, i (D s b) • T b := by
    intro s
    have hO : (⟨Ψ (h₀ s), (G.O_eq _).2 (hΨb (h₀ s))⟩ : G.O) = ∑ b, D s b • yO b := by
      apply Subtype.ext
      show Ψ (h₀ s) = ((∑ b, D s b • yO b : G.O) : MvPowerSeries (Fin m) P)
      rw [hD s]
      simp [yO]
    ext I
    rw [hΨ₁, hO]
    simp only [map_sum, coeff_smul, T, coeff_map]
    simp only [Algebra.smul_def, map_mul, apply_algebraMap_eq_C (p := p) G.ψ G.taylor G.constantCoeff_taylor, coeff_C_mul, hξc]
  have hΨ'D : ∀ s, map i (Ψ (h₀ s)) = ∑ b, i (D s b) • map i (y'' b) := by
    intro s
    rw [hD s]
    ext I
    simp [coeff_map, map_sum]
  simp only [hΨ₁D, hΨ'D]
  rw [sum_smul_sum_smul_eq, sum_smul_sum_smul_eq]
  have hT1 : ∀ b J, ‖coeff J (T b)‖ ≤ 1 := by
    intro b J
    simp only [T, coeff_map]
    rw [hξ]
    refine (G.norm_coeff_taylor_le _ J).trans ?_
    rw [G.iso]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (h1 b)
  have hy1 : ∀ b J, ‖coeff J (map i (y'' b))‖ ≤ 1 := by
    intro b J; rw [coeff_map, hi]; exact h1 b J
  obtain ⟨I, hI⟩ := exists_norm_det_coeffMinor_eq_one d y'' h1 ho
  obtain ⟨N, hN⟩ := exists_forall_lt_pow (p := p) I
  let Δ : Matrix (Fin d) (Fin d) G.O := Matrix.of fun a b => taylorCoeff G.O_eq G.u N (yO b) (I a)
  have hTcoef : ∀ a b, coeff (I a) (T b) = ξ (G.ψ (Δ a b)) := by
    intro a b
    simp only [T, coeff_map]
    rw [coeff_taylor_apply_eq_taylorCoeff (hO := G.O_eq) G.u_eq G.ψ G.taylor G.constantCoeff_taylor G.taylor_coordinate N (yO b) (I a) (hN a)]
    rfl
  have hdetT : ‖(coeffMinor T I).det‖ = 1 := by
    have hmin : coeffMinor T I = ξ.mapMatrix (G.ψ.mapMatrix Δ) := by
      ext a b; simp [coeffMinor, hTcoef]
    rw [hmin, ← RingHom.map_det, ← RingHom.map_det, hξ, G.iso]
    have hcoe : ((Δ.det : G.O) : MvPowerSeries (Fin m) P) =
        ((G.O.val : G.O →+* MvPowerSeries (Fin m) P).mapMatrix Δ).det := by
      rw [← RingHom.map_det]; rfl
    rw [hcoe]
    have hcb : CoeffNormLe 1 ((G.O.val : G.O →+* MvPowerSeries (Fin m) P).mapMatrix Δ).det :=
      coeffNormLe_det _ fun a b => coeffNormLe_taylorCoeff (hO := G.O_eq) G.u_eq N (yO b) (h1 b) (I a)
    have hcc : constantCoeff ((G.O.val : G.O →+* MvPowerSeries (Fin m) P).mapMatrix Δ).det =
        (coeffMinor y'' I).det := by
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coeffMinor, Matrix.of_apply, Δ]
      exact constantCoeff_taylorCoeff (hO := G.O_eq) G.u_eq N (yO b) (I a) (hN a)
    apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hcb)
    rw [← hI, ← hcc, ← coeff_zero_eq_constantCoeff_apply]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hcb.hasBoundedCoeffs 0
  refine supNorm_sum_smul_eq_of_orthonormal T (fun b => map i (y'' b)) hT1 hy1 ?_ (exists_norm_le_coeff_sum_map_of_isometry i hi y'' h1 ho) _
  intro c b
  obtain ⟨a, ha⟩ := exists_norm_le_coeff_sum_of_norm_det_eq_one T I (fun a b => hT1 b (I a)) hdetT c b
  exact ⟨I a, ha⟩

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end TaylorSupNormIdentity

section TrivialOnGradedIsometry

open scoped NNReal Cardinal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

lemma isIsometric_of_trivialOnGraded {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
    (g : Q ≃ₐ[k] Q) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : IsIsometric g := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have h := hg x hx
    have e : g x = x + (g x - x) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

section
variable {k L P Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P]
  [NormedField Q] [Algebra k Q] {m : ℕ}

lemma map_smul (i : P →+* Q) (c : P) (f : MvPowerSeries (Fin m) P) :
    map i (c • f) = i c • map i f := by
  ext I
  simp [coeff_map, coeff_smul]

lemma map_mem_spanRange (i : P →ₐ[k] Q) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q) (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h))
    {z : MvPowerSeries (Fin m) P} (hz : z ∈ spanRange Ψ) : map (i : P →+* Q) z ∈ spanRange Ψ' := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [← hΨ']
    exact Submodule.subset_span ⟨h, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

lemma C_mem_spanRange (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (a : P) : (C a : MvPowerSeries (Fin m) P) ∈ spanRange Ψ := by
  have : (C a : MvPowerSeries (Fin m) P) = a • Ψ 1 := by
    rw [map_one]
    ext I
    simp [coeff_C, coeff_one, coeff_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

variable [IsUltrametricDist P]

lemma supNorm_sub_C_lt_norm {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hctr : IsContractingPolydisc B η Ψ) (hAtt : SupNormAttained Ψ) (hCC : NormCoeffLt η Ψ) {h : L} (hh : h ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h - C (η h)) < ‖η h‖ := by
  classical
  have hη : η h ≠ 0 := by
    intro h0
    apply hh
    exact (η : L →+* P).injective (by rw [map_zero]; exact h0)
  have hmem : Ψ h - C (η h) ∈ spanRange Ψ := sub_mem (Submodule.subset_span ⟨h, rfl⟩) (C_mem_spanRange Ψ _)
  obtain ⟨I, hI⟩ := hAtt _ hmem
  rw [← hI]
  by_cases hI0 : I = 0
  · subst hI0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, hctr.const, coeff_zero_C, sub_self, norm_zero]
    exact norm_pos_iff.2 hη
  · rw [map_sub, coeff_C, if_neg hI0, sub_zero]
    exact hCC h hh I hI0

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end TrivialOnGradedIsometry
