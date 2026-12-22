module

public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConditions
public import Desingularization.LogResolution.IsometricExtensions.ProjectiveTensorNorm
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem

@[expose] public section

section TensorSpectrumIntegralBound

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumPoints

theorem eq_of_le_of_eq_on_isIntegral {A D : Type*} [CommRing A] [CommRing D] [IsDomain D] [Nontrivial A]
    (f : A →+* D) (hf : f.IsIntegral) (y τ : D → ℝ) (hy0 : ∀ z, 0 ≤ y z) (hτ0 : ∀ z, 0 ≤ τ z)
    (hy : ∀ a b, y (a * b) = y a * y b) (hτ : ∀ a b, τ (a * b) = τ a * τ b)
    (hle : ∀ z, y z ≤ τ z) (hA : ∀ a, y (f a) = τ (f a)) (hpos : ∀ a, a ≠ 0 → 0 < τ (f a)) :
    y = τ := by
  funext h
  by_cases h0 : h = 0
  · subst h0
    have := hA 0
    rwa [map_zero] at this
  letI := f.toAlgebra
  have hint : IsIntegral A h := hf h
  have hne := Ideal.comap_ne_bot_of_integral_mem (I := Ideal.span {h}) h0
    (Ideal.subset_span rfl) hint
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hne
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at ha
  obtain ⟨h', hh'⟩ := ha
  have hfa : f a = h' * h := hh'.symm
  have e1 : y (f a) = y h' * y h := by rw [hfa, hy]
  have e2 : τ (f a) = τ h' * τ h := by rw [hfa, hτ]
  have hp := hpos a ha0
  have hτ' : 0 < τ h' := by
    rcases (hτ0 h').lt_or_eq with h1 | h1
    · exact h1
    · rw [e2, ← h1, zero_mul] at hp
      exact absurd hp (lt_irrefl 0)
  refine le_antisymm (hle h) ?_
  by_contra hlt
  push Not at hlt
  have hlt' : y (f a) < τ (f a) := by
    rw [e1, e2]
    calc y h' * y h ≤ τ h' * y h := mul_le_mul_of_nonneg_right (hle h') (hy0 h)
      _ < τ h' * τ h := mul_lt_mul_of_pos_left hlt hτ'
  rw [hA a] at hlt'
  exact lt_irrefl _ hlt'

section
variable {C M N' : Type u} [Field C] [NormedField M] [NormedField N'] [Algebra C M] [Algebra C N']

theorem apply_zero_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') : x 0 = 0 := by
  have := hx.2.2 0 0
  rw [TensorProduct.zero_tmul] at this
  simpa using this

theorem apply_one_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') : x 1 = 1 := by
  have := hx.2.2 1 1
  rw [Algebra.TensorProduct.one_def]
  simpa using this

theorem nonneg_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') (z : M ⊗[C] N') : 0 ≤ x z := by
  have hm : x (-z) = x z := by
    have h1 : -z = ((-1 : M) ⊗ₜ[C] (1 : N')) * z := by
      rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def]
      simp
    rw [h1, hx.1, hx.2.2]
    simp
  have key := hx.2.1 z (-z)
  rw [add_neg_cancel, apply_zero_of_mem_tensorSpectrum hx, hm, max_self] at key
  exact key

theorem apply_sum_tmul_le_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') {d : ℕ} (m : Fin d → M) (c : Fin d → N')
    (hc : ∀ r, ‖c r‖ ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hm : ∀ r, ‖m r‖ ≤ R) :
    x (∑ r, m r ⊗ₜ[C] c r) ≤ R := by
  refine Finset.sum_induction _ (fun z => x z ≤ R) (fun a b ha hb => ?_) ?_ (fun r _ => ?_)
  · exact (hx.2.1 a b).trans (max_le ha hb)
  · rw [apply_zero_of_mem_tensorSpectrum hx]
    exact hR
  · rw [hx.2.2]
    calc ‖m r‖ * ‖c r‖ ≤ R * 1 := mul_le_mul (hm r) (hc r) (norm_nonneg _) hR
      _ = R := mul_one R

end

end Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumPoints

end TensorSpectrumIntegralBound

section OrthonormalTensorDecomposition

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumPoints

theorem tensorProduct_map_finite (C B K N' : Type u) [Field C] [Field B] [Field K] [CommRing N'] [Algebra C B]
    [Algebra C K] [Algebra B K] [IsScalarTower C B K] [Algebra C N'] [FiniteDimensional B K] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')).toRingHom.Finite := by
  classical
  let f := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')).toRingHom
  letI := f.toAlgebra
  show Module.Finite (B ⊗[C] N') (K ⊗[C] N')
  let e := Module.finBasis B K
  refine ⟨⟨Finset.univ.image (fun i => e i ⊗ₜ[C] (1 : N')), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul k n =>
    have hk := e.sum_repr k
    rw [← hk, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : (e.repr k i • e i) ⊗ₜ[C] n
        = ((e.repr k i ⊗ₜ[C] n : B ⊗[C] N') • (e i ⊗ₜ[C] (1 : N'))) := by
      show _ = f (e.repr k i ⊗ₜ[C] n) * (e i ⊗ₜ[C] (1 : N'))
      simp [f, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | add a b ha hb => exact add_mem ha hb

section
variable {C M N' : Type u} [NormedField C] [IsUltrametricDist C] [NormedField M] [IsUltrametricDist M]
  [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C M] [NormedAlgebra C N']

theorem exists_eq_sum_tmul_isOrthonormal (hsph : Desingularization.AbsorbingWords.SphericallyComplete C) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : C, ‖a‖ = r)
    (z : M ⊗[C] N') : ∃ (d : ℕ) (m : Fin d → M) (c : Fin d → N'),
      Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.IsOrthonormal (P := C) c ∧ z = ∑ r, m r ⊗ₜ[C] c r := by
  obtain ⟨d, c, m, hc, h⟩ := Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.exists_isOrthonormal_eq_sum_tmul (P := C) (E := N') (N := M)
    (fun x => norm_algebraMap' N' x) (fun x => norm_algebraMap' M x) hsph hon
    (TensorProduct.comm C M N' z)
  refine ⟨d, m, c, hc, ?_⟩
  have : z = TensorProduct.comm C N' M (TensorProduct.comm C M N' z) := by simp
  rw [this, h, map_sum]
  simp [TensorProduct.comm_tmul]

theorem exists_mem_tensorSpectrum_norm_le_of_isOrthonormal (hT : Desingularization.LogResolution.FiberSystems.TensorNormMultiplicative.{u}) (hac : IsAlgClosed C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete C)
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : C, ‖a‖ = r) :
    ∃ τ ∈ tensorSpectrum C M N', ∀ (d : ℕ) (m : Fin d → M) (c : Fin d → N'),
      Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.IsOrthonormal (P := C) c → ∀ r, ‖m r‖ ≤ τ (∑ r', m r' ⊗ₜ[C] c r') := by
  obtain ⟨H, _, _, a, b, ha, hb, hab, -, horth⟩ := hT C N' M (algebraMap C N') (algebraMap C M)
    ⟨hac, hsph, hon⟩ (fun x => norm_algebraMap' N' x) (fun x => norm_algebraMap' M x)
  letI : Algebra C H := (b.comp (algebraMap C M)).toAlgebra
  let b' : M →ₐ[C] H := { b with commutes' := fun c => rfl }
  let a' : N' →ₐ[C] H := { a with commutes' := fun c => hab c }
  let μ := Algebra.TensorProduct.lift b' a' (fun _ _ => Commute.all _ _)
  refine ⟨fun z => ‖μ z‖, ⟨fun x y => by simp [map_mul], fun x y => by
    simpa [map_add] using IsUltrametricDist.norm_add_le_max (μ x) (μ y), fun x n => ?_⟩, ?_⟩
  · simp only [μ, b', a', Algebra.TensorProduct.lift_tmul]
    rw [norm_mul]
    exact congrArg₂ (· * ·) (hb x) (ha n)
  · intro d m c hc r
    have h1 := horth d c (fun c' s => by simpa [Algebra.smul_def] using hc.2 c' s) m r
    simpa [μ, map_sum, b', a'] using h1

end

end Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumPoints

end OrthonormalTensorDecomposition

section UniquePointOverMaximal

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumPoints

theorem uniquePointOverMaximal_of_tensorNormMultiplicative {p : ℕ} (hT : Desingularization.LogResolution.FiberSystems.TensorNormMultiplicative.{u}) : UniquePointOverMaximal.{u} p := by
  intro C B K N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbase hsph η hη hmax y₁ hy₁ y₂ hy₂ h1 h2
  haveI := hbase.um
  obtain ⟨τ, hτ, hlow⟩ := exists_mem_tensorSpectrum_norm_le_of_isOrthonormal (M := K) (N' := N') hT hbase.ac hsph hbase.onto
  have hup : ∀ x ∈ tensorSpectrum C K N', ∀ z, x z ≤ τ z := by
    intro x hx z
    obtain ⟨d, m, c, hc, rfl⟩ := exists_eq_sum_tmul_isOrthonormal hsph hbase.onto z
    exact apply_sum_tmul_le_of_mem_tensorSpectrum hx m c hc.1 (nonneg_of_mem_tensorSpectrum hτ _) (fun r => hlow d m c hc r)
  have hzero : ∀ z, τ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨d, m, c, hc, rfl⟩ := exists_eq_sum_tmul_isOrthonormal hsph hbase.onto z
    refine Finset.sum_eq_zero fun r _ => ?_
    have := hlow d m c hc r
    rw [hz] at this
    rw [norm_le_zero_iff.1 this, TensorProduct.zero_tmul]
  let g := Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')
  let f := g.toRingHom
  have hf : ∀ (d : ℕ) (m : Fin d → B) (c : Fin d → N'),
      f (∑ r, m r ⊗ₜ[C] c r) = ∑ r, algebraMap B K (m r) ⊗ₜ[C] c r := by
    intro d m c; simp [f, g, map_sum]
  have hlowA : ∀ (z : B ⊗[C] N') (d : ℕ) (m : Fin d → B) (c : Fin d → N'),
      Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.IsOrthonormal (P := C) c → z = ∑ r, m r ⊗ₜ[C] c r → ∀ r, ‖m r‖ ≤ τ (f z) := by
    intro z d m c hc hz r
    subst hz
    have := hlow d (fun r => algebraMap B K (m r)) c hc r
    rw [norm_algebraMap'] at this
    rw [hf]; exact this
  have resT_mem : ∀ x ∈ tensorSpectrum C K N', restrictTensor C B K N' x ∈ tensorSpectrum C B N' := by
    intro x hx
    refine ⟨fun a b => ?_, fun a b => ?_, fun a n => ?_⟩
    · show x (g (a * b)) = x (g a) * x (g b); rw [map_mul, hx.1]
    · show x (g (a + b)) ≤ max (x (g a)) (x (g b)); rw [map_add]; exact hx.2.1 _ _
    · show x (g (a ⊗ₜ n)) = _
      simp only [g, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
      rw [hx.2.2, norm_algebraMap']
  have hres : restrictTensor C B K N' τ = η := by
    funext z
    apply le_antisymm
    · exact hmax _ (resT_mem τ hτ) z
    · obtain ⟨d, m, c, hc, hz⟩ := exists_eq_sum_tmul_isOrthonormal hsph hbase.onto z
      have h0 := apply_sum_tmul_le_of_mem_tensorSpectrum hη m c hc.1 (nonneg_of_mem_tensorSpectrum hτ (f z)) (hlowA z d m c hc hz)
      rw [← hz] at h0
      exact h0
  have hpos : ∀ a, a ≠ 0 → 0 < τ (f a) := by
    intro a ha
    rcases (nonneg_of_mem_tensorSpectrum hτ (f a)).lt_or_eq with h | h
    · exact h
    exfalso; apply ha
    obtain ⟨d, m, c, hc, hz⟩ := exists_eq_sum_tmul_isOrthonormal hsph hbase.onto a
    rw [hz]
    refine Finset.sum_eq_zero fun r _ => ?_
    have := hlowA a d m c hc hz r
    rw [← h] at this
    rw [norm_le_zero_iff.1 this, TensorProduct.zero_tmul]
  haveI : Nontrivial (K ⊗[C] N') := ⟨⟨0, 1, fun h => by
    have := congrArg τ h; rw [apply_zero_of_mem_tensorSpectrum hτ, apply_one_of_mem_tensorSpectrum hτ] at this; exact zero_ne_one this⟩⟩
  haveI : NoZeroDivisors (K ⊗[C] N') := ⟨fun {a b} hab => by
    have := congrArg τ hab
    rw [hτ.1, apply_zero_of_mem_tensorSpectrum hτ] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (hzero a h)
    · exact Or.inr (hzero b h)⟩
  haveI : IsDomain (K ⊗[C] N') := NoZeroDivisors.to_isDomain _
  haveI : Nontrivial (B ⊗[C] N') := ⟨⟨0, 1, fun h => by
    have := congrArg η h; rw [apply_zero_of_mem_tensorSpectrum hη, apply_one_of_mem_tensorSpectrum hη] at this; exact zero_ne_one this⟩⟩
  have key : ∀ y ∈ tensorSpectrum C K N', restrictTensor C B K N' y = η → y = τ := fun y hy hyr =>
    eq_of_le_of_eq_on_isIntegral f (tensorProduct_map_finite C B K N').to_isIntegral y τ (nonneg_of_mem_tensorSpectrum hy) (nonneg_of_mem_tensorSpectrum hτ) hy.1 hτ.1
      (hup y hy) (fun a => (congrFun hyr a).trans (congrFun hres a).symm) hpos
  exact (key y₁ hy₁ h1).trans (key y₂ hy₂ h2).symm

end Desingularization.LogResolution.AlgClosedValuedFields

end UniquePointOverMaximal
