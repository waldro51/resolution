module

public import Desingularization.LogResolution.UniformizationStates.SeparablePowerRoots
public import Desingularization.LogResolution.UniformizationStates.ClosedApproxSpectrum
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConditions
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
public import Desingularization.LogResolution.UniformizationStates.RelativeAlgebraicClosure
public import Desingularization.CompleteValuedFields.ConnectedOfPathLifting
public import Desingularization.LogResolution.UniformizationStates.RelativeAlgebraicClosureTower

@[expose] public section

section BijectiveBaseConnectedness

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N']

theorem exists_eq_one_tmul_of_surjective (hs : Function.Surjective (algebraMap C N)) (z : N ⊗[C] N') :
    ∃ b : N', z = (1 : N) ⊗ₜ b := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨c, rfl⟩ := hs a
    refine ⟨c • b, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add z w hz hw =>
    obtain ⟨b, rfl⟩ := hz
    obtain ⟨b', rfl⟩ := hw
    exact ⟨b + b', by rw [TensorProduct.tmul_add]⟩

theorem tensorSpectrum_subsingleton (hs : Function.Surjective (algebraMap C N)) :
    (tensorSpectrum C N N').Subsingleton := by
  intro x hx y hy
  funext z
  obtain ⟨b, rfl⟩ := exists_eq_one_tmul_of_surjective hs z
  rw [hx.2.2, hy.2.2]

noncomputable def tensorLidOfBijective (hb : Function.Bijective (algebraMap C N)) : N ⊗[C] N' →ₐ[C] N' :=
  ((Algebra.TensorProduct.lid C N').toAlgHom).comp
    (Algebra.TensorProduct.map (AlgEquiv.ofBijective (Algebra.ofId C N) hb).symm.toAlgHom
      (AlgHom.id C N'))

theorem tensorLidOfBijective_algebraMap_tmul (hb : Function.Bijective (algebraMap C N)) (c : C) (b : N') :
    tensorLidOfBijective hb (algebraMap C N c ⊗ₜ b) = c • b := by
  have : (AlgEquiv.ofBijective (Algebra.ofId C N) hb).symm (algebraMap C N c) = c := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp [tensorLidOfBijective, this]

theorem tensorSpectrum_nonempty (hb : Function.Bijective (algebraMap C N)) : (tensorSpectrum C N N').Nonempty := by
  refine ⟨fun z => ‖tensorLidOfBijective hb z‖, fun a b => by simp, fun a b => by
    simpa using IsUltrametricDist.norm_add_le_max (tensorLidOfBijective hb a) (tensorLidOfBijective hb b), fun a b => ?_⟩
  obtain ⟨c, rfl⟩ := hb.2 a
  simp only
  rw [tensorLidOfBijective_algebraMap_tmul, norm_smul, norm_algebraMap']

theorem isConnected_tensorSpectrum_of_bijective (hb : Function.Bijective (algebraMap C N)) : IsConnected (tensorSpectrum C N N') := by
  obtain ⟨x, hx⟩ := tensorSpectrum_nonempty (N' := N') hb
  rw [(tensorSpectrum_subsingleton hb.2).eq_singleton_of_mem hx]
  exact isConnected_singleton

end

theorem bijective_algebraMap_of_mem_range {C N : Type u} [Field C] [Field N] [Algebra C N] [IsAlgClosed C] (a : N)
    (ha : a ∈ Set.range (algebraMap C N))
    (hN : ∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) :
    Function.Bijective (algebraMap C N) := by
  have hbot : IntermediateField.adjoin C {a} = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff]; exact ha
  have : Algebra.IsAlgebraic C (IntermediateField.adjoin C {a}) := by
    rw [hbot]; infer_instance
  have : Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) N := ⟨hN⟩
  have : Algebra.IsAlgebraic C N := Algebra.IsAlgebraic.trans C (IntermediateField.adjoin C {a}) N
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end BijectiveBaseConnectedness

section SimpleAdjoinConnectedness

section ImmediateConnectedness

open Polynomial IntermediateField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem tensorSpectrumConnected_of_immediate (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C N : Type u} [NormedField C]
    [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N) (hC : IsCompleteAlgClosedBase p C)
    (him : ∀ x : N, x ≠ 0 → ∃ c : C, ‖x - algebraMap C N c‖ < ‖x‖)
    (halg : ∀ x : N, IsAlgebraic (adjoin C {a}) x) : TensorSpectrumConnected C N := by
  classical
  haveI := hC.ac; haveI := hC.chr; haveI := hC.cpl
  by_cases ha : a ∈ Set.range (algebraMap C N)
  · intro N' _ _ _; exact isConnected_tensorSpectrum_of_bijective (bijective_algebraMap_of_mem_range a ha halg)
  obtain ⟨δ, hδ, hδa⟩ := exists_pos_le_norm_sub_algebraMap ha
  obtain ⟨S, _, _, _, _, g, hg⟩ := hAmb N
  letI : Algebra C S := (g.comp (algebraMap C N)).toAlgebra
  have hns : ∀ (c : C) (x : S), ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
    intro c x
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (by rw [show algebraMap C S c = g (algebraMap C N c) from rfl, hg,
      norm_algebraMap'])
  letI : NormedAlgebra C S := { norm_smul_le := hns }
  let φ : N →ₐ[C] S := { g with commutes' := fun c => rfl }
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := hg
  have hT : ∀ c : C, φ a - algebraMap C S c = φ (a - algebraMap C N c) := fun c => by
    rw [map_sub, AlgHom.commutes]
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  refine isConnected_tensorSpectrum_of_adjoinFinset (fun s => ?_)
  choose n P hPs hPx hPc using fun x : N => exists_separable_eval_map_pow_eq_zero (p := p) φ a (halg x)
  obtain ⟨H, -, hsH, hconn⟩ := exists_connected_intermediateField_of_isTypeFour (p := p) hAm (φ a) hδ
    (fun c => by rw [hT, hφ]; exact hδa c)
    (fun c => by
      obtain ⟨c'', hc''⟩ := him (a - algebraMap C N c) (sub_ne_zero.mpr fun h => ha ⟨c, h.symm⟩)
      refine ⟨c + c'', ?_⟩
      rw [hT, hT, hφ, hφ, map_add, ← sub_sub]; exact hc'')
    (s.image fun x => φ (x ^ p ^ n x)) (fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨P x, hPs x, hPx x, hPc x⟩)
  set A := IntermediateField.adjoin H (φ '' (s : Set N))
  set H' : IntermediateField C S := A.restrictScalars C
  have hle : H ≤ H' := fun y hy => A.algebraMap_mem ⟨y, hy⟩
  haveI : CharP H p := (algebraMap H S).charP (algebraMap H S).injective p
  have hpi : IsPurelyInseparable H A := by
    rw [isPurelyInseparable_adjoin_iff_pow_mem (F := H) (E := S) (q := p)]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨n x, ⟨⟨φ (x ^ p ^ n x), hsH _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩, ?_⟩⟩
    show φ (x ^ p ^ n x) = φ x ^ p ^ n x
    rw [map_pow]
  have hfrob : ∀ l : H', ∃ m : ℕ, ∃ k : H, IntermediateField.inclusion hle k = l ^ p ^ m := by
    intro l
    obtain ⟨m, k, hk⟩ := IsPurelyInseparable.pow_mem H p (⟨l.1, l.2⟩ : A)
    refine ⟨m, k, Subtype.ext ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  have hconn' : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C H' N') := by
    intro N' _ _ _
    exact isConnected_tensorSpectrum_of_restrict_injective hAm (IntermediateField.inclusion hle) (fun _ => rfl)
      (fun y₁ h₁ y₂ h₂ e => eq_of_comp_tensorMapLeft_eq_of_purelyInseparable (p := p) _ hfrob h₁ h₂ e) (hconn N')
  have hmap : (adjoinFinset C s).map φ ≤ H' := by
    rw [adjoinFinset, adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact subset_adjoin H _ ⟨x, hx, rfl⟩
  let ψ : adjoinFinset C s →ₐ[C] H' := (IntermediateField.inclusion hmap).comp (equivMap (adjoinFinset C s) φ).toAlgHom
  exact isConnected_tensorSpectrum_of_isometry hAm ψ (fun x => hφ x) hconn'

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end ImmediateConnectedness

section AlgebraicSimpleAdjoinConnectedness

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable (p : ℕ)

def IsConnectedOfAlgebraicAdjoinSingleton : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N),
    IsCompleteAlgClosedBase p C → Desingularization.AbsorbingWords.SphericallyComplete C →
    (∀ x : N, IsAlgebraic (IntermediateField.adjoin C {a}) x) → TensorSpectrumConnected C N

variable {p}

theorem tensorConnectedOfSimpleAdjoin_of_isConnectedOfAlgebraic [Fact p.Prime] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hMax : IsConnectedOfAlgebraicAdjoinSingleton.{u} p) :
    TensorConnectedOfSimpleAdjoin.{u} p := by
  intro C N _ _ _ _ a hC hcase halg
  rcases hcase with hsph | him
  · exact hMax C N a hC hsph halg
  · exact tensorSpectrumConnected_of_immediate hAm hAmb a hC him halg

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end AlgebraicSimpleAdjoinConnectedness

section GaussSeparableConnectedness

open Polynomial IntermediateField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

variable (p : ℕ)

def ConnectedOfGaussSeparable : Prop :=
  ∀ (C S : Type u) [NormedField C] [NormedField S] [IsUltrametricDist S] [IsAlgClosed S]
    [NormedAlgebra C S] (T : S) (s : Finset S), IsCompleteAlgClosedBase p C → Desingularization.AbsorbingWords.SphericallyComplete C →
    (∀ c : C, 1 ≤ ‖T - algebraMap C S c‖) → ‖T‖ = 1 →
    (∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧ ∀ i, P.coeff i ∈ adjoin C {T}) →
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C (adjoin C (insert T (s : Set S))) N')

variable {p}

theorem norm_sub_le_max {N : Type u} [NormedField N] [IsUltrametricDist N] (x y : N) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem exists_forall_norm_sub_algebraMap_le {C N : Type u} [NormedField C] [NormedField N] [IsUltrametricDist N]
    [NormedAlgebra C N]
    (hs : Desingularization.AbsorbingWords.SphericallyComplete C) (a : N) :
    ∃ c₀ : C, ∀ c : C, ‖a - algebraMap C N c₀‖ ≤ ‖a - algebraMap C N c‖ := by
  obtain ⟨c₀, hc₀⟩ := hs (Set.range fun c : C => (c, ‖a - algebraMap C N c‖)) (Set.range_nonempty _)
    (by
      rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
      simp only
      rcases le_total ‖a - algebraMap C N c₁‖ ‖a - algebraMap C N c₂‖ with h | h
      · refine ⟨c₁, Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_algebraMap' N, map_sub]
        calc ‖algebraMap C N c₁ - algebraMap C N c₂‖
            = ‖(a - algebraMap C N c₂) - (a - algebraMap C N c₁)‖ := by congr 1; ring
          _ ≤ max ‖a - algebraMap C N c₂‖ ‖a - algebraMap C N c₁‖ :=
            norm_sub_le_max _ _
          _ = ‖a - algebraMap C N c₂‖ := max_eq_left h
      · refine ⟨c₂, ?_, Metric.mem_closedBall_self (norm_nonneg _)⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_algebraMap' N, map_sub]
        calc ‖algebraMap C N c₂ - algebraMap C N c₁‖
            = ‖(a - algebraMap C N c₁) - (a - algebraMap C N c₂)‖ := by congr 1; ring
          _ ≤ max ‖a - algebraMap C N c₁‖ ‖a - algebraMap C N c₂‖ :=
            norm_sub_le_max _ _
          _ = ‖a - algebraMap C N c₁‖ := max_eq_left h)
  refine ⟨c₀, fun c => ?_⟩
  have h1 : ‖c₀ - c‖ ≤ ‖a - algebraMap C N c‖ := by
    have := Set.mem_iInter₂.mp hc₀ (c, ‖a - algebraMap C N c‖) ⟨c, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  calc ‖a - algebraMap C N c₀‖ = ‖(a - algebraMap C N c) + algebraMap C N (c - c₀)‖ := by
        rw [map_sub]; congr 1; ring
    _ ≤ max ‖a - algebraMap C N c‖ ‖algebraMap C N (c - c₀)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ‖a - algebraMap C N c‖ := by
        rw [norm_algebraMap']; refine max_le le_rfl ?_; rw [norm_sub_rev]; exact h1

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end GaussSeparableConnectedness

section SphericallyCompleteConnectedness

open Polynomial IntermediateField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem tensorSpectrumConnected_of_sphericallyComplete (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (h2 : ConnectedOfGaussSeparable.{u} p) {C N : Type u}
    [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N)
    (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete C)
    (halg : ∀ x : N, IsAlgebraic (adjoin C {a}) x) : TensorSpectrumConnected C N := by
  classical
  haveI := hC.ac; haveI := hC.chr
  by_cases ha : a ∈ Set.range (algebraMap C N)
  · intro N' _ _ _; exact isConnected_tensorSpectrum_of_bijective (bijective_algebraMap_of_mem_range a ha halg)
  obtain ⟨c₀, hc₀⟩ := exists_forall_norm_sub_algebraMap_le hsph a
  set ρ := ‖a - algebraMap C N c₀‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ha ⟨c₀, h.symm⟩)
  obtain ⟨d, hd⟩ := hC.onto ρ hρ.le
  have hd0 : algebraMap C N d ≠ 0 := by
    intro h; rw [← norm_algebraMap' N, h, norm_zero] at hd; linarith
  set a' := (a - algebraMap C N c₀) / algebraMap C N d with ha'def
  have ha'1 : ‖a'‖ = 1 := by rw [norm_div, norm_algebraMap', hd]; exact div_self hρ.ne'
  have ha'c : ∀ c, 1 ≤ ‖a' - algebraMap C N c‖ := by
    intro c
    have e : a' - algebraMap C N c = (a - algebraMap C N (c₀ + d * c)) / algebraMap C N d := by
      rw [ha'def, map_add, map_mul]; field_simp; ring
    rw [e, norm_div, norm_algebraMap', hd, le_div_iff₀ hρ, one_mul]; exact hc₀ _
  have hadj : adjoin C {a'} = adjoin C {a} := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact div_mem (sub_mem (mem_adjoin_simple_self C a) (IntermediateField.algebraMap_mem _ c₀))
        (IntermediateField.algebraMap_mem _ d)
    · rw [adjoin_simple_le_iff]
      have e : a = a' * algebraMap C N d + algebraMap C N c₀ := by
        rw [ha'def]; field_simp; ring
      rw [e]
      exact add_mem (mul_mem (mem_adjoin_simple_self C a') (IntermediateField.algebraMap_mem _ d))
        (IntermediateField.algebraMap_mem _ c₀)
  have halg' : ∀ x : N, IsAlgebraic (adjoin C {a'}) x := by rw [hadj]; exact halg
  obtain ⟨S, _, _, _, _, g, hg⟩ := hAmb N
  letI : Algebra C S := (g.comp (algebraMap C N)).toAlgebra
  have hns : ∀ (c : C) (x : S), ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
    intro c x
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (by rw [show algebraMap C S c = g (algebraMap C N c) from rfl, hg,
      norm_algebraMap'])
  letI : NormedAlgebra C S := { norm_smul_le := hns }
  let φ : N →ₐ[C] S := { g with commutes' := fun c => rfl }
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := hg
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  refine isConnected_tensorSpectrum_of_adjoinFinset (fun s => ?_)
  choose n P hPs hPx hPc using fun x : N => exists_separable_eval_map_pow_eq_zero (p := p) φ a' (halg' x)
  set s' := s.image fun x => φ (x ^ p ^ n x)
  have hconn := h2 C S (φ a') s' hC hsph (fun c => by
      rw [← AlgHom.commutes φ, ← map_sub, hφ]; exact ha'c c) (by rw [hφ]; exact ha'1)
    (fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨P x, hPs x, hPx x, hPc x⟩)
  set H := adjoin C (insert (φ a') (s' : Set S))
  have hsH : ∀ y ∈ s', y ∈ H := fun y hy => subset_adjoin C _ (Set.mem_insert_of_mem _ hy)
  set A := IntermediateField.adjoin H (φ '' (s : Set N))
  set H' : IntermediateField C S := A.restrictScalars C
  have hle : H ≤ H' := fun y hy => A.algebraMap_mem ⟨y, hy⟩
  haveI : CharP H p := (algebraMap H S).charP (algebraMap H S).injective p
  have hpi : IsPurelyInseparable H A := by
    rw [isPurelyInseparable_adjoin_iff_pow_mem (F := H) (E := S) (q := p)]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨n x, ⟨⟨φ (x ^ p ^ n x), hsH _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩, ?_⟩⟩
    show φ (x ^ p ^ n x) = φ x ^ p ^ n x
    rw [map_pow]
  have hfrob : ∀ l : H', ∃ m : ℕ, ∃ k : H, IntermediateField.inclusion hle k = l ^ p ^ m := by
    intro l
    obtain ⟨m, k, hk⟩ := IsPurelyInseparable.pow_mem H p (⟨l.1, l.2⟩ : A)
    refine ⟨m, k, Subtype.ext ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  have hconn' : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C H' N') := by
    intro N' _ _ _
    exact isConnected_tensorSpectrum_of_restrict_injective hAm (IntermediateField.inclusion hle) (fun _ => rfl)
      (fun y₁ h₁ y₂ h₂ e => eq_of_comp_tensorMapLeft_eq_of_purelyInseparable (p := p) _ hfrob h₁ h₂ e) (hconn N')
  have hmap : (adjoinFinset C s).map φ ≤ H' := by
    rw [adjoinFinset, adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact subset_adjoin H _ ⟨x, hx, rfl⟩
  let ψ : adjoinFinset C s →ₐ[C] H' := (IntermediateField.inclusion hmap).comp (equivMap (adjoinFinset C s) φ).toAlgHom
  exact isConnected_tensorSpectrum_of_isometry hAm ψ (fun x => hφ x) hconn'

theorem tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (h2 : ConnectedOfGaussSeparable.{u} p) :
    TensorConnectedOfSimpleAdjoin.{u} p :=
  tensorConnectedOfSimpleAdjoin_of_isConnectedOfAlgebraic hAm hAmb fun _ _ _ _ _ _ a hC hsph halg => tensorSpectrumConnected_of_sphericallyComplete hAm hAmb h2 a hC hsph halg

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

end SphericallyCompleteConnectedness

section SimpleAdjoinConnectedness

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable {p : ℕ} [Fact p.Prime] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (h2 : SimpleAdjoinConnectedness.ConnectedOfGaussSeparable.{u} p) : TensorConnectedOfSimpleAdjoin.{u} p :=
  Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness.tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable hAm hAmb h2

end Desingularization.LogResolution.AlgClosedValuedFields

end SimpleAdjoinConnectedness

end SimpleAdjoinConnectedness

section PointAtRadiusComparison

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TypeTwoPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness Desingularization.NonarchimedeanAnalysis.DiscSeminorms

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem le_pointAtRadius (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r) (z : N ⊗[C] N') : x z ≤ pointAtRadius a hN x r z := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  have e := congrArg x (mul_evalAtTmulOne_denominator_eq_numerator a hN z)
  rw [hx.1, apply_evalAtTmulOne_map a hx] at e
  have hq := norm_pos_iff.mpr (aeval_denominator_ne_zero a hN z)
  have hG := Desingularization.NonarchimedeanAnalysis.DiscSeminorms.hasseDeriv_mul_pow_le_seminormOfRadius (ι := evalAtTmulOne (C := C) (N' := N') a) hv hr (numerator a hN z) 0
  rw [hasseDeriv_zero, pow_zero, mul_one] at hG
  simp only [LinearMap.id_apply] at hG
  rw [pointAtRadius, le_div_iff₀ hq, e]
  exact hG

end

section
variable {C L M N' : Type u} [NormedField C] [NormedField L] [NormedField M] [NormedField N']
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N']
  [NormedAlgebra C L] [NormedAlgebra C M] [NormedAlgebra C N']

theorem le_of_forall_le_tensorMapLeft (f : L →ₐ[C] M) (hf : ∀ a, ‖f a‖ = ‖a‖) (hd : DenseRange f)
    {η : M ⊗[C] N' → ℝ} (hη : η ∈ tensorSpectrum C M N')
    (h : ∀ x ∈ tensorSpectrum C L N', ∀ t, x t ≤ η (tensorMapLeft f t)) :
    ∀ y ∈ tensorSpectrum C M N', ∀ t, y t ≤ η t := by
  intro y hy t
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t', ht'⟩ := exists_apply_sub_tensorMapLeft_le_of_denseRange f hd t hε
  have a1 : y t ≤ max (y (tensorMapLeft f t')) (y (t - tensorMapLeft f t')) := apply_le_max_sub_of_mem_tensorSpectrum hy t _
  have a2 : η (tensorMapLeft f t') ≤ max (η t) (η (tensorMapLeft f t' - t)) := apply_le_max_sub_of_mem_tensorSpectrum hη _ t
  rw [← neg_sub, apply_neg_of_mem_tensorSpectrum hη] at a2
  have b1 := ht' y hy
  have b2 := ht' η hη
  have c := h _ (comp_tensorMapLeft_mem_tensorSpectrum f hf hy) t'
  have := apply_nonneg_of_mem_tensorSpectrum hη t
  rcases le_max_iff.mp a1 with h1 | h1 <;> rcases le_max_iff.mp a2 with h2 | h2 <;> linarith

end

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

theorem exists_isOpen_image_mem_imp_mem_of_injOn {Z : Set α} (hZ : IsCompact Z) (f : α → β) (hf : Continuous f)
    (hinj : Set.InjOn f Z) {U : Set α} (hU : IsOpen U) {z₀ : α} (hz₀ : z₀ ∈ Z) (hzU : z₀ ∈ U) :
    ∃ V : Set β, IsOpen V ∧ f z₀ ∈ V ∧ ∀ z ∈ Z, f z ∈ V → z ∈ U := by
  refine ⟨(f '' (Z \ U))ᶜ, ((hZ.diff hU).image hf).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, ⟨hwZ, hwU⟩, e⟩
    exact hwU (hinj hwZ hz₀ e ▸ hzU)
  · intro z hz hV
    by_contra hn
    exact hV ⟨z, ⟨hz, hn⟩, rfl⟩

end

end Desingularization.LogResolution.AlgClosedValuedFields.TypeTwoPoints

end PointAtRadiusComparison

section TypeTwoConnectedness

open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TypeTwoPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness Desingularization.NonarchimedeanAnalysis.DiscSeminorms

variable {p : ℕ}

theorem isConnected_tensorSpectrum (hO : OpenRestrictionOfFiniteSeparable.{u}) (h1 : UniquePointOverMaximal.{u} p) {C B₀ B K N' : Type u} [NormedField C]
    [NormedField B₀] [NormedField B] [NormedField K] [NormedField N'] [IsUltrametricDist B₀]
    [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B₀]
    [NormedAlgebra C B] [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K]
    [NormedAlgebra C N'] [CompleteSpace B] [FiniteDimensional B K] [Algebra.IsSeparable B K]
    (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete C) (ι : B₀ →ₐ[C] B) (hι : ∀ b, ‖ι b‖ = ‖b‖)
    (hd : DenseRange ι) (a : B₀) (hN : ∀ n : B₀, ∃ P Q : C[X], n = aeval a P / aeval a Q)
    (ha : Transcendental C a) (hρ : ∀ c : C, 1 ≤ ‖a - algebraMap C B₀ c‖) (ha1 : ‖a‖ = 1) :
    IsConnected (tensorSpectrum C K N') := by
  classical
  have := hC.ac
  set ιK := IsScalarTower.toAlgHom C B K
  have hιK : ∀ b, ‖ιK b‖ = ‖b‖ := fun b => norm_algebraMap' K b
  let πB : (B ⊗[C] N' → ℝ) → (B₀ ⊗[C] N' → ℝ) := fun x t => x (tensorMapLeft ι t)
  let π : (K ⊗[C] N' → ℝ) → (B₀ ⊗[C] N' → ℝ) := fun y => πB (restrictTensor C B K N' y)
  have memB : ∀ y ∈ tensorSpectrum C K N', restrictTensor C B K N' y ∈ tensorSpectrum C B N' := fun y hy => comp_tensorMapLeft_mem_tensorSpectrum ιK hιK hy
  have memB₀ : ∀ x ∈ tensorSpectrum C B N', πB x ∈ tensorSpectrum C B₀ N' := fun x hx => comp_tensorMapLeft_mem_tensorSpectrum ι hι hx
  have surjB : ∀ x ∈ tensorSpectrum C B₀ N', ∃ x' ∈ tensorSpectrum C B N', πB x' = x :=
    fun x hx => exists_comp_tensorMapLeft_eq_of_mem amalgamationProperty ι hι hx
  have surjK : ∀ x ∈ tensorSpectrum C B N', ∃ y ∈ tensorSpectrum C K N', restrictTensor C B K N' y = x :=
    fun x hx => exists_comp_tensorMapLeft_eq_of_mem amalgamationProperty ιK hιK hx
  have injB : ∀ x₁ ∈ tensorSpectrum C B N', ∀ x₂ ∈ tensorSpectrum C B N', πB x₁ = πB x₂ → x₁ = x₂ :=
    fun _ h₁ _ h₂ e => eq_of_comp_tensorMapLeft_eq_of_denseRange ι hd h₁ h₂ e
  have hρ1 : distToBaseField (C := C) a = 1 := by
    refine le_antisymm ?_ (le_ciInf hρ)
    have := distToBaseField_le_norm_sub (C := C) a 0
    rwa [map_zero, sub_zero, ha1] at this
  have hr : ∀ r : ℝ, r ≤ 1 → ∀ c : C, r ≤ ‖a - algebraMap C B₀ c‖ := fun r h c => h.trans (hρ c)
  obtain ⟨x₀, hx₀⟩ := tensorSpectrum_nonempty_of_amalgamationProperty (C := C) (N := B₀) (N' := N') amalgamationProperty
  set η := pointAtRadius a hN x₀ 1 with hηdef
  have hηY : η ∈ tensorSpectrum C B₀ N' := pointAtRadius_mem_tensorSpectrum ha hx₀ zero_le_one (hr 1 le_rfl)
  have hγ1 : ∀ x ∈ tensorSpectrum C B₀ N', pointAtRadius a hN x 1 = η := fun x hx => by
    have := pointAtRadius_distToBaseField_eq (a := a) (hN := hN) hx hx₀
    rwa [hρ1] at this
  have hdom : ∀ x ∈ tensorSpectrum C B₀ N', ∀ t, x t ≤ η t := fun x hx t =>
    (hγ1 x hx) ▸ le_pointAtRadius hx zero_le_one t
  refine Desingularization.NonarchimedeanAnalysis.DiscSeminorms.isConnected_of_path_lifting π (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_
    (fun x r => pointAtRadius a hN x r) (fun x _ => continuous_pointAtRadius) (fun x hx => pointAtRadius_zero hx) η hγ1 ?_ hηY ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact memB₀ _ (memB y hy)
    · intro hx
      obtain ⟨x', hx', rfl⟩ := surjB x hx
      obtain ⟨y, hy, rfl⟩ := surjK x' hx'
      exact ⟨y, hy, rfl⟩
  · intro y₁ h₁ y₂ h₂ e₁ e₂
    have eB : restrictTensor C B K N' y₁ = restrictTensor C B K N' y₂ :=
      injB _ (memB y₁ h₁) _ (memB y₂ h₂) (e₁.trans e₂.symm)
    refine h1 C B K N' hC hsph (restrictTensor C B K N' y₁) (memB y₁ h₁) ?_ y₁ h₁ y₂ h₂ rfl eB.symm
    refine le_of_forall_le_tensorMapLeft ι hι hd (memB y₁ h₁) fun x hx t => ?_
    have := congrFun e₁ t
    exact (hdom x hx t).trans this.symm.le
  · intro x hx r₀ hr₀ y₀ hy₀ hπy₀ W hW hy₀W
    obtain ⟨c, hc⟩ := hC.onto (1 / 2) (by norm_num)
    have hcB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1 := by
      refine ⟨algebraMap C B c, fun h => ?_, by rw [norm_algebraMap', hc]; norm_num⟩
      rw [← norm_eq_zero, norm_algebraMap', hc] at h
      norm_num at h
    obtain ⟨U, hU, hy₀U, hUlift⟩ := hO C B K N' hcB y₀ hy₀ W hW hy₀W
    obtain ⟨V, hV, hV0, hVU⟩ := exists_isOpen_image_mem_imp_mem_of_injOn (isCompact_tensorSpectrum (C := C) (N := B) (N' := N')) πB
      (continuous_pi fun t => continuous_apply _) (fun x₁ h₁ x₂ h₂ e => injB x₁ h₁ x₂ h₂ e) hU
      (memB y₀ hy₀) hy₀U
    have hV' : pointAtRadius a hN x r₀ ∈ V := hπy₀ ▸ hV0
    have hev : ∀ᶠ r in nhds r₀, pointAtRadius a hN x r ∈ V :=
      (continuous_pointAtRadius.continuousAt).preimage_mem_nhds (hV.mem_nhds hV')
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hlt : r₀ < min (r₀ + δ / 2) 1 := lt_min (by linarith) hr₀.2
    refine ⟨min (r₀ + δ / 2) 1, ⟨hlt, min_le_right _ _⟩, ?_⟩
    have hrV : pointAtRadius a hN x (min (r₀ + δ / 2) 1) ∈ V := by
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith
      · linarith [min_le_left (r₀ + δ / 2) 1]
    have hrY : pointAtRadius a hN x (min (r₀ + δ / 2) 1) ∈ tensorSpectrum C B₀ N' :=
      pointAtRadius_mem_tensorSpectrum ha hx (hr₀.1.trans hlt.le) (hr _ (min_le_right _ _))
    obtain ⟨x', hx', hx'e⟩ := surjB _ hrY
    have hx'U : x' ∈ U := hVU x' hx' (hx'e ▸ hrV)
    obtain ⟨y, ⟨hyW, hyX⟩, hy⟩ := hUlift x' ⟨hx'U, hx'⟩
    refine ⟨y, ⟨hyX, hyW⟩, ?_⟩
    show πB (restrictTensor C B K N' y) = _
    rw [hy, hx'e]

end Desingularization.LogResolution.AlgClosedValuedFields.TypeTwoPoints

end TypeTwoConnectedness

section GaussSeparableTypeTwo

open Polynomial IntermediateField
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TypeTwoPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness Desingularization.NonarchimedeanAnalysis.DiscSeminorms

variable {p : ℕ}

theorem connectedOfGaussSeparable (hO : OpenRestrictionOfFiniteSeparable.{u}) (h1 : UniquePointOverMaximal.{u} p) : SimpleAdjoinConnectedness.ConnectedOfGaussSeparable.{u} p := by
  intro C S _ _ _ _ _ T s hC hsph hTc hT1 hs
  classical
  have := hC.ac
  obtain ⟨S', _, _, _, _, g, hg⟩ := existsIsometricCompleteAlgClosed S
  letI : Algebra C S' := (g.comp (algebraMap C S)).toAlgebra
  have hns : ∀ (c : C) (x : S'), ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
    intro c x
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (by rw [show algebraMap C S' c = g (algebraMap C S c) from rfl, hg,
      norm_algebraMap'])
  letI : NormedAlgebra C S' := { norm_smul_le := hns }
  let φ : S →ₐ[C] S' := { g with commutes' := fun c => rfl }
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := hg
  set T' := φ T with hT'
  set B₀ : IntermediateField C S' := adjoin C {T'} with hB₀
  set B : IntermediateField C S' := topologicalClosure C B₀ with hB
  letI := normedAlgebraIntermediateField B
  set K : IntermediateField B S' := adjoin B (φ '' (s : Set S)) with hK
  letI := normedAlgebraIntermediateFieldTower B K
  haveI : CompleteSpace B := (isClosed_closure (s := (B₀ : Set S'))).completeSpace_coe
  have hmap : ∀ z ∈ adjoin C {T}, φ z ∈ B₀ := by
    intro z hz
    have : φ z ∈ (adjoin C {T}).map φ := ⟨z, hz, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at this
  have hsep : ∀ x ∈ φ '' (s : Set S), IsSeparable B x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨P, hP, hPy, hPc⟩ := hs y hy
    refine isSeparable_of_separable_of_coeff_mem B (P.map g) hP.map ?_ fun i => ?_
    · show (P.map g).eval (g y) = 0
      rw [eval_map, eval₂_hom, hPy, map_zero]
    · rw [coeff_map]
      exact le_topologicalClosure B₀ (hmap _ (hPc i))
  haveI : FiniteDimensional B K :=
    finiteDimensional_adjoin fun x hx => (hsep x hx).isIntegral
  haveI : Algebra.IsSeparable B K :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := B) (E := S')).2 hsep
  let ι : B₀ →ₐ[C] B := IntermediateField.inclusion (le_topologicalClosure B₀)
  have hd : DenseRange ι := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hy : (y : S') ∈ closure (B₀ : Set S') := y.2
    obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.1 hy ε hε
    exact ⟨ι ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hdz⟩
  let a : B₀ := ⟨T', mem_adjoin_simple_self C T'⟩
  have hN : ∀ n : B₀, ∃ P Q : C[X], n = aeval a P / aeval a Q := by
    intro n
    obtain ⟨P, Q, h⟩ := (mem_adjoin_simple_iff C (n : S')).mp n.2
    refine ⟨P, Q, Subtype.ext ?_⟩
    have e1 : B₀.val (aeval a P / aeval a Q) = aeval T' P / aeval T' Q := by
      rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]; rfl
    exact h.trans e1.symm
  have hsubc : ∀ c : C, ‖a - algebraMap C B₀ c‖ = ‖T - algebraMap C S c‖ := by
    intro c
    rw [← hφ, map_sub, AlgHom.commutes]
    rfl
  have hρ : ∀ c : C, 1 ≤ ‖a - algebraMap C B₀ c‖ := fun c => (hsubc c).symm ▸ hTc c
  have ha1 : ‖a‖ = 1 := by
    show ‖φ T‖ = 1
    rw [hφ, hT1]
  have ha : Transcendental C a := by
    intro halg
    have h1' : IsAlgebraic C T' := halg.algHom B₀.val
    haveI : Algebra.IsAlgebraic C (adjoin C {T'}) := isAlgebraic_adjoin_simple h1'.isIntegral
    have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic (adjoin C {T'})
    have hmem : T' ∈ (⊥ : IntermediateField C S') := hbot ▸ mem_adjoin_simple_self C T'
    obtain ⟨c, hc⟩ := mem_bot.mp hmem
    have := hρ c
    have e : a - algebraMap C B₀ c = 0 := Subtype.ext (by
      show T' - algebraMap C S' c = 0
      rw [hc, sub_self])
    rw [e, norm_zero] at this
    norm_num at this
  have hconn : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C K N') := fun N' _ _ _ =>
    isConnected_tensorSpectrum hO h1 hC hsph ι (fun _ => rfl) hd a hN ha hρ ha1
  have hle : ∀ x ∈ (adjoin C (insert T (s : Set S))).map φ, x ∈ K := by
    intro x hx
    rw [adjoin_map, Set.image_insert_eq] at hx
    have hsub : adjoin C (insert T' (φ '' (s : Set S))) ≤ K.restrictScalars C := by
      rw [adjoin_le_iff]
      rintro _ (rfl | hy)
      · exact K.algebraMap_mem ⟨T', le_topologicalClosure B₀ (mem_adjoin_simple_self C T')⟩
      · exact subset_adjoin B _ hy
    exact hsub hx
  let ψ := (inclusionOfSubset B _ K hle).comp (equivMap (adjoin C (insert T (s : Set S))) φ).toAlgHom
  exact isConnected_tensorSpectrum_of_isometry amalgamationProperty ψ (fun x => hφ x) hconn

end Desingularization.LogResolution.AlgClosedValuedFields.TypeTwoPoints

end GaussSeparableTypeTwo

section UniquePointConnectedness

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem connectedOfGaussSeparable_of_uniquePointOverMaximal {p : ℕ} (hO : OpenRestrictionOfFiniteSeparable.{u}) (h1 : UniquePointOverMaximal.{u} p) : SimpleAdjoinConnectedness.ConnectedOfGaussSeparable.{u} p :=
  TypeTwoPoints.connectedOfGaussSeparable hO h1

theorem tensorConnectedOfSimpleAdjoin_of_uniquePointOverMaximal {p : ℕ} [Fact p.Prime] (hO : OpenRestrictionOfFiniteSeparable.{u}) (h1 : UniquePointOverMaximal.{u} p) :
    TensorConnectedOfSimpleAdjoin.{u} p :=
  tensorConnectedOfSimpleAdjoin_of_connectedOfGaussSeparable amalgamationProperty existsIsometricCompleteAlgClosed (connectedOfGaussSeparable_of_uniquePointOverMaximal hO h1)

end Desingularization.LogResolution.AlgClosedValuedFields

end UniquePointConnectedness
