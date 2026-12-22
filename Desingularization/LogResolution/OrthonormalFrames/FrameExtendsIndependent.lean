module

public import Desingularization.LogResolution.OrthonormalFrames.TateAlgebra
public import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
public import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
public import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation
public import Desingularization.LogResolution.OrthonormalFrames.UnitBallPBasis

@[expose] public section

section OrthonormalFlagBasis

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

theorem sum_castLE_eq_sum_of_eq_zero {β : Type*} [AddCommMonoid β] {N M : ℕ} (hLenLe : N ≤ M) (f : Fin M → β)
    (hf : ∀ l : Fin M, N ≤ (l : ℕ) → f l = 0) : ∑ l : Fin N, f (Fin.castLE hLenLe l) = ∑ l, f l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLenLe
  rw [Fin.sum_univ_add]
  have hz : ∑ l : Fin d, f (Fin.natAdd N l) = 0 := Finset.sum_eq_zero fun l _ => hf _ (by simp)
  rw [hz, add_zero]; rfl

theorem isOrthonormalFlagBasis_castLE (T : UltrametricSetting p η n n' j) {M N : ℕ} (hLenLe : N ≤ M) {h : Fin M → K}
    {A : Matrix (Fin M) (Fin M) P} (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) :
    IsOrthonormalFlagBasis T (fun l => h (Fin.castLE hLenLe l)) (A.submatrix (Fin.castLE hLenLe) (Fin.castLE hLenLe)) := by
  have hx : ∀ a : Fin N, ∑ l : Fin N, A (Fin.castLE hLenLe a) (Fin.castLE hLenLe l) * η (h (Fin.castLE hLenLe l))
      = ∑ l, A (Fin.castLE hLenLe a) l * η (h l) := fun a =>
    sum_castLE_eq_sum_of_eq_zero hLenLe (fun l => A (Fin.castLE hLenLe a) l * η (h l)) (fun l hl => by
      rw [hOrthonormalFlag.tri _ _ (by rw [Fin.lt_def, Fin.val_castLE]; omega), zero_mul])
  refine ⟨fun a l => hOrthonormalFlag.mem _ _, fun a => hOrthonormalFlag.diag _, fun a l hal => hOrthonormalFlag.tri _ _ ?_, fun a => ?_, ?_⟩
  · rw [Fin.lt_def, Fin.val_castLE, Fin.val_castLE]; exact hal
  · simp only [Matrix.submatrix_apply]; rw [hx a]; exact hOrthonormalFlag.le _
  · intro c hc a
    let c' : Fin M → P := fun b => if hb : (b : ℕ) < N then c ⟨b, hb⟩ else 0
    have hc' : ∀ b, c' b ∈ T.K' := fun b => by
      dsimp only [c']; split_ifs
      · exact hc _
      · exact T.K'.zero_mem
    have hcc : ∀ b : Fin N, c' (Fin.castLE hLenLe b) = c b := fun b => by
      simp [c', b.isLt]
    have hsum : ∑ b : Fin M, c' b * ∑ l, A b l * η (h l) =
        ∑ b : Fin N, c b * ∑ l : Fin N, A.submatrix (Fin.castLE hLenLe) (Fin.castLE hLenLe) b l *
          η (h (Fin.castLE hLenLe l)) := by
      rw [← sum_castLE_eq_sum_of_eq_zero hLenLe (fun b => c' b * ∑ l, A b l * η (h l)) (fun b hb => by
        simp [c', not_lt.2 hb])]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.submatrix_apply]; rw [hx b, hcc b]
    have key := hOrthonormalFlag.orth c' hc' (Fin.castLE hLenLe a)
    rw [hsum, hcc a] at key
    exact key

theorem exists_linearIndependent_extend_span (T : UltrametricSetting p η n n' j) {r : ℕ} (h₀ : Fin r → K)
    (hli : LinearIndependent T.K' (fun s => η (h₀ s))) (S : Finset K) :
    ∃ (N : ℕ) (hr : r ≤ N) (w : Fin N → K), (∀ s, w (Fin.castLE hr s) = h₀ s) ∧
      (∀ l : Fin N, r ≤ (l : ℕ) → w l ∈ S) ∧ LinearIndependent T.K' (fun a => η (w a)) ∧
      ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (w a)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨r, le_rfl, h₀, fun s => by simp, fun l hl => absurd l.2 (by omega), hli, by simp⟩
  | insert g S hg ih =>
    obtain ⟨N, hr, w, h1, h2, h3, h4⟩ := ih
    by_cases hin : η g ∈ Submodule.span T.K' (Set.range fun a => η (w a))
    · refine ⟨N, hr, w, h1, fun l hl => Finset.mem_insert_of_mem (h2 l hl), h3, ?_⟩
      intro g' hg'
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact hin
      · exact h4 g' hg'
    · refine ⟨N + 1, hr.trans (Nat.le_succ N), (Fin.snoc w g : Fin (N + 1) → K), ?_, ?_, ?_, ?_⟩
      · intro s
        have hs : Fin.castLE (hr.trans (Nat.le_succ N)) s = Fin.castSucc (Fin.castLE hr s) :=
          Fin.ext rfl
        rw [hs, Fin.snoc_castSucc, h1]
      · intro l hl
        induction l using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast i =>
          rw [Fin.snoc_castSucc]
          exact Finset.mem_insert_of_mem (h2 i (by simpa using hl))
      · have hf : (fun a => η ((Fin.snoc w g : Fin (N + 1) → K) a)) =
            Fin.snoc (fun a => η (w a)) (η g) := by
          funext a
          induction a using Fin.lastCases with
          | last => simp
          | cast i => simp
        rw [hf, linearIndependent_finSnoc]
        exact ⟨h3, hin⟩
      · have hmono : Submodule.span T.K' (Set.range fun a => η (w a)) ≤
            Submodule.span T.K' (Set.range fun a => η ((Fin.snoc w g : Fin (N + 1) → K) a)) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨a, rfl⟩
          exact ⟨a.castSucc, by simp⟩
        intro g' hg'
        rcases Finset.mem_insert.1 hg' with rfl | hg'
        · exact Submodule.subset_span ⟨Fin.last N, by simp⟩
        · exact hmono (h4 g' hg')

theorem exists_isOrthonormalFlagBasis_extend_span (hW : ExistsOrthonormalFlagBasis k p) (T : UltrametricSetting p η n n' j) (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (h₀ : Fin r → K)
    (hli : LinearIndependent T.K' (fun s => η (h₀ s))) (S : Finset K) :
    ∃ (M : ℕ) (hr : r ≤ M) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P), IsOrthonormalFlagBasis T h A ∧
      (∀ s, h (Fin.castLE hr s) = h₀ s) ∧ (∀ l : Fin M, r ≤ (l : ℕ) → h l ∈ S) ∧
      ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (h a)) := by
  obtain ⟨N, hrN, w, h1, h2, h3, h4⟩ := exists_linearIndependent_extend_span T h₀ hli S
  obtain ⟨M, hLenLe, h, A, hOrthonormalFlag, hpre, -⟩ := hW K P η n n' j T hB N w ∅ h3
  refine ⟨N, hrN, fun l => h (Fin.castLE hLenLe l), A.submatrix (Fin.castLE hLenLe) (Fin.castLE hLenLe),
    isOrthonormalFlagBasis_castLE T hLenLe hOrthonormalFlag, ?_, ?_, ?_⟩
  · intro s
    show h (Fin.castLE hLenLe (Fin.castLE hrN s)) = h₀ s
    rw [hpre]; exact h1 s
  · intro l hl
    show h (Fin.castLE hLenLe l) ∈ S
    rw [hpre]; exact h2 l hl
  · intro g hg
    simp only [hpre]
    exact h4 g hg

theorem mem_span_rows_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (l : Fin M) :
    η (h l) ∈ Submodule.span T.K' (Set.range fun a => ∑ m, A a m * η (h m)) := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  set V := Submodule.span T.K' (Set.range fun a => ∑ m, A a m * η (h m))
  have hx : (∑ m, A l m * η (h m)) ∈ V := Submodule.subset_span ⟨l, rfl⟩
  have hrest : (∑ m ∈ Finset.univ.erase l, A l m * η (h m)) ∈ V := by
    refine Submodule.sum_mem _ fun m hm => ?_
    rcases lt_trichotomy m l with hlt | heq | hgt
    · exact V.smul_mem (⟨A l m, hOrthonormalFlag.mem l m⟩ : T.K') (ih m hlt)
    · exact absurd heq (Finset.ne_of_mem_erase hm)
    · rw [hOrthonormalFlag.tri l m hgt, zero_mul]; exact V.zero_mem
  have hsplit := Finset.add_sum_erase Finset.univ (fun m => A l m * η (h m)) (Finset.mem_univ l)
  have hd := hOrthonormalFlag.diag l
  have hmem : (A l l)⁻¹ ∈ T.K' := T.K'.inv_mem (hOrthonormalFlag.mem l l)
  have key : η (h l) = (A l l)⁻¹ *
      ((∑ m, A l m * η (h m)) - ∑ m ∈ Finset.univ.erase l, A l m * η (h m)) := by
    rw [← hsplit]; field_simp [hd.2]; ring
  rw [key]
  exact V.smul_mem (⟨(A l l)⁻¹, hmem⟩ : T.K') (V.sub_mem hx hrest)

theorem exists_bounded_coords_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (z : P) (hz : z ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    ∃ c : Fin M → P, (∀ a, c a ∈ T.K' ∧ ‖c a‖ ≤ ‖z‖) ∧ z = ∑ a, c a * ∑ l, A a l * η (h l) := by
  have hle : Submodule.span T.K' (Set.range fun a => η (h a)) ≤
      Submodule.span T.K' (Set.range fun a => ∑ m, A a m * η (h m)) :=
    Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact mem_span_rows_of_isOrthonormalFlagBasis T hOrthonormalFlag l)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hle hz)
  have hz' : z = ∑ a, (c a : P) * ∑ l, A a l * η (h l) := by
    rw [← hc]; rfl
  refine ⟨fun a => (c a : P), fun a => ⟨(c a).2, ?_⟩, hz'⟩
  rw [hz']
  exact hOrthonormalFlag.orth (fun a => (c a : P)) (fun a => (c a).2) a

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end OrthonormalFlagBasis

section TateAlgebraDecomposition

section TateAlgebraEval

open MvPowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (K' : Subfield E)

lemma eval_C {R : Type u} [NormedCommRing R] [IsUltrametricDist R] {σ : Type} (φ : ↥K' →+* R)
    (w : σ → R) (c : ↥K') : eval φ w (C c) = φ c := by
  have := eval_ofPolynomial (φ := φ) (w := w) (MvPolynomial.C c)
  rwa [show ofPolynomial (MvPolynomial.C c) = (C c : TateAlgebra σ ↥K') from MvPolynomial.eval₂_C _ _ _,
    MvPolynomial.eval₂_C] at this

lemma exists_eval_eq_of_memTateAlgebra {N : ℕ} (z : Fin N → E) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' z ρ y) :
    ∃ f : TateAlgebra (Fin N) ↥K', ‖f‖ ≤ ρ ∧ eval K'.subtype z f = y := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hc 0).2
  let c' : MvPowerSeries (Fin N) ↥K' := fun I => ⟨coeff I c, (hc I).1⟩
  have hcc : ∀ I, coeff I c' = ⟨coeff I c, (hc I).1⟩ := fun I => rfl
  have hr' : Desingularization.NonarchimedeanAnalysis.IsRestricted c' := by
    intro ε hε
    refine (hr ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [hcc] at hI; exact hI
  have hmap : map K'.subtype c' = c := by
    ext I; rw [coeff_map, hcc]; rfl
  refine ⟨mk c' hr', ?_, ?_⟩
  · rw [norm_eq_supNorm, toSeries_mk]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le h0 fun I => by rw [hcc]; exact (hc I).2
  · rw [← hmap]; rfl

lemma memTateAlgebra_eval {N : ℕ} (z : Fin N → E) {ρ : ℝ} (f : TateAlgebra (Fin N) ↥K') (hf : ‖f‖ ≤ ρ) :
    MemTateAlgebra K' z ρ (eval K'.subtype z f) := by
  refine ⟨map K'.subtype (toSeries f), ?_, fun I => ⟨?_, ?_⟩, rfl⟩
  · intro ε hε
    refine (isRestricted_toSeries f ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, coeff_map] at hI ⊢
    exact hI
  · rw [coeff_map]; exact (coeff I (toSeries f)).2
  · rw [coeff_map]; exact (norm_coeff_toSeries_le f I).trans hf

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (K' : Subfield E)

lemma exists_eval_eq_of_memTateAlgebra_comp (hK' : IsClosed (K' : Set E)) {M m : ℕ} (x : Fin M → E) (hx : ∀ a, ‖x a‖ ≤ 1)
    (w : Fin m → E) (fw : Fin m → TateAlgebra (Fin M) ↥K') (hfw : ∀ l, ‖fw l‖ ≤ 1)
    (hfw' : ∀ l, eval K'.subtype x (fw l) = w l) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) :
    ∃ f : TateAlgebra (Fin M) ↥K', ‖f‖ ≤ ρ ∧ eval K'.subtype x f = y := by
  have : CompleteSpace ↥K' := hK'.completeSpace_coe
  have hφ : ∀ c : ↥K', ‖K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  have h1 : ‖(1 : E)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨g, hg, rfl⟩ := exists_eval_eq_of_memTateAlgebra K' w h
  have hC : ∀ c : ↥K', ‖C (σ := Fin M) c‖ ≤ ‖c‖ := fun c => (norm_C c).le
  refine ⟨eval C fw g, (norm_eval_le hC norm_one_le hfw g).trans hg, ?_⟩
  have := map_eval hC norm_one_le hfw (evalHom hφ h1 hx) (continuous_eval hφ h1 hx) g
  rw [evalHom_apply] at this
  rw [this]
  congr 1
  · ext c; simp [eval_C]
  · funext l; simp [hfw']

lemma eval_mem_of_isClosed_subring {M : ℕ} (x : Fin M → E) (hx : ∀ a, ‖x a‖ ≤ 1) (A : Subring E)
    (hA : IsClosed (A : Set E)) (hxA : ∀ a, x a ∈ A) (hKA : ∀ c ∈ K', c ∈ A)
    (f : TateAlgebra (Fin M) ↥K') : eval K'.subtype x f ∈ A := by
  have h := Desingularization.LogResolution.DeckTransformations.TateFractionField.mem_tateAlgebra_of_memTateAlgebra hx (memTateAlgebra_eval K' x f le_rfl)
  have hPW : (Desingularization.LogResolution.DeckTransformations.TateFractionField.polynomialValues K' x : Set E) ⊆ A := by
    rintro _ ⟨Q, rfl⟩
    exact MvPolynomial.eval₂_mem (fun I _ => hKA _ (Q.coeff I).2) (fun i => hxA i)
  have := closure_minimal hPW hA
  rw [← Desingularization.LogResolution.DeckTransformations.TateFractionField.coe_tateAlgebra_eq_closure] at this
  exact this h

end

end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end TateAlgebraEval

section TateAlgebraDecomposition

open MvPowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

set_option synthInstance.maxHeartbeats 400000 in
theorem memTateAlgebra_of_mem_of_decomposition {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (K' : Subfield E) (hK' : IsClosed (K' : Set E)) (A : Subring E) (hA : IsClosed (A : Set E))
    {M m s : ℕ} (x : Fin M → E) (w : Fin m → E) (b b' : Fin s → E)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hxA : ∀ a, x a ∈ A) (hKA : ∀ c ∈ K', c ∈ A)
    (hw : ∀ l, MemTateAlgebra K' x 1 (w l)) (hb' : ∀ i, MemTateAlgebra K' x 1 (b' i))
    (hbA : ∀ i, b i ∈ A) (hbb : ∀ i, ‖b i - b' i‖ < 1)
    (hdec : ∀ y ∈ A, ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i) :
    ∀ y ∈ A, MemTateAlgebra K' x ‖y‖ y := by
  classical
  have : CompleteSpace ↥K' := hK'.completeSpace_coe
  have hφ : ∀ c : ↥K', ‖K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  have h1 : ‖(1 : E)‖ ≤ 1 := by rw [norm_one]
  choose fw hfw hfw' using fun l => exists_eval_eq_of_memTateAlgebra K' x (hw l)
  choose fb hfb hfb' using fun i => exists_eval_eq_of_memTateAlgebra K' x (hb' i)
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ i, ‖b i - b' i‖ ≤ δ := by
    rcases isEmpty_or_nonempty (Fin s) with hs | hs
    · exact ⟨0, le_rfl, zero_lt_one, fun i => isEmptyElim i⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖b i - b' i‖)
      exact ⟨_, norm_nonneg _, hbb i0, hi0⟩
  have hmem : ∀ f, eval K'.subtype x f ∈ A := eval_mem_of_isClosed_subring K' x hx A hA hxA hKA
  have hstep : ∀ a : A, ∃ f : TateAlgebra (Fin M) ↥K', ‖f‖ ≤ ‖(a : E)‖ ∧
      ‖(a : E) - eval K'.subtype x f‖ ≤ δ * ‖(a : E)‖ := by
    intro a
    obtain ⟨c, hc, hca⟩ := hdec a a.2
    choose fc hfc hfc' using fun i => exists_eval_eq_of_memTateAlgebra_comp K' hK' x hx w fw hfw hfw' (hc i)
    refine ⟨∑ i, fc i * fb i, ?_, ?_⟩
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      calc ‖fc i * fb i‖ ≤ ‖fc i‖ * ‖fb i‖ := norm_mul_le _ _
        _ ≤ ‖(a : E)‖ * 1 := mul_le_mul (hfc i) (hfb i) (norm_nonneg _) (norm_nonneg _)
        _ = ‖(a : E)‖ := mul_one _
    · have hev : eval K'.subtype x (∑ i, fc i * fb i) = ∑ i, c i * b' i := by
        rw [← evalHom_apply hφ h1 hx, map_sum]
        simp only [map_mul, evalHom_apply, hfc', hfb']
      have heq : (a : E) - ∑ i, c i * b' i = ∑ i, c i * (b i - b' i) := by
        rw [hca]; simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hev, heq]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hδ0 (norm_nonneg _)) fun i _ => ?_
      have hci : ‖c i‖ ≤ ‖(a : E)‖ := by
        rw [← hfc' i]; exact (norm_eval_le hφ h1 hx _).trans (hfc i)
      rw [norm_mul, mul_comm δ]
      exact mul_le_mul hci (hδ i) (norm_nonneg _) (norm_nonneg _)
  choose g hg1 hg2 using hstep
  let nxt : A → A := fun a => ⟨a - eval K'.subtype x (g a), A.sub_mem a.2 (hmem _)⟩
  intro y hy
  let z : ℕ → A := fun k => nxt^[k] ⟨y, hy⟩
  have hzs : ∀ k, ((z (k + 1) : A) : E) = z k - eval K'.subtype x (g (z k)) := fun k => by
    simp only [z]; rw [Function.iterate_succ_apply']
  have hz : ∀ k, ‖((z k : A) : E)‖ ≤ δ ^ k * ‖y‖ := by
    intro k
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [hzs k]
      calc _ ≤ δ * ‖((z k : A) : E)‖ := hg2 _
        _ ≤ δ * (δ ^ k * ‖y‖) := mul_le_mul_of_nonneg_left ih hδ0
        _ = δ ^ (k + 1) * ‖y‖ := by ring
  let t : ℕ → TateAlgebra (Fin M) ↥K' := fun k => g (z k)
  have ht : ∀ k, ‖t k‖ ≤ δ ^ k * ‖y‖ := fun k => (hg1 _).trans (hz k)
  have hsum : Summable t :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hδ0 hδ1).mul_right ‖y‖) ht
  have hnorm : ‖∑' k, t k‖ ≤ ‖y‖ :=
    Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan.norm_tsum_le_of_norm_le (norm_nonneg _) fun k =>
      (ht k).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hδ0 hδ1.le))
  have key : eval K'.subtype x (∑' k, t k) = y := by
    have h2 := (hsum.hasSum.map (evalHom hφ h1 hx) (continuous_eval hφ h1 hx)).tendsto_sum_nat
    have hps : ∀ n, ∑ i ∈ Finset.range n, ((evalHom hφ h1 hx) ∘ t) i = y - ((z n : A) : E) := by
      intro n
      have : ∀ i, ((evalHom hφ h1 hx) ∘ t) i = ((z i : A) : E) - ((z (i + 1) : A) : E) := by
        intro i; simp only [Function.comp_apply, evalHom_apply, t, hzs i]; ring
      simp only [this]
      rw [Finset.sum_range_sub']; rfl
    simp only [hps] at h2
    have hz0 : Tendsto (fun n => ((z n : A) : E)) atTop (𝓝 0) := by
      refine squeeze_zero_norm hz ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const ‖y‖
    have h3 : Tendsto (fun n => y - ((z n : A) : E)) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub hz0
    rw [← evalHom_apply hφ h1 hx]
    exact tendsto_nhds_unique h2 h3
  have := memTateAlgebra_eval K' x (∑' k, t k) hnorm
  rwa [key] at this

end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end TateAlgebraDecomposition

end TateAlgebraDecomposition

section SpanRangeSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.PolydiscAutomorphisms.SubstitutionInverse

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma isClosed_coeffField [CompleteSpace P] (T : UltrametricSetting p η n n' j) : IsClosed (T.K' : Set P) := by
  have : CompleteSpace T.K' := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.sph
  exact (completeSpace_coe_iff_isComplete.1 this).isClosed

def spanRangeSubring (T : UltrametricSetting p η n n' j) : Subring P where
  carrier := Submodule.span T.K' (Set.range η)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g', rfl⟩ := hy
        exact Submodule.subset_span ⟨g * g', map_mul η g g'⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, map_one η⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  neg_mem' := Submodule.neg_mem _

lemma mem_spanRangeSubring_of_mem_coeffField (T : UltrametricSetting p η n n' j) {c : P} (hc : c ∈ T.K') : c ∈ spanRangeSubring T := by
  have : c = (⟨c, hc⟩ : T.K') • η 1 := by rw [map_one, Subfield.smul_def, smul_eq_mul, mul_one]
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

lemma mem_span_of_mem_closure (T : UltrametricSetting p η n n' j) {z : P}
    (hz : z ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) :
    z ∈ Submodule.span T.K' (Set.range η) := by
  have : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ spanRangeSubring T := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨g, rfl⟩)
    · exact mem_spanRangeSubring_of_mem_coeffField T hy
    · exact Submodule.subset_span ⟨g, rfl⟩
  exact this hz

lemma exists_finset_of_mem_span (T : UltrametricSetting p η n n' j) {z : P} (hz : z ∈ Submodule.span T.K' (Set.range η)) :
    ∃ S : Finset K, ∀ V : Submodule T.K' P, (∀ g ∈ S, η g ∈ V) → z ∈ V := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  exact ⟨c.support, fun V hV => Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (hV g hg)⟩

lemma exists_mvPolynomial_eval₂_eq_of_mem_adjoin (T : UltrametricSetting p η n n' j) {M : ℕ} (x : Fin M → P) (G : Set K)
    (hG : ∀ g ∈ G, η g ∈ Submodule.span T.K' (Set.range x)) :
    ∀ g ∈ Algebra.adjoin T.B₀ G, ∃ Q : MvPolynomial (Fin M) T.K',
      MvPolynomial.eval₂ T.K'.subtype x Q = η g := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 (hG g hg)
    refine ⟨∑ a, MvPolynomial.C (c a) * MvPolynomial.X a, ?_⟩
    rw [← hc]
    simp [MvPolynomial.eval₂_sum, Subfield.smul_def]
  | algebraMap b =>
    refine ⟨MvPolynomial.C ⟨η (algebraMap T.B₀ K b), T.B₀_le _ (by simp)⟩, ?_⟩
    rw [MvPolynomial.eval₂_C]; rfl
  | add a b _ _ ha hb =>
    obtain ⟨Q1, h1⟩ := ha; obtain ⟨Q2, h2⟩ := hb
    exact ⟨Q1 + Q2, by rw [MvPolynomial.eval₂_add, h1, h2, map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨Q1, h1⟩ := ha; obtain ⟨Q2, h2⟩ := hb
    exact ⟨Q1 * Q2, by rw [MvPolynomial.eval₂_mul, h1, h2, map_mul]⟩

lemma eval₂_mem_closure (T : UltrametricSetting p η n n' j) {M : ℕ} (x : Fin M → P)
    (Q : MvPolynomial (Fin M) T.K') :
    MvPolynomial.eval₂ T.K'.subtype x Q ∈ Subring.closure ((T.K' : Set P) ∪ Set.range x) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact Subring.subset_closure (Or.inl c.2)
  | add f g hf hg => rw [MvPolynomial.eval₂_add]; exact Subring.add_mem _ hf hg
  | mul_X f a hf =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact Subring.mul_mem _ hf (Subring.subset_closure (Or.inr ⟨a, rfl⟩))

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end SpanRangeSubring

section SpanImageSubring

section ClosedGeneratedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ}

def closedGeneratedSubring (T : UltrametricSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma isClosed_closedGeneratedSubring (T : UltrametricSetting p η n n' j) : IsClosed (closedGeneratedSubring T : Set P) :=
  Subring.isClosed_topologicalClosure _

lemma mem_closedGeneratedSubring_of_mem_coeffField (T : UltrametricSetting p η n n' j) : ∀ c ∈ T.K', c ∈ closedGeneratedSubring T := fun c hc =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hc))

variable [CompleteSpace P] [CharP P p]

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end ClosedGeneratedSubring

section SpanImageSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {M : ℕ}

lemma norm_ofPolynomial_sum_C_mul_X_le (c : Fin M → F) {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ∀ a, ‖c a‖ ≤ ρ) :
    ‖(ofPolynomial (∑ a, MvPolynomial.C (c a) * MvPolynomial.X a) : TateAlgebra (Fin M) F)‖ ≤ ρ := by
  classical
  rw [norm_eq_supNorm, toSeries_ofPolynomial]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun I => ?_
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
  split_ifs
  · rw [mul_one]; exact hc a
  · rw [mul_zero, norm_zero]; exact hρ

lemma eval₂_sum_C_mul_X {E : Type u} [CommRing E] (ι : F →+* E) (x : Fin M → E) (c : Fin M → F) :
    MvPolynomial.eval₂ ι x (∑ a, MvPolynomial.C (c a) * MvPolynomial.X a) = ∑ a, ι (c a) * x a := by
  simp [MvPolynomial.eval₂_sum]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma exists_mvPolynomial_bounded_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (z : P) (hz : z ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    ∃ Q : MvPolynomial (Fin M) T.K', MvPolynomial.eval₂ T.K'.subtype
      (fun a => ∑ l, A a l * η (h l)) Q = z ∧ ‖(ofPolynomial Q : TateAlgebra (Fin M) T.K')‖ ≤ ‖z‖ := by
  obtain ⟨c, hc, rfl⟩ := exists_bounded_coords_of_isOrthonormalFlagBasis T hOrthonormalFlag z hz
  refine ⟨∑ a, MvPolynomial.C (⟨c a, (hc a).1⟩ : T.K') * MvPolynomial.X a, ?_, ?_⟩
  · rw [eval₂_sum_C_mul_X]; rfl
  · exact norm_ofPolynomial_sum_C_mul_X_le _ (norm_nonneg _) fun a => (hc a).2

def spanImageSubring (T : UltrametricSetting p η n n' j) (S : Subring K) : Subring P where
  carrier := Submodule.span T.K' (η '' S)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g', hg', rfl⟩ := hy
        exact Submodule.subset_span ⟨g * g', S.mul_mem hg hg', map_mul η g g'⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, S.one_mem, map_one η⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  neg_mem' := Submodule.neg_mem _

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring

end SpanImageSubring

end SpanImageSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse

set_option maxHeartbeats 1600000 in
theorem frameExtendsIndependent {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : ExistsOrthonormalFlagBasis k p) (hI : KernelInSqAddPolyRelations.{u} p) (hTG : TateSubmoduleNormedGenerators.{u}) (hEt : ExistsEtalePresentation.{u} p)
    (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) : FrameExtendsIndependent k p := by
  intro K P _ _ _ _ _ η n n' j m T hHyp r h₀ h00 hli
  classical
  have : CompleteSpace P := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CompleteSpace T.K' := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.sph
  have hK := isClosed_coeffField T.toUltrametricSetting
  have hKA := mem_closedGeneratedSubring_of_mem_coeffField T.toUltrametricSetting
  set CL := Subring.closure ((T.K' : Set P) ∪ Set.range η) with hCL
  have hCLA : CL ≤ closedGeneratedSubring T.toUltrametricSetting := Subring.le_topologicalClosure _
  obtain ⟨M1, h1, A1, hWF1, hAffW, -, -⟩ := hHyp ∅
  obtain ⟨W, s, b, hW1, hGw, hbA, hdec⟩ := hAffW
  set x1 : Fin M1 → P := fun a => ∑ l, A1 a l * η (h1 l) with hx1
  set w : Fin m → P := fun l => MvPolynomial.eval x1 (W l) with hw
  have hx1S : ∀ a, x1 a ∈ CL := fun a => Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (hWF1.mem a l)))
      (Subring.subset_closure (Or.inr ⟨h1 l, rfl⟩))
  have hwS : ∀ l, w l ∈ CL := fun l => by
    obtain ⟨Wf, hWf⟩ := exists_map_subtype_eq_of_coeff_mem T.K' (W l) fun I => (hW1 l I).1
    have e : w l = MvPolynomial.eval₂ T.K'.subtype x1 Wf := by
      rw [hw]; simp only; rw [← hWf, MvPolynomial.eval_map]
    rw [e]
    refine (Subring.closure_le.2 ?_) (eval₂_mem_closure T.toUltrametricSetting x1 Wf)
    rintro z (hz | ⟨a, rfl⟩)
    · exact Subring.subset_closure (Or.inl hz)
    · exact hx1S a
  have hb' : ∀ i, ∃ b' ∈ CL, ‖b i - b'‖ < 1 := fun i => by
    obtain ⟨b', hb', hd⟩ := Metric.mem_closure_iff.1 (hbA i).1 1 one_pos
    exact ⟨b', hb', by rw [← dist_eq_norm]; exact hd⟩
  choose b' hb'S hb'1 using hb'
  choose Sw hSw using fun l => exists_finset_of_mem_span T.toUltrametricSetting (mem_span_of_mem_closure T.toUltrametricSetting (hwS l))
  choose Sb hSb using fun i => exists_finset_of_mem_span T.toUltrametricSetting (mem_span_of_mem_closure T.toUltrametricSetting (hb'S i))
  obtain ⟨y, hy⟩ := T.ysep
  set S0 : Finset K := Finset.univ.image h₀ ∪ Finset.univ.biUnion Sw ∪ Finset.univ.biUnion Sb ∪
    Finset.univ.image (fun c => (T.an.ss c : K)) with hS0
  obtain ⟨Mg, g, hSg, htbg, hyg, hfrac, τA, hτA, hτpb⟩ :=
    exists_ringAdjoin_pBasis_of_finset T.an.kst T.an.s0 T.an.ss T.an.pbst T.an.fin T.tb y hy S0
  set G : Finset K := Finset.univ.image g with hGdef
  have hgG : ∀ i, g i ∈ G := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSG : ∀ z ∈ S0, z ∈ G := fun z hz => by obtain ⟨i, rfl⟩ := hSg z hz; exact hgG i
  obtain ⟨M, hr, h, initialFrame, hWF0, hpre, hS, hspanG⟩ := exists_isOrthonormalFlagBasis_extend_span hW T.toUltrametricSetting T.big h₀ hli G
  have hM0 : 0 < M := lt_of_lt_of_le (Nat.succ_pos r) hr
  have hh0 : h ⟨0, hM0⟩ = 1 := by
    have e1 : (⟨0, hM0⟩ : Fin M) = Fin.castLE hr 0 := Fin.ext rfl
    rw [e1, hpre, h00]
  obtain ⟨A, hOrthonormalFlag, hA00⟩ := exists_isOrthonormalFlagBasis_apply_zero_zero_eq_one T.toUltrametricSetting hWF0 hM0 hh0
  set x : Fin M → P := fun a => ∑ l, A a l * η (h l) with hxdef
  have hhG : ∀ l, h l ∈ G := by
    intro l
    by_cases hl : r + 1 ≤ (l : ℕ)
    · exact hS l hl
    · have e : l = Fin.castLE hr ⟨l, by omega⟩ := Fin.ext rfl
      rw [e, hpre]
      exact hSG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  set V := Submodule.span T.K' (Set.range fun a => η (h a)) with hV
  have hx : ∀ a, ‖x a‖ ≤ 1 := hOrthonormalFlag.le
  have hxS : ∀ a, x a ∈ CL := fun a => Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (hOrthonormalFlag.mem a l)))
      (Subring.subset_closure (Or.inr ⟨h l, rfl⟩))
  have hxA : ∀ a, x a ∈ closedGeneratedSubring T.toUltrametricSetting := fun a => hCLA (hxS a)
  have hwV : ∀ l, w l ∈ V := fun l => hSw l V fun g' hg' => hspanG g' (hSG _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hg'⟩)))))
  have hb'V : ∀ i, b' i ∈ V := fun i => hSb i V fun g' hg' => hspanG g' (hSG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hg'⟩))))
  have linInTate : ∀ z ∈ V, MemTateAlgebra T.K' x ‖z‖ z := fun z hz => by
    obtain ⟨Q, hQ, hQn⟩ := exists_mvPolynomial_bounded_of_isOrthonormalFlagBasis T.toUltrametricSetting hOrthonormalFlag z hz
    have := memTateAlgebra_eval T.K' x (ofPolynomial Q) hQn
    rwa [eval_ofPolynomial, hQ] at this
  have hw1 : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hbn : ∀ i, ‖b' i‖ ≤ 1 := fun i => by
    have e : b' i = b i + -(b i - b' i) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbA i).2 ?_)
    rw [norm_neg]; exact (hb'1 i).le
  have haffx : ∀ z ∈ closedGeneratedSubring T.toUltrametricSetting, MemTateAlgebra T.K' x ‖z‖ z :=
    memTateAlgebra_of_mem_of_decomposition T.K' hK (closedGeneratedSubring T.toUltrametricSetting) (isClosed_closedGeneratedSubring _) x w b b' hx hxA hKA
      (fun l => TateFractionField.memTateAlgebra_mono (linInTate _ (hwV l)) (hw1 l))
      (fun i => TateFractionField.memTateAlgebra_mono (linInTate _ (hb'V i)) (hbn i)) (fun i => (hbA i).1) hb'1 hdec
  have hgV : ∀ i, η (g i) ∈ V := fun i => hspanG _ (hgG i)
  choose ca hca using fun i => (Submodule.mem_span_range_iff_exists_fun T.K').1 (hgV i)
  obtain ⟨N, hN⟩ := exists_degree_bound_of_norm_eval_lt_one T.K' x
  obtain ⟨nf, f, hf⟩ := exists_finite_generators_ker (MvPolynomial.eval₂Hom T.an.kst.subtype (Sum.elim h g))
  have hAR : Subring.closure ((T.an.kst : Set K) ∪ Set.range h ∪ Set.range g) =
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin T.an.kst g := by
    apply le_antisymm
    · rw [Subring.closure_le]
      rintro z ((hz | ⟨l, rfl⟩) | ⟨i, rfl⟩)
      · exact Subring.subset_closure (Or.inl hz)
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hhG l)
        rw [← hi]; exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
      · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
    · rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin, Subring.closure_le]
      rintro z (hz | ⟨i, rfl⟩)
      · exact Subring.subset_closure (Or.inl (Or.inl hz))
      · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  refine ⟨{
      M := M
      h := h
      A := A
      A_mem := hOrthonormalFlag.mem
      diag := hOrthonormalFlag.diag
      tri := hOrthonormalFlag.tri
      one := ⟨⟨0, hM0⟩, rfl, hh0⟩
      x := x
      x_eq := fun a => rfl
      x_le := hOrthonormalFlag.le
      orth := hOrthonormalFlag.orth
      aff := fun z hz => haffx z hz
      gen := trivial
      N := N
      rel := hN
      M1 := Mg
      h1 := g
      a := Matrix.of fun i l => ((ca i l : T.K') : P)
      a_mem := fun i l => (ca i l).2
      a_eq := fun i => by
        rw [← hca i]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Subfield.smul_def, smul_eq_mul, Matrix.of_apply]
      tb_mem := htbg
      ss_mem := fun c => Or.inr (hSg _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
      Aring := Subring.closure ((T.an.kst : Set K) ∪ Set.range h ∪ Set.range g)
      Aring_eq := rfl
      frac := by rw [hAR]; exact hfrac
      ypb := ⟨m, y, fun i => by
          obtain ⟨i', hi'⟩ := hyg i
          rw [← hi']; exact Subring.subset_closure (Or.inr ⟨i', rfl⟩),
        by rw [hAR]; exact existsUnique_pBasis_expansion_of_isPBasis _ _ τA hτA hτpb⟩
      nf := nf
      f := f
      f_ker := fun F' => by rw [← hf F', MvPolynomial.coe_eval₂Hom]
      A00 := hA00 }, hr, fun s' => hpre s'⟩

end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
