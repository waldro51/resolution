module

public import Desingularization.LogResolution.ContractionFlows.ZeroConstantSubstitution

@[expose] public section

section IntegralLift

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {R : Type u} [CommRing R]

lemma eq_C_add_C_mul_X_add_X_sq_mul (f : PowerSeries R) : f = PowerSeries.C (PowerSeries.coeff 0 f) +
    PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X +
    PowerSeries.X ^ 2 * PowerSeries.mk (fun n => PowerSeries.coeff (n + 2) f) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_X_pow_mul']
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

lemma coeff_one_subst {e f : PowerSeries R} (he : PowerSeries.constantCoeff e = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst e f) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 e := by
  have hS : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he
  obtain ⟨e', rfl⟩ := PowerSeries.X_dvd_iff.2 he
  conv_lhs => rw [eq_C_add_C_mul_X_add_X_sq_mul f]
  rw [PowerSeries.subst_add hS, PowerSeries.subst_add hS, PowerSeries.subst_mul hS,
    PowerSeries.subst_mul hS, PowerSeries.subst_pow hS, PowerSeries.subst_X hS]
  rw [show PowerSeries.subst (PowerSeries.X * e') (PowerSeries.C (PowerSeries.coeff 0 f)) =
      PowerSeries.C (PowerSeries.coeff 0 f) from PowerSeries.subst_C _,
    show PowerSeries.subst (PowerSeries.X * e') (PowerSeries.C (PowerSeries.coeff 1 f)) =
      PowerSeries.C (PowerSeries.coeff 1 f) from PowerSeries.subst_C _]
  rw [mul_pow, mul_assoc, map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul]
  simp [PowerSeries.coeff_succ_X_mul, mul_comm]

lemma constantCoeff_subst {e f : PowerSeries R} (he : PowerSeries.constantCoeff e = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst e f) = PowerSeries.constantCoeff f := by
  have hS : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
  rw [PowerSeries.subst_add hS, PowerSeries.subst_mul hS, PowerSeries.subst_X hS,
    show PowerSeries.subst e (PowerSeries.C (PowerSeries.constantCoeff f)) =
      PowerSeries.C (PowerSeries.constantCoeff f) from PowerSeries.subst_C _]
  simp [he]

end

section
variable {K : Type u} [Field K]

lemma subst_ne_zero {a e : PowerSeries K} (ha : a ≠ 0) (he : e ≠ 0) (he0 : PowerSeries.constantCoeff e = 0) :
    PowerSeries.subst e a ≠ 0 := by
  have hS : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := a), PowerSeries.subst_mul hS,
    PowerSeries.subst_pow hS, PowerSeries.subst_X hS]
  refine mul_ne_zero (pow_ne_zero _ he) fun h => ?_
  have := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_subst he0, map_zero, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff] at this
  exact ha this

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def liftToIntegers (f : PowerSeries P) (hf : CoeffNormLeOne f) : PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun I => ⟨MvPowerSeries.coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hf I)⟩

lemma map_subtype_lift (f : PowerSeries P) (hf : CoeffNormLeOne f) : PowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (liftToIntegers f hf) = f := by
  ext n; rfl

lemma map_subtype_injective {f g : PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)}
    (h : PowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype f = PowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype g) : f = g := by
  ext n
  have := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact this

lemma lift_subst {e f : PowerSeries P} (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0) (hf : CoeffNormLeOne f)
    (hef : CoeffNormLeOne (PowerSeries.subst e f)) : liftToIntegers (PowerSeries.subst e f) hef = PowerSeries.subst (liftToIntegers e he) (liftToIntegers f hf) := by
  have h0 : PowerSeries.constantCoeff (liftToIntegers e he) = 0 := Subtype.ext (by
    show MvPowerSeries.coeff 0 e = 0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact he0)
  apply map_subtype_injective
  rw [map_subtype_lift]
  show _ = MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (PowerSeries.subst (liftToIntegers e he) (liftToIntegers f hf))
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  have h1 : MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (liftToIntegers e he) = e := map_subtype_lift e he
  rw [h1, map_subtype_lift]

lemma exists_norm_coeff_subst_eq_one {e f : PowerSeries P} (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (heu : ∃ n, ‖PowerSeries.coeff n e‖ = 1) (hf : CoeffNormLeOne f) (hfu : ∃ n, ‖PowerSeries.coeff n f‖ = 1) :
    ∃ n, ‖PowerSeries.coeff n (PowerSeries.subst e f)‖ = 1 := by
  have hef : CoeffNormLeOne (PowerSeries.subst e f) := coeffNormLeOne_subst_of_constantCoeff_eq_zero (fun _ => he0) (fun _ => he) hf
  set ρ := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
  have key : ∀ g (hg : CoeffNormLeOne g), (∃ n, ‖PowerSeries.coeff n g‖ = 1) ↔ PowerSeries.map ρ (liftToIntegers g hg) ≠ 0 := by
    intro g hg; constructor
    · rintro ⟨n, hn⟩ h
      have := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_map, map_zero] at this
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 hn this
    · intro h
      obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (PowerSeries.map ρ (liftToIntegers g hg)) ≠ 0 := by
        by_contra hc; simp only [not_exists, not_not] at hc; exact h (PowerSeries.ext fun n => by rw [hc n, map_zero])
      rw [PowerSeries.coeff_map] at hn
      exact ⟨n, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hn⟩
  rw [key _ hef, lift_subst he he0 hf hef]
  have h0 : PowerSeries.constantCoeff (liftToIntegers e he) = 0 := Subtype.ext (by
    show MvPowerSeries.coeff 0 e = 0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact he0)
  show MvPowerSeries.map ρ (PowerSeries.subst (liftToIntegers e he) (liftToIntegers f hf)) ≠ 0
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  refine subst_ne_zero ((key f hf).1 hfu) ((key e he).1 heu) ?_
  show ρ (PowerSeries.constantCoeff (liftToIntegers e he)) = 0
  rw [h0, map_zero]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end IntegralLift

section ArtinSchreierConjugation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {R : Type u} [NormedField R] {j : ℕ}

lemma constantCoeff_artinSchreier {p : ℕ} (hp : 0 < p) (a : Fin j) (π : R) (m : Fin j) :
    constantCoeff (artinSchreierSubst p a π m : MvPowerSeries (Fin j) R) = 0 := by
  unfold artinSchreierSubst; split_ifs <;> simp [hp.ne']

lemma map_artinSchreier {S : Type u} [NormedField S] (h : R →+* S) (p : ℕ) (a : Fin j) (π : R) (m : Fin j) :
    map h (artinSchreierSubst p a π m : MvPowerSeries (Fin j) R) = artinSchreierSubst p a (h π) m := by
  unfold artinSchreierSubst; split_ifs <;> simp

lemma subst_artinSchreierSubst {p : ℕ} {σ : Type} {x : Fin j → MvPowerSeries σ R} (hx : ∀ m, constantCoeff (x m) = 0)
    (a : Fin j) (π : R) (m : Fin j) :
    subst x (artinSchreierSubst p a π m : MvPowerSeries (Fin j) R) = if m = a then x a ^ p - C (π ^ (p - 1)) * x a else x m := by
  unfold artinSchreierSubst
  split_ifs with h
  · subst h
    rw [subst_sub (hasSubst_of_constantCoeff_eq_zero hx), subst_pow (hasSubst_of_constantCoeff_eq_zero hx), subst_mul (hasSubst_of_constantCoeff_eq_zero hx), subst_X_of_constantCoeff_eq_zero hx, subst_C]
  · exact subst_X_of_constantCoeff_eq_zero hx m

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma coeffNormLeOne_artinSchreier {p : ℕ} (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) (m : Fin j) : CoeffNormLeOne (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold artinSchreierSubst
  split_ifs
  · exact coeffNormLeOne_sub (coeffNormLeOne_pow (coeffNormLeOne_X _) _)
      (coeffNormLeOne_mul (coeffNormLeOne_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ)) (coeffNormLeOne_X _))
  · exact coeffNormLeOne_X _

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma subst_map_subst {Q : Type u} [CommRing Q] (i : P →+* Q) {σ : Type} [Finite σ] {e g : PowerSeries P}
    {θ : MvPowerSeries σ Q} (he0 : PowerSeries.constantCoeff e = 0) (hθ0 : constantCoeff θ = 0) :
    PowerSeries.subst θ (PowerSeries.map i (PowerSeries.subst e g)) =
      PowerSeries.subst (PowerSeries.subst θ (PowerSeries.map i e)) (PowerSeries.map i g) := by
  show subst (fun _ : Unit => θ) (map i (subst (fun _ : Unit => e) g)) =
    subst (fun _ : Unit => subst (fun _ : Unit => θ) (map i e)) (map i g)
  rw [map_subst (fun _ => he0) i, subst_subst (fun _ => constantCoeff_map_eq_zero i he0) (fun _ => hθ0)]

noncomputable def artinSchreierLevelMap (p : ℕ) (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun n => subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v n)

lemma constantCoeff_artinSchreierConj {p : ℕ} (hp : 0 < p) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv0 : ∀ m, constantCoeff (v m) = 0) (a : Fin j)
    (π : P) (n : Fin j) : constantCoeff (artinSchreierLevelMap p v a π n) = 0 :=
  constantCoeff_subst_eq_zero (constantCoeff_artinSchreier hp a π) (hv0 n)

lemma coeffNormLeOne_artinSchreierConj {p : ℕ} (hp : 0 < p) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hvI : ∀ m, CoeffNormLeOne (v m)) (a : Fin j)
    {π : P} (hπ : ‖π‖ ≤ 1) (n : Fin j) : CoeffNormLeOne (artinSchreierLevelMap p v a π n) :=
  coeffNormLeOne_subst_of_constantCoeff_eq_zero (constantCoeff_artinSchreier hp a π) (coeffNormLeOne_artinSchreier a hπ) (hvI n)

lemma subst_artinSchreierConj_of_subst_eq_X {p : ℕ} (hp : 0 < p) {v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv0 : ∀ m, constantCoeff (v m) = 0)
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hvd : ∀ m, subst v (d m) = X m) (a : Fin j) (π : P) (n : Fin j) :
    subst (artinSchreierLevelMap p v a π) (d n) = artinSchreierSubst p a π n := by
  unfold artinSchreierLevelMap
  rw [← subst_subst hv0 (constantCoeff_artinSchreier hp a π), hvd n, subst_X_of_constantCoeff_eq_zero (constantCoeff_artinSchreier hp a π)]

theorem isLeaf_subst_artinSchreierConj {p : ℕ} (hp : 0 < p) (F' v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1)
    (U u' : Fin j → PowerSeries P) (A' e y : PowerSeries P)
    (hv0 : ∀ m, constantCoeff (v m) = 0) (hvI : ∀ m, CoeffNormLeOne (v m))
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hdI : ∀ m, CoeffNormLeOne (d m))
    (hdv : ∀ m, subst d (v m) = X m) (hvd : ∀ m, subst v (d m) = X m)
    (hL : IsUniversalLeafDisc F' U u' A') (hE : IsArtinSchreierUniversal p π (subst u' (d a)) e y)
    (hy0 : PowerSeries.constantCoeff y = 0) :
    IsUniversalLeafDisc (fun m => subst (artinSchreierLevelMap p v a π) (F' m)) U
      (fun m => if m = a then y else PowerSeries.subst e (subst u' (d m))) (PowerSeries.subst e A') := by
  obtain ⟨hu', hA'I, hA'0, hA'u, hA'1, hA'eq, hA'univ⟩ := hL
  obtain ⟨he0, heI, heu, he1, hyI, hyeq, hEuniv⟩ := hE
  set ut : Fin j → PowerSeries P := fun n => subst u' (d n) with hut
  set u : Fin j → PowerSeries P := fun m => if m = a then y else PowerSeries.subst e (ut m) with hu
  have hu'0 : ∀ m, constantCoeff (u' m) = 0 := fun m => (hu' m).2
  have hu'I : ∀ m, CoeffNormLeOne (u' m) := fun m => (hu' m).1
  have hut0 : ∀ m, constantCoeff (ut m) = 0 := fun m => constantCoeff_subst_eq_zero hu'0 (hd0 m)
  have hutI : ∀ m, CoeffNormLeOne (ut m) := fun m => coeffNormLeOne_subst_of_constantCoeff_eq_zero hu'0 hu'I (hdI m)
  have he0' : ∀ _ : Unit, constantCoeff e = 0 := fun _ => he0
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by
    simp only [hu]; split_ifs
    · exact hy0
    · exact constantCoeff_subst_eq_zero he0' (hut0 m)
  have huI : ∀ m, CoeffNormLeOne (u m) := fun m => by
    simp only [hu]; split_ifs
    · exact hyI
    · exact coeffNormLeOne_subst_of_constantCoeff_eq_zero he0' (fun _ => heI) (hutI m)
  have hg0 := constantCoeff_artinSchreierConj hp hv0 a π
  have K1 : ∀ n, subst u (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun _ : Unit => e) (ut n) := fun n => by
    rw [subst_artinSchreierSubst hu0]
    split_ifs with h
    · subst h; simp only [hu, if_pos rfl]; exact hyeq
    · simp only [hu, if_neg h]; rfl
  have K2 : ∀ m, subst u (artinSchreierLevelMap p v a π m) = subst (fun _ : Unit => e) (u' m) := fun m => by
    unfold artinSchreierLevelMap
    rw [subst_subst (constantCoeff_artinSchreier hp a π) hu0, funext K1, ← subst_subst hut0 he0', hut, ← subst_subst hd0 hu'0, hdv m, subst_X_of_constantCoeff_eq_zero hu'0]
  have K3 : ∀ m, subst u (subst (artinSchreierLevelMap p v a π) (F' m)) =
      PowerSeries.subst (PowerSeries.subst e A') (U m) := fun m => by
    rw [subst_subst hg0 hu0, funext K2, ← subst_subst hu'0 he0', hA'eq m]
    exact subst_subst (fun _ => hA'0) he0' (U m)
  refine ⟨fun m => ⟨huI m, hu0 m⟩, coeffNormLeOne_subst_of_constantCoeff_eq_zero he0' (fun _ => heI) hA'I, constantCoeff_subst_eq_zero he0' hA'0,
    exists_norm_coeff_subst_eq_one heI he0 heu hA'I hA'u, by rw [coeff_one_subst he0]; exact mul_ne_zero hA'1 he1, K3, ?_⟩
  intro Q _ _ i hi σ _ x f hx hf hf0 hxf
  have hx0 : ∀ m, constantCoeff (x m) = 0 := fun m => (hx m).2
  have hgm0 : ∀ n, constantCoeff (map i (artinSchreierLevelMap p v a π n)) = 0 := fun n => constantCoeff_map_eq_zero i (hg0 n)
  set x' : Fin j → MvPowerSeries σ Q := fun n => subst x (map i (artinSchreierLevelMap p v a π n)) with hx'
  have hx'0 : ∀ n, constantCoeff (x' n) = 0 := fun n => constantCoeff_subst_eq_zero hx0 (hgm0 n)
  have hx'I : ∀ n, CoeffNormLeOne (x' n) := fun n =>
    coeffNormLeOne_subst_of_constantCoeff_eq_zero hx0 (fun m => (hx m).1) (coeffNormLeOne_map hi (coeffNormLeOne_artinSchreierConj hp hvI a hπ n))
  have hx'eq : ∀ m, subst x' (map i (F' m)) = PowerSeries.subst f (PowerSeries.map i (U m)) := fun m => by
    rw [← hxf m, map_subst hg0 i, subst_subst hgm0 hx0]
  obtain ⟨θ₁, hθ₁I, hθ₁0, hθ₁f, hθ₁x⟩ :=
    hA'univ Q i hi σ x' f (fun m => ⟨hx'I m, hx'0 m⟩) hf hf0 hx'eq
  have K4 : ∀ n, subst x (map i (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
      subst (fun _ : Unit => θ₁) (map i (ut n)) := fun n => by
    rw [← subst_artinSchreierConj_of_subst_eq_X hp hv0 hd0 hvd a π n, map_subst hg0 i, subst_subst hgm0 hx0]
    change subst x' _ = _
    rw [show x' = fun s => subst (fun _ : Unit => θ₁) (map i (u' s)) from funext hθ₁x]
    rw [← subst_subst (fun s => constantCoeff_map_eq_zero i (hu'0 s)) (fun _ => hθ₁0), ← map_subst hu'0 i]
  have hxa : x a ^ p - C (i π ^ (p - 1)) * x a =
      PowerSeries.subst θ₁ (PowerSeries.map i (subst u' (d a))) := by
    have := K4 a
    rw [map_artinSchreier, subst_artinSchreierSubst hx0, if_pos rfl] at this
    exact this
  obtain ⟨θ, hθI, hθ0, hθe, hθy⟩ := hEuniv Q i hi σ (x a) θ₁ (hx a).1
    (by rw [hy0, map_zero]; exact hx0 a) hθ₁I hθ₁0 hxa
  refine ⟨θ, hθI, hθ0, ?_, fun m => ?_⟩
  · rw [← hθ₁f, ← hθe, subst_map_subst i he0 hθ0]
  · by_cases h : m = a
    · subst h; simp only [hu, if_pos rfl]; exact hθy.symm
    · simp only [hu, if_neg h]
      have := K4 m
      rw [map_artinSchreier, subst_artinSchreierSubst hx0, if_neg h] at this
      rw [this, subst_map_subst i he0 hθ0, hθe]; rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end ArtinSchreierConjugation

section LevelCoordinates

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} (p : ℕ)

noncomputable def nextLevelMap (T : ArtinSchreierTower j P) (l : ℕ) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l)

noncomputable def levelMap (T : ArtinSchreierTower j P) : ℕ → ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  | _, 0 => fun m => X m
  | l, n + 1 => fun m => subst (nextLevelMap p T l) (levelMap T (l + 1) n m)

variable {p}

lemma levelCoords_succ (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) :
    T.levelCoords p (l + 1) m = subst (T.levelCoords p l) (nextLevelMap p T l m) := rfl

lemma constantCoeff_levelMaps (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : constantCoeff (T.v l m) = 0 := (T.aut l).2 m

lemma coeffNormLeOne_levelMaps (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : CoeffNormLeOne (T.v l m) :=
  fun I => ((T.aut l).1.1 m).1 I

lemma norm_artinSchreierParam_le_one (T : ArtinSchreierTower j P) (l : ℕ) : ‖T.π l‖ ≤ 1 := (T.π_lt l).2.le

lemma constantCoeff_nextLevelMap (hp : 0 < p) (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : constantCoeff (nextLevelMap p T l m) = 0 :=
  constantCoeff_artinSchreierConj hp (constantCoeff_levelMaps T (l + 1)) _ _ m

lemma coeffNormLeOne_nextLevelMap (hp : 0 < p) (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : CoeffNormLeOne (nextLevelMap p T l m) :=
  coeffNormLeOne_artinSchreierConj hp (coeffNormLeOne_levelMaps T (l + 1)) _ (norm_artinSchreierParam_le_one T l) m

lemma constantCoeff_levelCoords (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (l : ℕ) (m : Fin j), constantCoeff (T.levelCoords p l m) = 0
  | 0, m => constantCoeff_levelMaps T 0 m
  | l + 1, m => by rw [levelCoords_succ]; exact constantCoeff_subst_eq_zero (constantCoeff_levelCoords hp T l) (constantCoeff_nextLevelMap hp T l m)

lemma coeffNormLeOne_levelCoords (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (l : ℕ) (m : Fin j), CoeffNormLeOne (T.levelCoords p l m)
  | 0, m => coeffNormLeOne_levelMaps T 0 m
  | l + 1, m => by rw [levelCoords_succ]; exact coeffNormLeOne_subst_of_constantCoeff_eq_zero (constantCoeff_levelCoords hp T l) (coeffNormLeOne_levelCoords hp T l) (coeffNormLeOne_nextLevelMap hp T l m)

lemma constantCoeff_levelMap (hp : 0 < p) (T : ArtinSchreierTower j P) :
    ∀ (n l : ℕ) (m : Fin j), constantCoeff (levelMap p T l n m) = 0
  | 0, l, m => by simp [levelMap]
  | n + 1, l, m => constantCoeff_subst_eq_zero (constantCoeff_nextLevelMap hp T l) (constantCoeff_levelMap hp T n (l + 1) m)

lemma coeffNormLeOne_levelMap (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (n l : ℕ) (m : Fin j), CoeffNormLeOne (levelMap p T l n m)
  | 0, l, m => coeffNormLeOne_X m
  | n + 1, l, m => coeffNormLeOne_subst_of_constantCoeff_eq_zero (constantCoeff_nextLevelMap hp T l) (coeffNormLeOne_nextLevelMap hp T l) (coeffNormLeOne_levelMap hp T n (l + 1) m)

lemma levelCoords_add_eq_subst_levelMap (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (n l : ℕ) (m : Fin j),
    T.levelCoords p (l + n) m = subst (T.levelCoords p l) (levelMap p T l n m)
  | 0, l, m => by simp only [levelMap, Nat.add_zero]; exact (subst_X_of_constantCoeff_eq_zero (constantCoeff_levelCoords hp T l) m).symm
  | n + 1, l, m => by
    show T.levelCoords p (l + (n + 1)) m = subst (T.levelCoords p l) (subst (nextLevelMap p T l) (levelMap p T (l + 1) n m))
    rw [subst_subst (constantCoeff_nextLevelMap hp T l) (constantCoeff_levelCoords hp T l), show l + (n + 1) = (l + 1) + n by omega,
      levelCoords_add_eq_subst_levelMap hp T n (l + 1) m]
    rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end LevelCoordinates

section ArtinSchreierTower

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {p : ℕ}

lemma isArtinSchreierTower_levelCoords (T : ArtinSchreierTower j P) : ∀ l, IsArtinSchreierTower p l (T.levelCoords p l)
  | 0 => IsArtinSchreierTower.base _ (T.aut 0)
  | l + 1 => IsArtinSchreierTower.step l _ (T.a l) (T.π l) (T.v (l + 1)) (isArtinSchreierTower_levelCoords T l) (T.π_lt l).1 (T.π_lt l).2
      (T.aut (l + 1))

lemma eq_of_subst_eq_of_isArtinSchreierTower [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : subst w f = subst w g) :
    f = g := by
  obtain ⟨hq, hsup, -⟩ := hTL j P hM r w hw
  have h0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hq.1 m).2
  have key := (hsup (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)).2
  rw [subst_sub (hasSubst_of_constantCoeff_eq_zero h0), h, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at key
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) key.symm)

lemma isArtinSchreierTower_map [CharP P p] [CompleteSpace P] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ}
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : IsArtinSchreierTower p r w) (g : P →+* P) (hg : IsIsometric g) :
    IsArtinSchreierTower p r (fun m => map g (w m)) :=
  ((hTL j P hM r w hw).2.2.2 P g hg).1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isAdmissibleSubst_of_coeffNormLeOne {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨fun I => (hw m).1 I, by rw [(hw m).2, norm_zero]; exact hρ⟩

lemma coeffNormLeOne_map_and_constantCoeff_map_eq_zero {g : P →+* P} (hg : IsIsometric g) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) :
    ∀ m, CoeffNormLeOne (map g (w m)) ∧ constantCoeff (map g (w m)) = 0 :=
  fun m => ⟨coeffNormLeOne_map hg (hw m).1, constantCoeff_map_eq_zero g (hw m).2⟩

lemma exists_lt_one_isAdmissibleSubst_three {τ₁ τ₂ τ₃ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁) (h₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₂) (h₃ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₃) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ₁ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ₂ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ₃ := by
  obtain ⟨ρ₁, h01, h11, a₁⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism h₁
  obtain ⟨ρ₂, h02, h12, a₂⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism h₂
  obtain ⟨ρ₃, h03, h13, a₃⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism h₃
  exact ⟨max ρ₁ (max ρ₂ ρ₃), le_max_of_le_left h01, max_lt h11 (max_lt h12 h13),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₁ (le_max_left _ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₂ ((le_max_left _ _).trans (le_max_right _ _)),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₃ ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma comp_subst_eq_subst_map_comp {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : IsIsometric g) {τ τ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map g (w l)) (τ₁ m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (subst w f) = subst (fun l => map g (w l)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₁ f) := by
  obtain ⟨ρ, h0, h1', a, a₁, -⟩ := exists_lt_one_isAdmissibleSubst_three hτ hτ₁ hτ
  have hgw := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg hw
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp a (isAdmissibleSubst_of_coeffNormLeOne hw h0) h0 h1' hf, funext h1,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hgw m).2)]
  have e : (fun m => subst (fun l => map g (w l)) (τ₁ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map g (w l)) (τ₁ m) :=
    funext fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2) _).symm
  rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_coeffNormLeOne hgw h0) a₁ h0 h1' hf]

lemma comp_eq_comp_map_of_conj_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : IsIsometric g) (hinj : ∀ f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f' →
      subst (fun l => map g (w l)) f = subst (fun l => map g (w l)) f' → f = f')
    {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : ∀ m, CoeffNormLeOne (F m) ∧ constantCoeff (F m) = 0) {τ τ₁ τ₂ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁) (hτ₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₂)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map g (w l)) (τ₁ m))
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (subst w (F m)) = subst (fun l => map g (subst w (F l))) (τ₂ m)) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₁ (F m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map g (F l)) (τ₂ m) := by
  obtain ⟨ρ, h0, h1', a, a₁, a₂⟩ := exists_lt_one_isAdmissibleSubst_three hτ hτ₁ hτ₂
  have hgw := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg hw
  have hgF := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg hF
  apply hinj _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp a₁ h0 h1'.le ⟨1, (hF m).1⟩) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_of_coeffNormLeOne hgF h0) h0 h1'.le ⟨1, fun I => (a₂ m).1 I⟩)
  rw [← comp_subst_eq_subst_map_comp hw hg hτ hτ₁ h1 ⟨1, (hF m).1⟩, h2 m]
  have e : (fun l => map g (subst w (F l))) = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l' => map g (w l')) (map g (F l)) :=
    funext fun l => by rw [map_subst (fun m => (hw m).2) g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2)]
  rw [e]
  have hc0 : ∀ l, constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l' => map g (w l')) (map g (F l))) = 0 := fun l => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2)]; exact constantCoeff_subst_eq_zero (fun l => (hgw l).2) (hgF l).2
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc0, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2)]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_coeffNormLeOne hgw h0) (isAdmissibleSubst_of_coeffNormLeOne hgF h0) h0 h1' ⟨1, fun I => (a₂ m).1 I⟩).symm

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end ArtinSchreierTower
