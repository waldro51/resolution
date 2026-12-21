import Desingularization.LogResolution.SphericallyCompleteFields.FrameReductionUnitriangular

section WoundUnitriangularSolution

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_isLowerUnitriangular_mul_eq_one_of_isWound (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : RescaledUltralimitExists.{u}) (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) (hNW : DistLtOneOfAdditiveSystem p K1) (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u})
    (hCharVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u}) (hExistsCharacterSplitting : CharacterSplitsAnisotropically.{u} p)
    {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    (hW : IsWound (frameReduction Mx I)) :
    ∀ (nT : ℕ) (T : UnipotentCoordinateTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (h : Matrix (Fin m) (Fin m) KM), IsLowerUnitriangular h →
      EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h → A.map πM * h ∈ T.points KM →
      ∃ h' : Matrix (Fin m) (Fin m) KM, IsLowerUnitriangular h' ∧ EntriesMemSubring (limitSubringOfSubfield K1 RM πM) h' ∧ A.map πM * h' = 1 := by
  haveI := charP_normResidueField (E := M) p
  obtain ⟨mo, hmo⟩ := hUnitriangularTowers.1 m
  have hJb := totalDegreeBounded_frameReduction Mx hMt hMd I hIb
  have hk : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k ∈ limitSubringOfSubfield K1 RM πM := fun k => by
    rw [halgM]; exact residueFieldHom_id_mem_limitSubringOfSubfield K1 hcM himm k
  intro nT
  induction nT using Nat.strong_induction_on with
  | _ nT ih =>
  intro T h hUT hS ha'
  rcases Nat.eq_zero_or_pos nT with h0 | hpos
  · subst h0
    exact ⟨h, hUT, hS, eq_one_of_mem_points_of_zero_coords T ha'⟩
  obtain ⟨c, hcc, hcne, hstab, -⟩ := hCharVanishingOnStabilizer (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T (frameReduction Mx I) mo hmo hpos hJb hW
  obtain ⟨r, e, T', d, α, hr, hre, hAn, hchars, hIm⟩ := hExistsCharacterSplitting (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT T c hcc hcne
  let χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M) := fun l => T'.ξ (Fin.castAdd e l)
  have hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (χ l) :=
    fun R _ _ g hg => (hIm R).2 g hg
  have hxi := aeval_character_mem_limitSubringOfSubfield K1 himm p hCone hPairInvariance hNW z hz1 hz2 P0 perf onto htpos ht0 hUc hcM halgM Mx
    hMt hMd hMK I hIK hIb happ Ms hMsK hMsd A hA T c χ d α hAn hchars hstab hsplit h hS ha'
  set a' := A.map πM * h with ha'def
  let x : Fin (r + e) → KM := Fin.append (fun l => aeval (entries a') (χ l)) (fun _ => 0)
  have hx : ∀ i, x i ∈ limitSubringOfSubfield K1 RM πM := by
    intro i
    induction i using Fin.addCases with
    | left l => simp only [x, Fin.append_left]; exact hxi l
    | right k => simp only [x, Fin.append_right]; exact (limitSubringOfSubfield K1 RM πM).zero_mem
  let s := T'.S.map (aeval x)
  have hsT' : s ∈ T'.points KM := ⟨x, rfl⟩
  have hsUT : IsLowerUnitriangular s := isLowerUnitriangular_matrix_map_aeval T' x
  have hsS : EntriesMemSubring (limitSubringOfSubfield K1 RM πM) s := fun a l => aeval_mem_subring _ hk x hx _
  have hχs : ∀ l, aeval (entries s) (χ l) = aeval (entries a') (χ l) := fun l => by
    simp only [s, χ]; rw [coord_aeval_entries_matrix_map]; simp only [x, Fin.append_left]; rfl
  obtain ⟨g', hg'T', hsg'⟩ := exists_mul_eq_one_of_mem_points T' hsT'
  have hg'inv : g' = s⁻¹ := (Matrix.inv_eq_right_inv hsg').symm
  have ha'T' : a' ∈ T'.points KM := by rw [(hIm KM).1]; exact ha'
  have ha''T' : a' * s⁻¹ ∈ T'.points KM := by rw [← hg'inv]; exact mul_mem_points T' ha'T' hg'T'
  have hsu : IsUnit s.det := by rw [det_eq_one_of_isLowerUnitriangular hsUT]; exact isUnit_one
  have ha'eq : a' = a' * s⁻¹ * s := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
  have hχ0 : ∀ l, aeval (entries (a' * s⁻¹)) (χ l) = 0 := fun l => by
    have h1 : a' * s⁻¹ ∈ T.points KM := by rw [← (hIm KM).1]; exact ha''T'
    have h2 : s ∈ T.points KM := by rw [← (hIm KM).1]; exact hsT'
    have := hchars l KM (a' * s⁻¹) h1 s h2
    rw [← ha'eq, hχs l] at this
    linear_combination -this
  obtain ⟨T'', hT''⟩ := hUnitriangularTowers.2.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m r e T'
  have ha''T'' : a' * s⁻¹ ∈ T''.points KM := by rw [hT'' KM]; exact ⟨ha''T', hχ0⟩
  have hlt : e < nT := by omega
  refine ih e hlt T'' (h * s⁻¹) (isLowerUnitriangular_mul hUT (isLowerUnitriangular_inv hsUT)) (entriesMemSubring_mul hS (entriesMemSubring_inv hsUT hsS)) ?_
  rw [← Matrix.mul_assoc]; exact ha''T''

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end WoundUnitriangularSolution

section WoundLowerTriangularFrame

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_isLowerTriangularOver_isFrameDistLE_one (Mx Ms hs : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hF : IsLowerTriangularOver K1 (fun a => Mx a a) Ms) (hhs : IsLowerUnitriangular hs) (hhK : ∀ a l, hs a l ∈ K1)
    (hclose : ∀ a l, ‖(Mx * Ms⁻¹ * hs - 1) a l‖ < 1) :
    ∃ M', IsLowerTriangularOver K1 (fun a => Mx a a) M' ∧ IsFrameDistLE M' Mx 1 := by
  obtain ⟨hd, htri, hK⟩ := hF
  have hMsd : ∀ a, Ms a a ≠ 0 := fun a => by rw [hd]; exact hMd a
  have hdMs : Ms.det ≠ 0 := det_ne_zero_of_isLowerTriangular htri hMsd
  have hu1 : IsLowerUnitriangular (Mx * Ms⁻¹) := isLowerUnitriangular_mul_inv_of_diag_eq hMt htri (fun a => (hd a).symm) hMsd
  set B := Mx * Ms⁻¹ * hs with hB
  have hBUT : IsLowerUnitriangular B := isLowerUnitriangular_mul hu1 hhs
  have hBle : ∀ a l, ‖B a l‖ ≤ 1 := fun a l => by
    have : B a l = (B - 1) a l + (1 : Matrix (Fin m) (Fin m) M) a l := by simp
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hclose a l).le ?_)
    by_cases h : a = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have hinvK : EntriesMemSubring K1.toSubring hs⁻¹ := entriesMemSubring_inv hhs fun a l => hhK a l
  have hu : IsUnit hs.det := by rw [det_eq_one_of_isLowerUnitriangular hhs]; exact isUnit_one
  refine ⟨hs⁻¹ * Ms, ⟨fun a => ?_, isLowerTriangular_mul (isLowerUnitriangular_inv hhs).2 htri, fun a l => ?_⟩, fun a l => ⟨?_, ?_⟩⟩
  · rw [mul_apply_diag_of_isLowerTriangular (isLowerUnitriangular_inv hhs).2 htri, (isLowerUnitriangular_inv hhs).1, one_mul, hd]
  · exact entriesMemSubring_mul hinvK (fun a l => hK a l) a l
  · have : hs⁻¹ * Ms * Mx⁻¹ = B⁻¹ := by
      rw [hB, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.2 hdMs), Matrix.mul_assoc]
    rw [this]; exact norm_inv_apply_le_one hBUT hBle a l
  · have : Mx * (hs⁻¹ * Ms)⁻¹ = B := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, hB, Matrix.mul_assoc]
    rw [this]; exact hBle a l

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

end WoundLowerTriangularFrame

section WoundFrameDescent

open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent

theorem woundFrameDescentImmediate_of_characterSplits {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) (hCharVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u})
    (hExistsCharacterSplitting : CharacterSplitsAnisotropically.{u} p) (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) : WoundFrameDescentImmediate.{u} p := by
  intro M _ _ _ _ F K1 z hK1c hPK hBK hzu hz himm hNW hW happ
  classical
  have hMt : IsLowerTriangular F.M := F.tri
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hMK : ∀ a, F.M a a ∈ K1 := fun a => hPK (F.diag a).1
  have hIK : ∀ P ∈ F.I, ∀ α, P.coeff α ∈ K1 := fun P hP α => hBK (F.rat P hP α)
  have hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)) := by
    have : (fun s => (z s : M)) = F.u := funext hzu
    rw [this]; exact F.opb
  have happ' : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin F.m) (Fin F.m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * F.M⁻¹) a l‖ ≤ ρ ∧ ‖(F.M * M'⁻¹) a l‖ ≤ ρ := by
    intro ρ hρ
    obtain ⟨M', ⟨hd, htri, hK⟩, hW'⟩ := happ ρ hρ
    exact ⟨M', hK, det_ne_zero_of_isLowerTriangular htri (fun a => by rw [hd]; exact hMd a), hW'⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have ht0 : Tendsto t U (𝓝 0) := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => (htpos n).le) (fun n => le_rfl)
  have hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U := fun K =>
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (Filter.mem_atTop K)
  obtain ⟨KM, nfM, umM, RM, πM, hsurj, hmem, hlim⟩ := rescaledUltralimitExists (fun _ : ℕ => M) t U htpos
  let hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM := (residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl)).toAlgebra
  have halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k =
      residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k := fun k => rfl
  choose Ms hMs using fun n => happ (Real.exp (t n))
    (lt_of_eq_of_lt Real.exp_zero.symm (Real.exp_lt_exp.2 (htpos n)))
  have hMsK : ∀ n a l, Ms n a l ∈ K1 := fun n => (hMs n).1.2.2
  have hMsd' : ∀ n a, Ms n a a ≠ 0 := fun n a => by rw [(hMs n).1.1]; exact hMd a
  have hMsd : ∀ n, (Ms n).det ≠ 0 := fun n => det_ne_zero_of_isLowerTriangular (hMs n).1.2.1 (hMsd' n)
  have hAb : ∀ a l n, ‖(F.M * (Ms n)⁻¹) a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul]; exact ((hMs n).2 a l).2
  let A : Matrix (Fin F.m) (Fin F.m) RM := fun a l =>
    ofBound hcM (fun n => (F.M * (Ms n)⁻¹) a l) 1 (hAb a l)
  have hA : ∀ n, A.map (evalRingHom RM n) = F.M * (Ms n)⁻¹ := fun n => by ext a l; rfl
  have hAUT : ∀ n, IsLowerUnitriangular (F.M * (Ms n)⁻¹) := fun n =>
    isLowerUnitriangular_mul_inv_of_diag_eq hMt (hMs n).1.2.1 (fun a => ((hMs n).1.1 a).symm) (hMsd' n)
  have haUT : IsLowerUnitriangular (A.map πM) := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have : A a a = 1 := ext_evalRingHom fun n => (hAUT n).1 a
      simp [Matrix.map_apply, this]
    · have : A a l = 0 := ext_evalRingHom fun n => (hAUT n).2 a l hal
      simp [Matrix.map_apply, this]
  obtain ⟨nT, T0, hT0⟩ := hUnitriangularTowers.2.1 (Desingularization.NonarchimedeanAnalysis.NormResidueField M) F.m
  have ha0 : A.map πM * 1 ∈ T0.points KM := by rw [Matrix.mul_one, hT0]; exact haUT
  obtain ⟨h', hUT', hS', hinv⟩ := exists_isLowerUnitriangular_mul_eq_one_of_isWound K1 himm p rescaledUltralimitExists hPairInvariance hNW hUnitriangularTowers hCharVanishingOnStabilizer hExistsCharacterSplitting z hz hz2
    F.P F.perf F.onto htpos ht0 hUc hcM halgM F.M hMt hMd hMK F.I hIK F.deg happ' Ms hMsK hMsd
    A hA hW nT T0 1 isLowerUnitriangular_one (entriesMemSubring_one _) ha0
  have hS'' := fun a l => (Subring.mem_map).1 (hS' a l)
  choose y hy hyπ using hS''
  let hsR : Matrix (Fin F.m) (Fin F.m) RM := fun a l =>
    if a = l then 1 else if a < l then 0 else y a l
  have hsRe : ∀ a l, hsR a l = if a = l then 1 else if a < l then 0 else y a l := fun a l => rfl
  have hh' : hsR.map πM = h' := by
    ext a l
    rw [Matrix.map_apply, hsRe]
    split_ifs with h1 h2
    · subst h1; rw [map_one, hUT'.1]
    · rw [map_zero, hUT'.2 a l h2]
    · exact hyπ a l
  have hprod : (A * hsR - 1).map πM = 0 := by
    have := map_sub πM.mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hh', hinv, sub_self]
  have hev : ∀ a l, ∀ᶠ n in (U : Filter ℕ), ‖(((A * hsR - 1) a l : RM) : ℕ → M) n‖ < 1 := by
    intro a l
    have h0 : πM ((A * hsR - 1) a l) = 0 := congrFun (congrFun hprod a) l
    have hl := hcM.lim ((A * hsR - 1) a l)
    rw [h0, norm_zero] at hl
    filter_upwards [(tendsto_order.1 hl).2 1 one_pos] with n hn
    by_contra hge
    rw [not_lt] at hge
    have := Real.one_le_rpow hge (by have := htpos n; positivity : (0 : ℝ) ≤ 1 / t n)
    linarith
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hev a)).exists
  let hs : Matrix (Fin F.m) (Fin F.m) M := hsR.map (evalRingHom RM n)
  have hmap : (A * hsR - 1).map (evalRingHom RM n) = F.M * (Ms n)⁻¹ * hs - 1 := by
    have := map_sub (evalRingHom RM n).mapMatrix (A * hsR) 1
    rw [map_one, map_mul] at this
    simp only [RingHom.mapMatrix_apply] at this
    rw [this, hA n]
  have hclose : ∀ a l, ‖(F.M * (Ms n)⁻¹ * hs - 1) a l‖ < 1 := fun a l => by
    rw [← hmap]; exact hn a l
  have hhsUT : IsLowerUnitriangular hs := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show evalRingHom RM n (hsR a a) = 1
      rw [hsRe, if_pos rfl, map_one]
    · show evalRingHom RM n (hsR a l) = 0
      rw [hsRe, if_neg hal.ne, if_pos hal, map_zero]
  have hhsK : ∀ a l, hs a l ∈ K1 := fun a l => by
    show evalRingHom RM n (hsR a l) ∈ K1
    rw [hsRe]
    split_ifs
    · rw [map_one]; exact K1.one_mem
    · rw [map_zero]; exact K1.zero_mem
    · exact hy a l n
  exact exists_isLowerTriangularOver_isFrameDistLE_one K1 F.M (Ms n) hs hMt hMd (hMs n).1 hhsUT hhsK hclose

end Desingularization.LogResolution.AdditivePolynomials

end WoundFrameDescent
