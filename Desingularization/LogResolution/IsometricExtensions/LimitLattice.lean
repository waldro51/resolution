module

public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
public import Desingularization.Ultralimits.UltralimitField
public import Desingularization.Ultralimits.DeterminantNearOne
public import Mathlib.Analysis.Normed.Field.WithAbs

@[expose] public section

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsUltralimit : ExistsUltralimit.{u} := by
  intro ι H _ _ U
  exact ⟨Desingularization.Ultralimits.UltralimitNorm.UltralimitField H U, inferInstance, inferInstance, Desingularization.Ultralimits.UltralimitNorm.boundedSubring H, Desingularization.Ultralimits.UltralimitNorm.toUltralimitField H U,
    Desingularization.Ultralimits.UltralimitNorm.toUltralimitField_surjective H U, fun x => Iff.rfl, fun x => Desingularization.Ultralimits.UltralimitNorm.tendsto_norm_toUltralimitField U x⟩

theorem existsLimitLatticeOfBoundedDet : ExistsLimitLatticeOfBoundedDet.{u} := by
  intro j P _ _ hP A B c hc hAB hrec hdet
  have h : Desingularization.Ultralimits.UltralimitNorm.IntegralMatrixProductSeq A B c :=
    ⟨hc, fun n a b => (hAB n a b).1, fun n a b => (hAB n a b).2, hrec, hdet⟩
  exact h.exists_mul_inv_integral_norm_det_near_one hP.sph hP.onto

end Desingularization.LogResolution.FiberSystems
