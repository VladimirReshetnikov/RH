import IPRADerivations.Algebra.FiniteSeries.MonicMatrixProjection
import IPRADerivations.Algebra.FiniteSeries.MapFourier
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.SplitResidue

/-! # Reduce a copied Fourier matrix at full width

The number of copies is arbitrary. Project the root once and
retain the same scalar weight and labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (subst_scalarVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation)

variable [Coefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_fourier_copies (q p F R S t Z H Q w K a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let r := residueRelation q p F R
    let z := inst2 projectBody Z (pairT p F)
    Γ ⊢[PRAAx] residueMatrix p F (w*H) (Q*w)
      (copyMatrix q F Q H w (fourierTable q F R S Q H Z K a))
      (copyMatrix p F Q H w (fourierTable p F r t Q H z K a)) := by
  intro r z
  have hom := PackedMonicCoefficients.full_hom q p F R S t hq hp hd hF hR
  have proj := project_linear q F p F (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq) hd (le_refl _)
  have scal := hom_nat_scale_at projectBody _ _ _ _ _ a proj.andE₂
  unfold residueMatrix residueRow r z
  ipra_enter [hi,hu] with [hom,scal] using [subst_copyMatrix,subst_fourierTable,subst_residueRelation,
    subst_inst2,subst_entry,subst_scalarVector,subst_coeffHom,subst_homScale]
  refine (project_body _ _ _).eqSymm.eqTrans ?_
  exact map_fourier_copy projectBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hi hu

#print axioms full_fourier_copies

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
