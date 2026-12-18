import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationAllowance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationDefect
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAverageAbsorption

/-! # Paying for approximate sampled rotations

Test the norm of each I − V*V and the aggregate squared residual
of the sampled rows. Absorbing the unknown energy of A keeps the
original mass scale, with no exact intertwining assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalEnergyComparison (average_absorption relax_upper)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData subst_defectData weightedDefect)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalProjectedEnergy (smallError)
open RationalSignedPairing (moved)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X F V R c U B : PTm 2}
variable {G H M A s N J x α v m b w y t D a : PTm n}

def discrepancyMass (X F V : PTm 2) (G H M A s N J x α v : PTm n) :=
  mass (defectBody V (moved F (output X))) G H s J
    (defectData (identityMat s) A s s v (pairT α (parameters M N s x)))

ipra_subst discrepancyMass [subst_mass,subst_defectData,subst_identityMat,subst_parameters]

theorem rotationCost_of_sampled
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (base : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (sampledMass X F G H M s N J x α))
      (natCode a))
    (discrepancy : Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*D))
      (discrepancyMass X F V G H M A s N J x α v)) (natCode a))
    (uniform : Γ ⊢[PRAAx] uniformDefects V G (num 8) s J v) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (rotationCost X F V G H M A s N J x α v))
      (natCode a) :=
  average_absorption (charge_bound A gs gp hs hp uniform)
    (averageLower_of_rotations X F V M A N J x α v gs gp hs hp) base discrepancy

theorem rotationCost_bound
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (hb : Γ ⊢[PRAAx] le two b)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30))) (mass X G H s N x))
      (natCode (J*s)))
    (discrepancy : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 31)))
      (discrepancyMass X F V G H M A s N J x α v)) (natCode (J*s)))
    (uniform : Γ ⊢[PRAAx] uniformDefects V G (num 8) s J v) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30)))
      (rotationCost X F V G H M A s N J x α v)) (natCode (J*s)) := by
  refine rotationCost_of_sampled gs gp hs hp
    (sampled_mass_bound gs gp hs hp sym idem pos hj bound) ?_ uniform
  refine relax_upper (pw_one_le (le_trans Common.one_le_two hb) _) ?_ discrepancy
  exact le_congr (by ipra_ring) (pw_succ b (num 30)).eqSymm (mul_le_mul_left (pw b (num 30)) hb)

theorem defect_bound_of_discrepancies
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (hb : Γ ⊢[PRAAx] le two b)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30))) (mass X H H s N t))
      (natCode (J*s)))
    (discrepancy : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 31)))
      (discrepancyMass X F V H H M (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y)
        s N J t α v)) (natCode (J*s)))
    (uniform : Γ ⊢[PRAAx] uniformDefects V H (num 8) s J v) :
    Γ ⊢[PRAAx] smallError H
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s b :=
  defect_bound_of_rotations hs hp sym idem pos hj hb bound
    (rotationCost_bound hs hp hs hp sym idem pos hj hb bound discrepancy uniform)

#print axioms rotationCost_of_sampled
#print axioms rotationCost_bound
#print axioms defect_bound_of_discrepancies

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
