import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationCharge

/-! # A computed allowance for approximate sampled rotations

Any comparison matrices V give an averaged lower estimate. The
allowance adds the squared differences from the sampled rows and
the losses from failure of V to preserve the metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply subst_add)
open RationalFiniteSum (sum subst_sum)
open RationalGreedySubspaceSelection (translateBlockBody inst2_translateBlockBody
  greedy199Param subst_greedy199Param)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData subst_defectData defect_at weightedDefect)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalProjectedEnergy (smallError)
open RationalSignedPairing (moved)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X F V R c U B : PTm 2}
variable {G H M A s N J x α v m b w y t : PTm n}

theorem translated_discrepancies (V Y : PTm 2) (G H A s J v y : PTm n) :
    Γ ⊢[PRAAx] discrepancies (translateBlockBody V) Y (defectBody V Y) s J
      (greedy199Param G H A s s v) y (defectData (identityMat s) A s s v y) := by
  unfold discrepancies
  ipra_enter [_hi] using [subst_inst2,subst_matEq,subst_greedy199Param,subst_defectData,subst_identityMat,
    RationalMatrixTraceAndProjectors.subst_matSub]
  refine matEq_trans (matEq_of_eq (defect_at _ _ _ _ _ _ _ _ _)) ?_
  refine matSub_congr_matEq ?_ (matEq_refl _ _ _)
  exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_left _ _ _))
    (matEq_of_eq (inst2_translateBlockBody _ _ _ _ _ _ _ _).eqSymm)

def rotationCost (X F V : PTm 2) (G H M A s N J x α v : PTm n) :=
  let Y := moved F (output X)
  let y := pairT α (parameters M N s x)
  add (mass (defectBody V Y) G H s J (defectData (identityMat s) A s s v y))
    (sum (charge V) J (greedy199Param G H A s s v))

ipra_subst rotationCost [subst_add,subst_mass,subst_defectData,subst_identityMat,subst_parameters,
  subst_sum,subst_greedy199Param]

theorem averageLower_of_rotations (X F V : PTm 2) (M A N J x α v : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] averageLower X F G H M A s N J x α two (rotationCost X F V G H M A s N J x α v) :=
  averageLower_of_distortion gs gp hs hp
    (charge_distorted V H A J v (symmetric_positive_nonzero _ _ gs gp))
    (translated_discrepancies V _ G H A s J v _)

theorem defect_bound_of_rotations
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (hb : Γ ⊢[PRAAx] le two b)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30))) (mass X H H s N t))
      (natCode (J*s)))
    (error : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30)))
      (rotationCost X F V H H M (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y)
        s N J t α v)) (natCode (J*s))) :
    Γ ⊢[PRAAx] smallError H
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s b :=
  approximate_defect_bound hs hp sym idem pos hj hb
    (averageLower_of_rotations X F V M _ N J t α v hs hp hs hp) bound error

#print axioms translated_discrepancies
#print axioms averageLower_of_rotations
#print axioms defect_bound_of_rotations

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
