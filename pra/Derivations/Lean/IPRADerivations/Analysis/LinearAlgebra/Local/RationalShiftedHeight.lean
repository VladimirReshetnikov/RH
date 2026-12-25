import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # A uniform height bound for shifted standard columns -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)
open RationalColumnHeight (height subst_height)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {m : ℕ} {Γ : List (Fm PTm m)} {i j n d : PTm m}

private def colCost : PTm 2 :=
  let d := sndT (var 1)
  height (matMul (fstT (var 1)) (stdCol d (var 0)) d d one) d

private def shiftCost : PTm 2 :=
  let d := sndT (var 1)
  mx colCost d (pairT (power (fstT (var 1)) d (var 0)) d)

def orbitHeightBound (S d n : PTm m) := succ (mx shiftCost n (pairT S d))

ipra_subst orbitHeightBound [subst_mx]

theorem shifted_height (S : PTm m) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j d) : Γ ⊢[PRAAx]
    le (height (matMul (power S d i) (stdCol d j) d d one) d) (orbitHeightBound S d n) := by
  have col : Γ ⊢[PRAAx] inst2 colCost j (pairT (power S d i) d) ≐
      height (matMul (power S d i) (stdCol d j) d d one) d := by
    ipra_eval [colCost,subst_height,subst_matMul,subst_stdCol]
  have shift : Γ ⊢[PRAAx] inst2 shiftCost i (pairT S d) ≐
      mx colCost d (pairT (power S d i) d) := by
    ipra_eval [shiftCost,subst_mx,subst_power]
  exact le_trans (le_congr col (.eqRefl _) (le_mx colCost hj))
    (le_trans (le_congr shift (.eqRefl _) (le_mx shiftCost hi)) (le_succ_self _))

#print axioms subst_orbitHeightBound
#print axioms shifted_height

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
