import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexFormError
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryCancellation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryPerturbation

/-! # Rounding both factors in an outer product

Expand the difference using one perturbed factor in each summand.
The cost grows linearly with the scale. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open RationalEmbeddedLength (entries entries_mono entries_congr entries_add entries_mul
  entries_transpose entries_scale_nat entries_perturb)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y U V d Q A c : PTm n}

def outerCost (A c : PTm n) := c*A + (A+c)*c

theorem outer_error (hq : Γ ⊢[PRAAx] le one Q)
    (x : Γ ⊢[PRAAx] entries X one d A) (y : Γ ⊢[PRAAx] entries Y one d A)
    (u : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) X one d) U one d) one d c)
    (v : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) Y one d) V one d) one d c) :
    Γ ⊢[PRAAx] entries (matSub (outer (scaleMat (natCode Q) X one d)
      (scaleMat (natCode Q) Y one d) d) (outer U V d) d d) d d (Q*outerCost A c) := by
  have l := entries_mul (entries_transpose u) (entries_scale_nat Q y)
  have r := entries_mul (entries_transpose (entries_perturb hq x u)) v
  refine entries_mono (entries_congr ?_ (entries_add l r)) ?_
  · unfold outer
    ipra_mat_expr
  · refine le_congr (.eqRefl _) ?_ (le_refl _)
    unfold outerCost
    ipra_ring

#print axioms outer_error

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
