import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Dimension lost under a commuting idempotent

Splitting the discarded summand a second time counts how much
of its range was already absent from the first projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add)
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat matAdd matAdd_zero_right matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq
  matSub_self matSub_zero_right matAdd_sub_cancel matTrace matTrace_add matTrace_id matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalOrthogonalBasis (natCode_inj)
open RationalDivision (rationalEq_of_eq)
open RationalAlgebra (add_congr)
open RationalLocalExceptional (matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_count (E F m u v w : PTm n)
    (left : Γ ⊢[PRAAx] matTrace (matMul E (complement F m) m m m) m ≐ natCode u)
    (right : Γ ⊢[PRAAx] matTrace (matMul E F m m m) m ≐ natCode v)
    (total : Γ ⊢[PRAAx] matTrace E m ≐ natCode w) : Γ ⊢[PRAAx] u+v ≐ w :=
  natCode_inj (rationalEq_of_eq ((natCode_add u v).eqSymm.eqTrans
    ((add_congr left right).eqSymm.eqTrans ((split_trace E F m).eqTrans total))))

theorem loss_bound (G E F m r t v : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] idempotent E m) (g : Γ ⊢[PRAAx] idempotent F m)
    (e : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m)
    (before : Γ ⊢[PRAAx] matTrace E m ≐ natCode r)
    (after : Γ ⊢[PRAAx] matTrace (matMul E F m m m) m ≐ natCode t)
    (lost : Γ ⊢[PRAAx] matTrace (complement F m) m ≐ natCode v) :
    Γ ⊢[PRAAx] le r (t+v) := by
  let C := complement F m
  let D := matMul E C m m m
  let d := selectedRank G D m m
  have cg := complement_idempotent g
  have swap := commute_complement e
  have tr := idempotent_trace G D m sym piv (product_idempotent h cg swap)
  have eq := split_count E F m d t r tr after before
  have other := product_idempotent cg (complement_idempotent h) (commute_complement (matEq_symm swap))
  have rem := idempotent_trace G _ m sym piv other
  have extent := split_count C E m _ d v rem ((matTrace_congr_matEq swap).eqSymm.eqTrans tr) lost
  have le := le_congr (.eqRefl d) extent (le_add_left _ _)
  exact le_congr ((add_comm t d).eqTrans eq) (.eqRefl _) (add_le_add_left t le)

theorem complement_count (G E m r : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] idempotent E m)
    (tr : Γ ⊢[PRAAx] matTrace E m ≐ natCode r) :
    Γ ⊢[PRAAx] selectedRank G (complement E m) m m + r ≐ m := by
  have c := idempotent_trace G _ m sym piv (complement_idempotent h)
  exact split_count (identityMat m) E m _ _ _ ((matTrace_congr_matEq (matMul_id_left _ _ _)).eqTrans c)
    ((matTrace_congr_matEq (matMul_id_left _ _ _)).eqTrans tr) (matTrace_id m)

#print axioms loss_bound
#print axioms complement_count

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
