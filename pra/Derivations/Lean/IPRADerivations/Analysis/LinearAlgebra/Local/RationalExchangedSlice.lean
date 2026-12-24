import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedSlice

/-! # Reading a coordinate row after exchanging pairs -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPairExchange

open_ipra
open RationalBlockMatrices (subMat subst_subMat)
open RationalElementaryMatrices (swapIdx)
open RationalMatrixAlgebra (matEq matEq_trans subst_matEq)
open RationalPermutationMatrix (select_slice)
open RationalPermutationSum (cartesianData)

theorem read_slice {n : ℕ} {Γ : List (Fm PTm n)} {G d t r b a ε U : PTm n}
    (dim : Γ ⊢[PRAAx] d ≐ two*r) (hb : Γ ⊢[PRAAx] lt b r) (hε : Γ ⊢[PRAAx] lt ε two)
    (eq : Γ ⊢[PRAAx] swapIdx zero t b ≐ a)
    (row : Γ ⊢[PRAAx] matEq (subMat G (a*two+ε) zero one d) U one d) :
    Γ ⊢[PRAAx] matEq (subMat (stack G d t) (b*two+ε) zero one d) U one d := by
  have hi : Γ ⊢[PRAAx] lt (b*two+ε) d :=
    lt_congr (.eqRefl _) ((mul_comm r two).eqTrans dim.eqSymm) (Order.mul_add_lt_mul hb hε)
  refine matEq_trans (select_slice perm (cartesianData two t zero) G d hi) ?_
  have index := (at_pair b t hε).eqTrans (congrAdd (congrMul eq (.eqRefl two)) (.eqRefl ε))
  ipra_rw [index] using [subst_matEq,subst_subMat]
  exact row

#print axioms read_slice

end LeanProofs.IPRA.Analysis.RationalPairExchange
