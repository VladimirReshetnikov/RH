import IPRADerivations.Foundations.SignedBezout
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSignedBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse

/-! # A unimodular reduction of a signed row

The pivot starts to the right of the signed coefficient. After the
reduction the positive gcd is on the left, ready for the next step. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalSignedBlock

open_ipra
open Foundations.SignedBezout
open RationalBlockMatrices (subst_hcatMat)
open RationalBlockPartitions (subst_blocks)
open RationalIntegerNormalization (subst_integerCode)
open RationalIntegralBlocks (inversePair)
open RationalMatrixAlgebra
open RationalSingleBlock (subst_single)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def turn (a : PTm n) (b : ZT n) := square (v a b) (da a b) (u a b) (-(db a b))
def back (a : PTm n) (b : ZT n) := square (db a b) (da a b) (u a b) (-(v a b))

ipra_subst entry [subst_single,subst_integerCode]
ipra_subst row [subst_hcatMat,subst_entry]
ipra_subst square [subst_blocks,subst_entry]
ipra_subst turn [subst_square,subst_v,subst_da,subst_u,subst_db,ZT.subst_neg]
ipra_subst back [subst_square,subst_db,subst_da,subst_u,subst_v,ZT.subst_neg]

theorem turn_pair (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] inversePair (turn a b) (back a b) (one+one) := by
  have h := Foundations.SignedBezout.bezout a b ha
  refine .andI (integral _ _ _ _) (.andI (integral _ _ _ _) (inverse ?_ ?_ ?_ ?_))
  · ipra_lc ZT.toZ_eq h
  · ipra_lc
  · ipra_lc
  · ipra_lc ZT.toZ_eq h

theorem reduce (a : PTm n) (b : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] matEq (matMul (row b (ZT.ofNat a)) (turn a b) one (one+one) (one+one))
      (row (ZT.ofNat (g a b)) (ZT.ofNat zero)) one (one+one) := by
  refine row_eq ?_ ?_
  · ipra_lc ZT.toZ_eq (combination (Γ := Γ) a b)
  · ipra_lc ZT.toZ Γ (db a b) * ZT.toZ_eq (mul_da a b ha) -
      ZT.toZ Γ (da a b) * ZT.toZ_eq (mul_db a b ha)

#print axioms turn_pair
#print axioms reduce

end LeanProofs.IPRA.Analysis.RationalSignedBlock
