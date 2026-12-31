import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorRowLookup
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSquareLookup

/-! # Testing the split rows with a free final tensor factor

Each row of the tensor table is a unit row tensored with an integral
coordinate row. Tensoring the exact left inverse with the same identity
keeps the left inverse integral at the split prime. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open ReducedResidues (label)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq nextRow_matKron_at
  kron_quo_lt lt_factor_right)
open RationalLevelPrefix (nextRow)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (tensor_left_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h M T X f H r i : PTm n}

def tensorLookup (M f H r : PTm n) :=
  matKron (squareLookup M f H) (identityMat r) f f r r

ipra_subst tensorLookup [subst_matKron,subst_squareLookup,subst_identityMat]

theorem tensor_lookup_inverse (r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*M) (size : Γ ⊢[PRAAx] le f (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T f f) (hx : Γ ⊢[PRAAx] integralRect p X f one)
    (rows : Γ ⊢[PRAAx] splitRows p h M T f H) (norm : Γ ⊢[PRAAx] normalized p M H X f) :
    let R := matKron (lookupInverse p h M T X f H) (identityMat r) f f r r
    Γ ⊢[PRAAx] integralRect p R (f*r) (f*r) ⋏
      matEq (matMul R (tensorLookup M f H r) (f*r) (f*r) (f*r)) (identityMat (f*r)) (f*r) (f*r) := by
  have inv := square_lookup_inverse hp hh level size ht hx rows norm
  exact tensor_left_inverse hp inv.andE₁ (integralRect_identityMat p r hp) inv.andE₂
    (matMul_id_left (identityMat r) r r)

theorem tensor_lookup_row (H : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (size : Γ ⊢[PRAAx] le f (phi M)) (hi : Γ ⊢[PRAAx] lt i (f*r)) :
    let j := quo i r
    let K := nextRow (identityMat r) (rem i r) r
    Γ ⊢[PRAAx] lt j f ⋏ integralRect p K one r ⋏
      matEq (nextRow (tensorLookup M f H r) i (f*r))
        (matKron (nextRow H (label M j) f) K one f one r) one (f*r) := by
  have hj := kron_quo_lt hi
  have hk := (div_mod_at (x := i) (lt_factor_right hi)).andE₂
  have ik := integralRect_subMat p (identityMat r) (rem i r) zero one r r r
    (le_congr (succ_eq_add_one _) (.eqRefl _) hk) (Order.le_of_eq (zero_add r))
    (integralRect_identityMat p r hp)
  have pair := matKron_congr_matEq (square_lookup_row H size hj)
    (matEq_refl (nextRow (identityMat r) (rem i r) r) one r)
  exact .andI hj (.andI ik (matEq_trans
    (nextRow_matKron_at (squareLookup M f H) (identityMat r) f r hi)
    (matEq_congr (.eqRefl _) (.eqRefl _) (one_mul one) (.eqRefl _) pair)))

#print axioms subst_tensorLookup
#print axioms tensor_lookup_inverse
#print axioms tensor_lookup_row

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
