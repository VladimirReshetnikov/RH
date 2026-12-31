import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralUnitColumns

/-! # Unit columns detect congruence of regular block matrices

The difference of regular matrices is regular. Its values at the units
determine the valuation bound on each block, even when the individual
matrices have denominators divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_sub)
open RationalBlockSchur (subst_blk blk_matSub)
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s E a h u v A B j : PTm n}

def unitColumnsAt (p s A B u v h : PTm n) :=
  let t := fun r : PTm n => Syn.shift r
  let col := stdCol (t v*t h) (var 0*t h)
  Fm.all (lt (var 0) (t v) ⟶ modAt (t p) (t s)
    (matMul (t A) col (t u*t h) (t v*t h) one)
    (matMul (t B) col (t u*t h) (t v*t h) one) (t u*t h) one)

ipra_subst unitColumnsAt [subst_modAt,subst_matMul,subst_stdCol]

theorem unitColumnsAt_at (cols : Γ ⊢[PRAAx] unitColumnsAt p s A B u v h)
    (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] modAt p s
      (matMul A (stdCol (v*h) (j*h)) (u*h) (v*h) one)
      (matMul B (stdCol (v*h) (j*h)) (u*h) (v*h) one) (u*h) one := by
  ipra_elim cols at j with [hj] using [unitColumnsAt,subst_modAt,subst_matMul,subst_stdCol]

theorem unitColumnsAt_of_modAt (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (ab : Γ ⊢[PRAAx] modAt p s A B (u*h) (v*h)) :
    Γ ⊢[PRAAx] unitColumnsAt p s A B u v h := by
  unfold unitColumnsAt
  ipra_enter [hj] with [hp,hh,ab] using [subst_prime,subst_modAt,subst_matMul,subst_stdCol]
  refine rightAt hp ab ?_
  have pos := Order.mul_lt_mul_right hh hj
  exact integralRect_subMat _ (identityMat _) zero _ _ _ _ _
    (Order.le_of_eq (zero_add _)) (le_congr (succ_eq_add_one _) (.eqRefl _) pos)
    (integralRect_identityMat _ _ hp)

theorem modAt_of_unitColumnsAt (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (regA : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (regB : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (cols : Γ ⊢[PRAAx] unitColumnsAt p s A B u v h) :
    Γ ⊢[PRAAx] modAt p s A B (u*h) (v*h) := by
  apply of_blocksAt hp
  unfold blocksAt blocksAtRow
  ipra_enter [hi,hj] with [hp,basis,hh,unit,regA,regB,cols] using [subst_prime,subst_integerBasis,
    subst_matEq,subst_stdCol,subst_isBlockAlgMat,subst_unitColumnsAt,subst_blk,subst_modAt]
  refine of_equal hp (matEq_symm (blk_matSub _ _ _ _ _ _ _ hi hj)) ?_
  refine block_bound_of_unit_value hp basis hh unit (isBlockAlgMat_sub regA regB) hi hj ?_
  exact of_equal hp (matMul_sub_left _ _ _ _ _ _) (unitColumnsAt_at cols hj)

theorem unitColumnsAt_iff (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (regA : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (regB : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B) :
    Γ ⊢[PRAAx] Fm.iff (unitColumnsAt p s A B u v h) (modAt p s A B (u*h) (v*h)) :=
  .iffI (.impI (modAt_of_unitColumnsAt hp.wk basis.wk hh.wk unit.wk regA.wk regB.wk Prf.hyp0))
    (.impI (unitColumnsAt_of_modAt hp.wk hh.wk Prf.hyp0))

#print axioms subst_unitColumnsAt
#print axioms unitColumnsAt_at
#print axioms unitColumnsAt_of_modAt
#print axioms modAt_of_unitColumnsAt
#print axioms unitColumnsAt_iff

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
