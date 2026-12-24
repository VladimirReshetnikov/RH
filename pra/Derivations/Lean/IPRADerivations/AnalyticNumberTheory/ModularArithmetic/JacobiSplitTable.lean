import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimitiveEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiDualTable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveSeedPeriod

/-! # Constructing the normalized table of split rows

At a unit index u evaluate the row program at the primitive root g^(hu).
At a nonunit use the zero row. This gives exactly the two table
conditions used in the Jacobi image criterion and the dual construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (peDivRect peDivRect_zeroMat peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_row)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M m T X z u : PTm n} {F : PTm 2}

def splitData (q h M m z : PTm n) := pairT (pairT q h) (pairT M (pairT m z))
ipra_subst splitData [subst_pairT]

def splitBody (F : PTm 2) : PTm 2 :=
  let qh := fstT (var 1)
  let mz := sndT (sndT (var 1))
  let b := eqb (gcd (var 0) (fstT (sndT (var 1)))) one
  let w := pw (primitiveSeed (fstT qh)) (sndT qh * var 0)
  b * inst2 F w (sndT mz) + monus one b * zeroMat one (fstT mz)

def splitTable (F : PTm 2) (q h M m z : PTm n) :=
  assembleRows (splitBody F) M m (splitData q h M m z)
ipra_subst splitTable [subst_assembleRows,subst_splitData]

theorem splitBody_at (F : PTm 2) (q h M m z u : PTm n) :
    let b := eqb (gcd u M) one
    Γ ⊢[PRAAx] inst2 (splitBody F) u (splitData q h M m z) ≐
      b * inst2 F (pw (primitiveSeed q) (h*u)) z + monus one b * zeroMat one m := by
  dsimp only
  ipra_eval! [splitBody,splitData,subst_eqb,↓Gcd.subst_gcd,subst_inst2,subst_primitiveSeed,
    pw,subst_zeroMat]

theorem splitTable_unit (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (rows : Γ ⊢[PRAAx] primitiveRows F q M T X m z)
    (hu : Γ ⊢[PRAAx] lt u M) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] unitEigenrow q one T X m (nextRow (splitTable F q h M m z) u m)
      (pw (primitiveSeed q) (h*u)) := by
  refine assembled_eigenrow (splitBody F) hq hu ?_
  ipra_rw [splitBody_at,eqb_of_eq unit,monus_self,one_mul,zero_mul,add_zero] using [subst_unitEigenrow]
  exact primitiveRows_at rows (primitive_step_order hq hh level unit)

theorem splitTable_off (F : PTm 2) (h m z : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hu : Γ ⊢[PRAAx] lt u M) (off : Γ ⊢[PRAAx] neg (gcd u M ≐ one)) :
    Γ ⊢[PRAAx] peDivRect q one (nextRow (splitTable F q h M m z) u m) one m := by
  have row := assembleRows_row (splitBody F) m (splitData q h M m z) hu
  ipra_rw [splitBody_at,eqb_of_ne off,monus_zero,zero_mul,one_mul,zero_add] at row using [subst_matEq]
  exact peDivRect_congr_matEq hq row (peDivRect_zeroMat _ _ _ _ hq)

theorem splitTable_spec (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (rows : Γ ⊢[PRAAx] primitiveRows F q M T X m z) :
    let H := splitTable F q h M m z
    Γ ⊢[PRAAx] splitRows q h M T m H ⋏ normalized q M H X m := by
  dsimp only
  refine .andI ?_ ?_
  · unfold splitRows
    ipra_enter [hu] with [hq,hh,level,rows] using [subst_prime,subst_primitiveRows,
      subst_splitRow,subst_nextRow,subst_splitTable]
    refine .andI (.impI ?_) (.impI (splitTable_off _ _ _ _ hq.wk hu.wk .hyp0))
    have e := splitTable_unit hq.wk hh.wk level.wk rows.wk hu.wk .hyp0
    exact .andI e.andE₁ e.andE₂.andE₁
  · unfold normalized
    ipra_enter [hu,unit] with [hq,hh,level,rows] using [subst_prime,subst_primitiveRows,
      ↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_nextRow,subst_splitTable,subst_identityMat]
    exact (splitTable_unit hq hh level rows hu unit).andE₂.andE₂

#print axioms subst_splitData
#print axioms subst_splitTable
#print axioms splitBody_at
#print axioms splitTable_unit
#print axioms splitTable_off
#print axioms splitTable_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
