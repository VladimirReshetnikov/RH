import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiFieldProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMatrixResidues
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Residue rows for a split cyclic action

Rows are indexed by all residues modulo M. Unit indices u read the
action by the scalar g^(hu) modulo q. Unused rows are zero modulo q.
Only the row at one needs to be nonzero for the product identity. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect subst_peDivRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (actsLeft subst_actsLeft actsLeft_congr)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M u T m H j v E e : PTm n}

def splitRow (q h M T m L u : PTm n) :=
  ((gcd u M ≐ one) ⟶ integralRect q L one m ⋏
    actsLeft q one T L m one (pw (primitiveSeed q) (h*u))) ⋏
  (neg (gcd u M ≐ one) ⟶ peDivRect q one L one m)

ipra_subst splitRow [↓Gcd.subst_gcd,subst_integralRect,subst_actsLeft,pw,subst_primitiveSeed,
  subst_peDivRect]

def splitRows (q h M T m H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ splitRow (Syn.shift q) (Syn.shift h) (Syn.shift M)
    (Syn.shift T) (Syn.shift m) (nextRow (Syn.shift H) (var 0) (Syn.shift m)) (var 0))

ipra_subst splitRows [subst_splitRow,subst_nextRow]

theorem split_at (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (hu : Γ ⊢[PRAAx] lt u M) :
    Γ ⊢[PRAAx] splitRow q h M T m (nextRow H u m) u := by
  ipra_elim rows at u with [hu] using [splitRows,subst_splitRow,subst_nextRow]

theorem product_of_rows (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (unit : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (next : Γ ⊢[PRAAx] neg (dvd M (succ j)))
    (field : Γ ⊢[PRAAx] isRatField E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (live : Γ ⊢[PRAAx] neg (peDivRect q one (nextRow H one m) one m)) :
    Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) (companionMatrix q j v T m) m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m := by
  have first := (split_at (u := one) rows hm).andE₁.impE (Gcd.coprime_symm (coprime_one M))
  have hit := actsLeft_congr hq (matEq_refl _ _ _)
    (congrAp2 powF (Common.mul_one_right h) (.eqRefl (primitiveSeed q))) first.andE₂
  exact field_product hq hh level hm unit hj next field reg ht period first.andE₁ live hit

#print axioms subst_splitRow
#print axioms subst_splitRows
#print axioms split_at
#print axioms product_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
