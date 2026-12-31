import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedAction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferentAction
import IPRADerivations.Algebra.QuadraticPrincipalImage

/-! # The cofactor row on a signed power basis

The degree and both integer matrices are computed from P = k+1.
Applying row i of the cofactor to a column after the different
recovers P times its original entry i, on both quadratic coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow subst_cyclotomicRow subst_cyclotomicDegree)
open TerminalVacuumCyclotomicDifferent (different cofactor)
open GaussianSignedAction (row integers compose_at)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (entry scale pairDot)
open LeanProofs.IPRA.ZB (action actionArgs dot dot_flip)
open RationalMonicAction (subst_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rank (k : PTm n) := cyclotomicDegree (succ k)
def differentMatrix (k : PTm n) := RationalMonicAction.action (cyclotomicRow (succ k)) (different k) (rank k)
def cofactorMatrix (k : PTm n) := RationalMonicAction.action (cyclotomicRow (succ k)) (cofactor k) (rank k)

ipra_subst rank [subst_cyclotomicDegree]
ipra_subst differentMatrix [subst_action,subst_cyclotomicRow,subst_rank,different,
  CyclotomicRowsEulerRows.subst_differentRows,subst_cyclotomicDegree]
ipra_subst cofactorMatrix [subst_action,subst_cyclotomicRow,subst_rank,cofactor,
  CyclotomicRowsEulerRows.subst_cofactorRows,CyclotomicProgramCofactor.subst_cofactorProgram,
  subst_cyclotomicDegree]

theorem different_integers (k : PTm n) :
    Γ ⊢[PRAAx] integers (differentMatrix k) (rank k) := by
  unfold integers
  ipra_enter [hi,hj] using [subst_rank,subst_differentMatrix]
  exact different_integer_at _ _ _ hi hj

theorem cofactor_integers (k : PTm n) :
    Γ ⊢[PRAAx] integers (cofactorMatrix k) (rank k) := by
  unfold integers
  ipra_enter [hi,hj] using [subst_rank,subst_cofactorMatrix]
  exact cofactor_integer_at _ _ _ hi hj

def applyDifferent (f : ZB) := action row f
def differentArgs (k x : PTm n) := actionArgs (rank k) (differentMatrix k) x
def cofactorArgs (k i : PTm n) := pairT i (cofactorMatrix k)

theorem recover (f : ZB) (k x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rank k)) :
    Γ ⊢[PRAAx] ZT.eq (dot (applyDifferent f) row (rank k) (differentArgs k x) (cofactorArgs k i))
      (ZT.ofNat (succ k) * f.val i x) :=
  ZT.eq_trans (dot_flip _ _ _ _ _) (compose_at f (cofactorMatrix k) (differentMatrix k) (rank k)
    (succ k) x i (cofactor_integers k) (different_integers k) (cofactor_action k) hi)

theorem recover_pair (f g : ZB) (k x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rank k)) :
    Γ ⊢[PRAAx] QT.eqFm
      (pairDot (applyDifferent f) (applyDifferent g) row (rank k) (differentArgs k x) (cofactorArgs k i))
      (scale (ZT.ofNat (succ k)) (entry f g i x)) :=
  .andI (recover f k x i hi) (recover g k x i hi)

#print axioms different_integers
#print axioms cofactor_integers
#print axioms recover
#print axioms recover_pair

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
