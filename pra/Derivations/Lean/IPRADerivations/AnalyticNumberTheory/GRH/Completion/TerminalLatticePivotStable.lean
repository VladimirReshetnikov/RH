import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotRun

/-! When the minimizer gives no strict improvement, every column
of the image already has integral coordinates. A lower bound on
just the last determinant forces this outcome. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedMatrix (lift lift_product)
open TerminalLatticeSpan (coords line)
open TerminalLatticeMap (carries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def settled (p X m j : PTm n) :=
  let B := run p X m j
  nonzero (determinant B m) ⋏ fixed p X B m

def floorTest (p X m j : PTm n) :=
  zle (-ZT.ofNat j + ZT.ofNat one) (order p (run p X m j) m)

ipra_subst settled
ipra_subst floorTest

theorem finish (p X m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (floor : Γ ⊢[PRAAx] floorTest p X m j) :
    Γ ⊢[PRAAx] settled p X m j := by
  have a := descent p X m j hp
  refine .andI a.andE₁ ?_
  ipra_cases a.andE₂ as [stop,drop] with [floor]
  · exact stop
  · unfold floorTest at floor
    have bad := PolynomialBisection.zle_trans floor drop
    change _ ⊢[PRAAx] le (zero+one+j) (zero+(j+zero)) at bad
    exact lt_irrefl zero _ (by ipra_le sl bad)

private theorem subtract_zero (a b : ZT n) (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (a + -ZT.ofNat zero) b := by
  ipra_zle zsl h

theorem stable (p X B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hf : Γ ⊢[PRAAx] fixed p X B m) :
    Γ ⊢[PRAAx] carries p (lift X m) B B (coords B (product X B m) m) m := by
  have e := TerminalLatticeSpan.solved p B (product X B m) m hp hn
  have f := TerminalIndexedMatrix.symm (lift_product (Γ := Γ) X B m)
  refine .andI (TerminalLatticeSpan.integral p B (product X B m) m hp hn ?_)
    (TerminalIndexedMatrix.trans f e)
  unfold TerminalLatticeSpan.tests line TerminalLocalMinor.test
  ipra_enter [hi,hj,nz] with [hf] using [subst_fixed]
  ipra_scope [i,j] sh Δ shifting [p,B,X,m]
  have g := minimum_at p' B' (product X' B' m') m' i j hi hj nz
  exact subtract_zero _ _ (PolynomialBisection.zle_trans hf g)

#print axioms finish
#print axioms stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
