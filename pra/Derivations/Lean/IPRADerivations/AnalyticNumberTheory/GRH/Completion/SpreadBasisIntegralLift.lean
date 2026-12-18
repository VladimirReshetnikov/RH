import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexIntegralChecks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIntegerReadout

/-! # Test a lift on the short basis alone

The comparison is an equality of values on the pivot columns.
A joint input can have denominators in pivot coordinates. Its
integrality is instead read from the original filling tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open Primes (prime)
open RationalCyclicAction (onIntegralRamified subst_joint)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixAlgebra
open SpreadRamifiedIndex (Index checks integral_checks identityLevel identityAugmentation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S q c k f h a z B s A E m : PTm n}

def basisLift (S q c k f z B s A E m : PTm n) :=
  let r := shortRank S q c k f z B s
  let V := shortBasis S q c k f z B s
  let b := readoutRows S q c f z B
  let Y := matMul (unitReadout S q c k f z B) V b s r
  matEq (matMul A V m s r) (matMul E Y m b r) m r

ipra_subst basisLift [subst_shortRank,subst_shortBasis,subst_readoutRows,subst_unitReadout,
  subst_matEq,subst_matMul]

theorem integral_lift_at {X : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s)
    (ie : Γ ⊢[PRAAx] integralRect p E m (readoutRows S q c f z B))
    (eq : Γ ⊢[PRAAx] basisLift S q c k f z B s A E m)
    (hx : Γ ⊢[PRAAx] RationalCyclicAction.joint (scalarMoves S q c z f B) s (succ z) f X s)
    (test : Γ ⊢[PRAAx] integralRect p (matMul (unitTest p S q c k f z B) X s s s) s s) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul (identityMat m) A m m s) X m s s) m s := by
  have span := short_basis_span data hx
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,_,_,_,_,_,dim⟩
  have ix := readout_at_prime hp hc ht dim test
  dsimp only [basisLift] at eq
  exact integral_on_span hp ie
    (matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_left _ _ _)) eq) span ix

theorem integral_lift (hp : Γ ⊢[PRAAx] prime p)
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s)
    (ie : Γ ⊢[PRAAx] integralRect p E m (readoutRows S q c f z B))
    (eq : Γ ⊢[PRAAx] basisLift S q c k f z B s A E m) :
    Γ ⊢[PRAAx] onIntegralRamified p (identityMat m) A (unitTest p S q c k f z B)
      (scalarMoves S q c z f B) m s (succ z) f := by
  unfold onIntegralRamified
  ipra_enter [hx,test] with [hp,data,ie,eq] using [subst_sourceConditions,subst_readoutRows,
    subst_prime,subst_basisLift,subst_integralRect,subst_matMul,subst_identityMat,subst_unitTest,
    subst_joint,subst_scalarMoves]
  exact integral_lift_at hp data ie eq hx test

theorem lift_checks (I : Index n) (hp : Γ ⊢[PRAAx] prime p)
    (steps : Γ ⊢[PRAAx] le one (I.steps*I.b))
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s)
    (ie : Γ ⊢[PRAAx] integerRect E m (readoutRows S q c f z B))
    (eq : Γ ⊢[PRAAx] basisLift S q c k f z B s A E m) :
    Γ ⊢[PRAAx] checks I (identityLevel I s) (identityAugmentation s) p (identityMat m) A
      (unitTest p S q c k f z B) (scalarMoves S q c z f B) m s (succ z) f :=
  integral_checks I hp steps (integral_lift hp data (integral_of_integer hp ie) eq)

#print axioms integral_lift_at
#print axioms integral_lift
#print axioms lift_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
