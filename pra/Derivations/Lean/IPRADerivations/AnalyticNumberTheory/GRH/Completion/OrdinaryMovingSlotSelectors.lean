import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicActions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTraceSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormRead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSlotGenerator

/-! # The cyclic and quadratic factors at a split ordinary prime

The cyclic generator acts on the first tensor factor. Its unit
labels index the places. The last tensor factor has dimension two.
The trace order itself records the dimension in the opposite order. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open ModularArithmetic.Jacobi (selectionData subst_selectionData generator_selection
  splitTable subst_splitTable)
open OrdinaryTraceExtension (cyclicData cyclic_split)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open PrimeRemainderAdmissibleConductor (conductor)
open Primes (prime)
open RationalDoubleCoset (subst_traceBasis)
open RationalStarAlgebraTraceForm (subst_inRegAlg)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d : PTm n}

def splitAtLevel (p h X : PTm n) :=
  let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
  splitTable G.F p h (conductor (num 18480) X) (fullCount (num 18480) X) G.z

theorem moving_selection (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*conductor (num 18480) X)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
    let U := atLevel d X
    Γ ⊢[PRAAx] selectionData p h (conductor (num 18480) X) G.T (fullCount (num 18480) X)
      (splitAtLevel p h X) G.X U.E U.a U.C two := by
  let A := cyclicData (binaryIndex X) (ternaryIndex X)
  let f := fullCount (num 18480) X
  have sp := cyclic_split (binaryIndex X) (ternaryIndex X) hp
  have e : Γ ⊢[PRAAx] A.conductor ≐ conductor (num 18480) X := level_conductor X
  have ef : Γ ⊢[PRAAx] phi A.conductor ≐ f := by
    unfold f fullCount
    ipra_congr (phi (var 0) : PTm 1) with [e] using [phi]
  have b := trace_basis_at_level d X res
  have rt := (moving_actions X res).andE₁
  ipra_rw [mul_comm two f] at b using [subst_traceBasis]
  ipra_rw [mul_comm two f] at rt using [subst_inRegAlg]
  have sel := generator_selection hp hh (level.eqTrans (congrMul (.eqRefl h) e.eqSymm))
    (Order.le_of_eq ef.eqSymm) sp.generator (sp.degree.eqTrans ef) b rt
  ipra_rw [e] at sel using [subst_selectionData,subst_splitTable]
  exact sel

#print axioms moving_selection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
