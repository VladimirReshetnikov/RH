import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceInvertible
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceConjugacy

/-! # The filter is constant on rational trace classes

The local unit test and the longer list of trace digits are
both determined by the first m rational power traces. The
change of basis need not preserve the integral lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (subst_contains)
open RationalCyclicAction (sameTraces sameTraces_intertwine)
open RationalMatrixAlgebra
open RationalMatrixValuation (traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m h A B V U : PTm n}

theorem listedValue.eq_of_traces (G : PTm 2) (a h L z D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] listedValue G p a m h L z A D ≐ listedValue G p a m h L z B D := by
  have unit := frameTest_eq_of_traces hp ia ib tr
  have digits := sameTraces.signature p (signatureDepth a m h) (m+a) hm tr
  dsimp only [listedValue]
  ipra_rw [unit,digits] using [subst_condVal,subst_eqb,subst_contains]

theorem listedValue.intertwine (G : PTm 2) (a h L z D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (link : Γ ⊢[PRAAx] matEq (matMul A V m m m) (matMul V B m m m) m m)
    (vu : Γ ⊢[PRAAx] matEq (matMul V U m m m) (identityMat m) m m)
    (uv : Γ ⊢[PRAAx] matEq (matMul U V m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] listedValue G p a m h L z A D ≐ listedValue G p a m h L z B D :=
  listedValue.eq_of_traces G a h L z D hp hm ia ib (sameTraces_intertwine link vu uv)

theorem listedWeights.at_trace_class (G W : PTm 2) (a h u R x L w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    let z := readingContext p a m h u R x
    let i := localPack p (signatureDepth a m h) m m A
    Γ ⊢[PRAAx] inst2 (listedWeights G W) i (listedArgs L z w) ≐
      listedValue G p a m h L z B (inst2 W i w) :=
  (listedWeights_at_code G W a h u R x L w hp ia).eqTrans
    (listedValue.eq_of_traces G a h _ _ _ hp hm ia ib tr)

#print axioms listedValue.eq_of_traces
#print axioms listedValue.intertwine
#print axioms listedWeights.at_trace_class

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
