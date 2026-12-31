import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMovingClasses

/-! # Trace of the moving ordinary metric

The five prime-power factors multiply the trace on the quadratic
order by the square of the full place count. No field or splitting
hypotheses enter this computation. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open OrdinaryTwistParameter (coefficient)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (weight tensor_weight binary_weight cyclotomic_weight quadratic_weight)
open RationalSignedInteger (natCode natCode_congr)
open RationalStarAlgebraTraceForm (subst_basisTraceGram)
open SpreadNeighborOrdinaryConductor (conductor conductor_totient)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace OrdinaryTraceExtension

theorem tables_weight (A : TraceOrder n) (a b w : PTm n)
    (hw : Γ ⊢[PRAAx] A.weight ≐ natCode w) :
    let f := phi (conductor (succ a) b)
    Γ ⊢[PRAAx] (tables A a b).weight ≐ natCode (f*f*w) := by
  have h₁₁ := tensor_weight _ _ (cyclotomic_weight (num 11) (num 10) one (le_refl _)) hw
  have h₇ := tensor_weight _ _ (cyclotomic_weight (num 7) (num 6) one (le_refl _)) h₁₁
  have h₅ := tensor_weight _ _ (cyclotomic_weight (num 5) (num 4) one (le_refl _)) h₇
  have h₃ := tensor_weight _ _ (cyclotomic_weight (num 3) two (pw (num 3) b)
    (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b)) h₅
  refine (tensor_weight _ _ (binary_weight a) h₃).eqTrans (natCode_congr ?_)
  ipra_rw [conductor_totient (succ a) b]
  rw [show (two : PTm n) = num 2 from rfl]
  ipra_ring

#print axioms tables_weight

end OrdinaryTraceExtension

namespace OrdinaryMovingTrace

theorem metric_weight (d X : PTm n) :
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] matTrace (metric d X) (two*f) ≐ natCode (f*f*(two+two*coefficient d)) := by
  let a := binaryIndex X
  let b := ternaryIndex X
  have h := OrdinaryTraceExtension.tables_weight _ a b _ (quadratic_weight (Γ := Γ) (coefficient d) d)
  have f : Γ ⊢[PRAAx] phi (conductor (succ a) b) ≐ fullCount (num 18480) X := by
    unfold fullCount
    ipra_congr (phi (var 0) : PTm 1) with [level_conductor X] using [phi]
  refine Prf.eqTrans ?_ (h.eqTrans (natCode_congr (congrMul (congrMul f f) (.eqRefl _))))
  dsimp only [metric]
  ipra_rw [← dimension d X] using [subst_matTrace,subst_basisTraceGram]

#print axioms metric_weight

end OrdinaryMovingTrace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
