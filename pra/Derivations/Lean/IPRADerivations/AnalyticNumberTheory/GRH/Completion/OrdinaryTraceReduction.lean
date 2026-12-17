import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGoodPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceOrder

/-! # Reducedness of the smaller order at each conductor prime

At every step use the integral dual frame of the factors already
adjoined. In particular the test at 2 works at every ternary level. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num)
open RationalMatrixValuation (reducedAt)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder
open private p2 p3 p5 p7 p11 from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem away_num {j d : ℕ} (hj : 1 ≤ j) (hr : d % j ≠ 0) :
    Γ ⊢[PRAAx] neg (dvd (num j : PTm n) (num d)) :=
  .impI (not_dvd_num d j hj hr (.eqRefl _) .hyp0)

theorem reduced_11 :
    Γ ⊢[PRAAx] reducedAt (num 11) (quadratic : TraceOrder n).E (quadratic : TraceOrder n).dim := by
  apply reduced p11 quadratic_valid
  exact quadratic_good _ _ _ _ _ (away_num (by decide) (by decide))

theorem reduced_7 :
    Γ ⊢[PRAAx] reducedAt (num 7) (tail11 : TraceOrder n).E (tail11 : TraceOrder n).dim := by
  apply reduced p7 tail11_valid
  refine tensor_good p7 (cyclotomic_good _ p7 (away_num (by decide) (by decide))) ?_
  exact quadratic_good _ _ _ _ _ (away_num (by decide) (by decide))

theorem reduced_5 :
    Γ ⊢[PRAAx] reducedAt (num 5) (tail7 : TraceOrder n).E (tail7 : TraceOrder n).dim := by
  apply reduced p5 tail7_valid
  refine tensor_good p5 (cyclotomic_good _ p5 (away_num (by decide) (by decide))) ?_
  refine tensor_good p5 (cyclotomic_good _ p5 (away_num (by decide) (by decide))) ?_
  exact quadratic_good _ _ _ _ _ (away_num (by decide) (by decide))

theorem reduced_3 :
    Γ ⊢[PRAAx] reducedAt (num 3) (tail5 : TraceOrder n).E (tail5 : TraceOrder n).dim := by
  apply reduced p3 tail5_valid
  refine tensor_good p3 (cyclotomic_good _ p3 (away_num (by decide) (by decide))) ?_
  refine tensor_good p3 (cyclotomic_good _ p3 (away_num (by decide) (by decide))) ?_
  refine tensor_good p3 (cyclotomic_good _ p3 (away_num (by decide) (by decide))) ?_
  exact quadratic_good _ _ _ _ _ (away_num (by decide) (by decide))

theorem reduced_2 (b : PTm n) :
    Γ ⊢[PRAAx] reducedAt (num 2) (tail3 b).E (tail3 b).dim := by
  apply reduced p2 (tail3_valid b)
  refine tensor_good p2 (cyclotomic_power_good _ b p2 (away_num (by decide) (by decide))) ?_
  refine tensor_good p2 (cyclotomic_good _ p2 (away_num (by decide) (by decide))) ?_
  refine tensor_good p2 (cyclotomic_good _ p2 (away_num (by decide) (by decide))) ?_
  refine tensor_good p2 (cyclotomic_good _ p2 (away_num (by decide) (by decide))) ?_
  exact quadratic_good _ _ _ _ _ (away_num (by decide) (by decide))

#print axioms reduced_11
#print axioms reduced_7
#print axioms reduced_5
#print axioms reduced_3
#print axioms reduced_2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
