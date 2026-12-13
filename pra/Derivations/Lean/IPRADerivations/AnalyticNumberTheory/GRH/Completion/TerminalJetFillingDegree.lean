import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetPrimePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDigits

/-! Every supported exponent of the filling polynomial has the required homogeneous degree when read in the actual Kronecker radix. Hence its coordinate factorials contribute a common prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingKronecker (totalDegree)
open SourceCoefficientReductionPivotDigits (supported_counts trace_labels_bound_of_columns)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts trace_digit_of_supported_degree
  traceHeightSum subst_traceHeightSum traceCounts traceLabelsBound subst_traceLabelsBound)
open TerminalFillingSupportTrace (coefficientSupported subst_coefficientSupported)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_degree (F d j N T : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d j)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    Γ ⊢[PRAAx] totalDegree (degreeCounts (succ T) j N) N ≐ traceHeightSum F d d := by
  have range := trace_labels_bound_of_columns F (succ T) d j N labels
  refine Prf.eqTrans ?_ (supported_counts F d j N T support range).andE₂
  apply sum_congr_bounded degreeBody degreeBody
  ipra_enter [hi] with [support,range,radix] using [subst_coefficientSupported,subst_traceLabelsBound,
    subst_traceHeightSum,subst_degreeCounts,TerminalFillingTraceLabelCounts.subst_traceCounts]
  rw [degree_body_at,degree_body_at]
  exact (degree_counts_at _ _ _ _ hi).eqTrans
    (trace_digit_of_supported_degree _ _ _ _ _ _ support range radix hi)

theorem supported_factorial_dvd (F d j N T p L e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d j)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T)
    (small : Γ ⊢[PRAAx] lt (traceHeightSum F d d) (pw p L))
    (enough : Γ ⊢[PRAAx] lt (monus p one*(e+N*L)) (traceHeightSum F d d)) :
    Γ ⊢[PRAAx] dvd (pw p (succ e)) (multiFact (degreeCounts (succ T) j N) N) :=
  homogeneous_dvd p L _ N e _ hp (filling_degree F d j N T support labels radix) small enough

#print axioms filling_degree
#print axioms supported_factorial_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility
