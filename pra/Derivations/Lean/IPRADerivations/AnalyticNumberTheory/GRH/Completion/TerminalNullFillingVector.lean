import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingFold

/-! Evaluate a complete filling polynomial in the lifted monic ring.
The degree bound on the final buffer controls every intermediate
convolution, and the empty product is the packet's searched unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial
  fillingHorizon subst_fillingHorizon filling_horizon_succ)
open private fold_succ from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
open SourceCoefficientReductionIntegralCoefficients (filling_prefix_integral)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem vector_congr (q F W : PTm n) {A B a b : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] polynomialVector q F W A a ≐ polynomialVector q F W B b := by
  ipra_congr (polynomialVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl F,.eqRefl W,h,e]

theorem filling_vector (p F S H J A T d N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hdeg : Γ ⊢[PRAAx] lt (pw p J * fillingHorizon A (succ T) d) F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) :
    Γ ⊢[PRAAx] fillingProduct p F S H J A (succ T) d ≐ polynomialVector (pw p (succ H)) F (pw p J)
      (fillingPolynomial A (succ T) d) (fillingHorizon A (succ T) d) := by
  ipra_induct_upto d using [subst_fillingProduct,subst_polynomialVector,subst_fillingPolynomial,
    subst_fillingHorizon]
  · have dim := le_trans (Common.one_le_succ _) hdeg
    have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
    exact (filling_product_zero p F S H J A _).eqTrans (empty_filling_vector p F S H _ A _ hp dim pos)
  · ipra_step [ih,hi] with [hp,hF,hdeg,labels,radix] using [Fermat.subst_prime,subst_fillingProduct,
      subst_polynomialVector,subst_fillingPolynomial,subst_fillingHorizon,subst_columnsLabelRange,
      subst_traceHeightSum]
    ipra_scope i sh Δ shifting [p,F,S,H,J,A,T,d,N]
    let b := succ T'
    let c := entry A' i
    have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J'
    have room := filling_prefix_room _ _ A' b d' i hdeg hi
    have step := filling_product_step p' F' S' H' J' A' T' d' N' i _ hp hF labels radix hi ih
    have productEq := polynomial_mul p' F' S' H' _ _ _ _ _ hp pos room
      (filling_prefix_integral A' b i) (filling_column_integral c b)
    refine step.eqTrans (productEq.eqTrans ?_)
    exact vector_congr _ _ _ (fold_succ A' b i).eqSymm (filling_horizon_succ A' b i).eqSymm

#print axioms filling_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
