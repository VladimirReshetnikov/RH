import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedFamily

/-! Weighted sums of the original filling polynomials at their own
horizons. Each summand has exactly the same weight as its marked row. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon
  subst_fillingPolynomial subst_fillingHorizon)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open SourceCoefficientReductionInverseCap (markedTable markedHorizon subst_markedTable subst_markedHorizon)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fillingVector (q F W R b d i : PTm n) :=
  polynomialVector q F W (fillingPolynomial (entry R i) b d) (fillingHorizon (entry R i) b d)
ipra_subst fillingVector [subst_polynomialVector,subst_fillingPolynomial,subst_fillingHorizon,subst_entry]

def weightedFillingData (q F W A R b d : PTm n) :=
  pairT (pairT (pairT q F) (pairT W A)) (pairT R (pairT b d))
ipra_subst weightedFillingData

def fillingWeight : PTm 2 := entry (sndT (sndT (fstT (var 1)))) (var 0)

def fillingVectorBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  fillingVector (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (fstT v)
    (fstT (sndT v)) (sndT (sndT v)) (var 0)

def weightedFillings (q F W A R b d N : PTm n) :=
  weightedVector fillingWeight fillingVectorBody q F N (weightedFillingData q F W A R b d)
ipra_subst weightedFillings [subst_weightedVector,subst_weightedFillingData]

theorem filling_weight_at (q F W A R b d i : PTm n) :
    Γ ⊢[PRAAx] inst2 fillingWeight i (weightedFillingData q F W A R b d) ≐ entry A i := by
  ipra_eval [fillingWeight,weightedFillingData,subst_entry]

theorem filling_vector_body_at (q F W A R b d i : PTm n) :
    Γ ⊢[PRAAx] inst2 fillingVectorBody i (weightedFillingData q F W A R b d) ≐
      fillingVector q F W R b d i := by
  ipra_eval [fillingVectorBody,weightedFillingData,subst_fillingVector]

theorem evaluate_marked_rows (p F S H J v D P d N A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] le (succ (markedHorizon D P d N)) (pw (diagramRadix D d) v))
    (fit : Γ ⊢[PRAAx] le (pw p J * succ (markedHorizon D P d N)) F) :
    Γ ⊢[PRAAx] evaluateRows p F S H J (diagramRadix D d) v A (markedTable D P d N) N
      (succ (markedHorizon D P d N)) ≐ weightedFillings (pw p (succ H)) F (pw p J) A
        (diagramPolynomials D P d N) (diagramRadix D d) d N := by
  refine evaluate_combination fillingWeight fillingVectorBody _ _ _ _ _ _ _ _ _ _ _ _
    hp (Common.one_le_succ _) hl fit ?_
  unfold rowCombination
  ipra_enter [hi] with [hp,hl,fit] using [Fermat.subst_prime,subst_weightedFillingData,
    subst_diagramPolynomials,subst_diagramRadix,subst_markedTable,subst_markedHorizon,subst_evaluateRow]
  ipra_scope i sh Δ shifting [p,F,S,H,J,v,D,P,d,N,A]
  refine .andI (filling_weight_at _ _ _ _ _ _ _ i) ?_
  exact (filling_vector_body_at _ _ _ _ _ _ _ i).eqTrans
    (evaluate_marked_row p' F' S' H' J' v' D' P' d' N' i hp hl fit hi).eqSymm

#print axioms filling_weight_at
#print axioms filling_vector_body_at
#print axioms evaluate_marked_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
