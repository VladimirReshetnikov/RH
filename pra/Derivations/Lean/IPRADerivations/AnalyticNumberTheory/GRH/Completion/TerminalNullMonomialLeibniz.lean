import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialMatrix

/-! Read the retained unsigned Leibniz products of all the lifted minors
along a supported filling trace. The result is the complete lifted
code produced by evaluating the multiplicities of that degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open TerminalFillingSupportTrace (traceWord subst_traceWord coefficientSupported)
open TerminalFillingTraceLabelCounts (factorLabels factorHeight subst_factorHeight traceLabelsBound
  traceHeightSum)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual unsigned Leibniz term selected by reverse trace step k. -/
def traceLeibnizTerm (p F S H J A b d j k : PTm n) :=
  let E := fstT (entry A (monus d (succ k)))
  let m := factorHeight A d k
  liftTerm p F S H (monomialMatrix p F J b E m) m (traceWord A b d j k)
ipra_subst traceLeibnizTerm [subst_liftTerm,subst_monomialMatrix,subst_factorHeight,subst_traceWord,subst_entry]

theorem trace_leibniz_term (p F S H J A b d j k : PTm n) :
    Γ ⊢[PRAAx] traceLeibnizTerm p F S H J A b d j k ≐
      labelProduct kroneckerBody p F S H (factorLabels A b d j k)
        (pairT (pw p J) b) (factorHeight A d k) :=
  monomial_lift_term p F S H J b _ _ _

def traceLeibnizBody : PTm 2 :=
  let q := fstT (fstT (var 1))
  let z := sndT (fstT (var 1))
  let r := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  traceLeibnizTerm (fstT q) (sndT q) (fstT z) (sndT z) (sndT t) (fstT r) (sndT r)
    (fstT (fstT t)) (sndT (fstT t)) (var 0)

theorem trace_leibniz_body_at (p F S H J A b d j k : PTm n) :
    Γ ⊢[PRAAx] inst2 traceLeibnizBody k (traceListData p F S H A b d j J) ≐
      traceLeibnizTerm p F S H J A b d j k := by
  ipra_eval [traceLeibnizBody,traceListData,subst_traceLeibnizTerm]

def traceLeibnizProduct (p F S H J A b d j : PTm n) :=
  liftedProduct traceLeibnizBody p F S H d (traceListData p F S H A b d j J)
ipra_subst traceLeibnizProduct [subst_liftedProduct,subst_traceListData]

theorem trace_leibniz_product (p F S H J A b d j : PTm n) :
    Γ ⊢[PRAAx] traceLeibnizProduct p F S H J A b d j ≐
      traceLabelProduct kroneckerBody p F S H A b d j (pairT (pw p J) b) := by
  apply product_fold_congr_bounded traceLeibnizBody (traceListBody kroneckerBody)
  ipra_enter [_hk] using [subst_traceListData]
  ipra_scope k sh Δ shifting [p,F,S,H,J,A,b,d,j]
  exact (trace_leibniz_body_at p' F' S' H' J' A' b' d' j' k).eqTrans
    ((trace_leibniz_term p' F' S' H' J' A' b' d' j' k).eqTrans
      (trace_list_body_at kroneckerBody p' F' S' H' A' b' d' j' _ k).eqSymm)

theorem trace_leibniz_degree (p F S H J A d T N j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (support : Γ ⊢[PRAAx] coefficientSupported A (succ T) d j)
    (labels : Γ ⊢[PRAAx] traceLabelsBound A (succ T) d j N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) :
    Γ ⊢[PRAAx] traceLeibnizProduct p F S H J A (succ T) d j ≐ degreeProduct p F S H J (succ T) N j :=
  (trace_leibniz_product p F S H J A _ d j).eqTrans
    (trace_product_degree p F S H J A d T N j hp hF support labels radix)

#print axioms trace_leibniz_term
#print axioms trace_leibniz_body_at
#print axioms trace_leibniz_product
#print axioms trace_leibniz_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
