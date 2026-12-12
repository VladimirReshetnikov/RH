import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTracePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaAuxiliary

/-! Compile the selected and auxiliary columns with the same generator
and the same number of group terms. An auxiliary entry contains just
the translated value matrix and the group weights. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceFamily

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open RationalArithmetic (select select_one select_zero)
open TerminalCrossPolynomial (value)
open TerminalThetaPolynomial (inputs group)
open TerminalTraceEvaluation (sample at_element at_padded)
open TerminalTraceGenerator (element)
open TerminalTracePacket (packet fields weights at_fields)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def auxiliary (A m U N G X : PTm n) :=
  TerminalThetaAuxiliary.packet (fields A m (fstT U) G N) (weights A m (sndT U) G) (pred m) G X

def column (A m U N G X r j : PTm n) :=
  select (Signum.sg (monus r j)) (auxiliary A m U N G X) (packet A m U N G X)

def data (A m P N G X r : PTm n) :=
  pairT (pairT (pairT A m) (pairT P N)) (pairT (pairT G X) r)

def body : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  column (fstT (fstT a)) (sndT (fstT a)) (cell (fstT (sndT a)) (var 0) (var 1))
    (sndT (sndT a)) (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 1)

def family (A m P c N k G X r : PTm n) :=
  table body c k (data A m P N G X r)

ipra_subst auxiliary
ipra_subst column
ipra_subst data
ipra_subst family

theorem lookup (A m P c N k G X r p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (family A m P c N k G X r) p j ≐ column A m (cell P p j) N G X r j := by
  refine (table_lookup body c k (data A m P N G X r) p j hp hj).eqTrans ?_
  ipra_eval [body,data]

theorem selected (A m P c N k G X r p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (family A m P c N k G X r) p j ≐ packet A m (cell P p j) N G X :=
  (lookup _ _ _ _ _ _ _ _ _ _ _ hp (le_trans hj hr)).eqTrans
    (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r hj)))

theorem extra (A m P c N k G X r p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (family A m P c N k G X r) p j ≐ auxiliary A m (cell P p j) N G X :=
  (lookup _ _ _ _ _ _ _ _ _ _ _ hp hj).eqTrans
    (select_zero _ _ _ ((Common.congrSg hr).eqTrans Signum.sg_zero))

theorem direct_input (A m U N G X z t i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hX : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] lt t G) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (inputs (auxiliary A m U N G X) (pred m) N G X z) i t ≐
      sample A m (cell (fstT U) t i) z :=
  (TerminalThetaAuxiliary.input _ _ _ _ _ _ _ _ _ hX ht hi).eqTrans
    ((TerminalCrossPolynomial.congr (at_fields _ _ _ _ _ _ _ ht hi)).eqTrans (at_element _ _ _ _ hm))

theorem direct_weight (A m U N G X z t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] value (cell (group (auxiliary A m U N G X)) t zero) (pred m+pred m) z ≐
      sample A m (cell (sndT U) t zero) z := by
  have e := TerminalThetaAuxiliary.group_at (Γ := Γ) (fields A m (fstT U) G N)
    (weights A m (sndT U) G) (pred m) G X
  refine Prf.eqTrans (TerminalCrossPolynomial.congr ?_) (at_padded _ _ _ _ hm)
  refine (cell_congr e (.eqRefl t) (.eqRefl zero)).eqTrans
    ((table_lookup TerminalTracePacket.weightBody G one (pairT A (pairT m (sndT U))) t zero ht (le_refl one)).eqTrans ?_)
  ipra_eval [TerminalTracePacket.weightBody]

#print axioms selected
#print axioms extra
#print axioms direct_input
#print axioms direct_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceFamily
