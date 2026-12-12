import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaPolynomial

/-! Assemble an entire theta packet from ordered conjugate samples.
The same generator is used in the support weights, the projection
weights, and all the translated response matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTracePacket

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open TerminalCrossPolynomial (value)
open TerminalThetaPolynomial (response support group)
open TerminalTraceGenerator (element)
open TerminalTraceEvaluation (padded sample at_element at_padded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fieldBody : PTm 3 :=
  element (fstT (var 2)) (fstT (sndT (var 2))) (cell (sndT (sndT (var 2))) (var 0) (var 1))
def fields (A m U h k : PTm n) := table fieldBody h k (pairT A (pairT m U))

def weightBody : PTm 3 :=
  padded (fstT (var 2)) (fstT (sndT (var 2))) (cell (sndT (sndT (var 2))) (var 0) zero)
def weights (A m U G : PTm n) := table weightBody G one (pairT A (pairT m U))

def translationBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  fields (fstT a) (sndT a) (response (fstT b) (var 0)) (fstT (sndT b)) (sndT (sndT b))

def translations (A m U N G X : PTm n) :=
  sequence translationBody G (pairT (pairT A m) (pairT U (pairT X N)))

def packet (A m U N G X : PTm n) :=
  pairT (translations A m U N G X)
    (pairT (fields A m (support U) X one) (weights A m (group U) G))

ipra_subst fields
ipra_subst weights
ipra_subst translations
ipra_subst packet

theorem at_fields (A m U h k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (fields A m U h k) i j ≐ element A m (cell U i j) := by
  refine (table_lookup fieldBody h k (pairT A (pairT m U)) i j hi hj).eqTrans ?_
  ipra_eval [fieldBody]

theorem at_group (A m U N G X z t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] value (cell (group (packet A m U N G X)) t zero) (pred m+pred m) z ≐
      sample A m (cell (group U) t zero) z := by
  refine Prf.eqTrans (TerminalCrossPolynomial.congr ?_) (at_padded _ _ _ _ hm)
  have e := snd_pair (Γ := Γ) (translations A m U N G X)
    (pairT (fields A m (support U) X one) (weights A m (group U) G))
  refine (cell_congr e.sndE (.eqRefl t) (.eqRefl zero)).eqTrans
    ((table_lookup weightBody G one (pairT A (pairT m (group U))) t zero ht (le_refl one)).eqTrans ?_)
  ipra_eval [weightBody]

theorem at_support (A m U N G X z x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] value (cell (support (packet A m U N G X)) x zero) (pred m) z ≐
      sample A m (cell (support U) x zero) z := by
  have e := snd_pair (Γ := Γ) (translations A m U N G X)
    (pairT (fields A m (support U) X one) (weights A m (group U) G))
  exact (TerminalCrossPolynomial.congr ((cell_congr e.fstE (.eqRefl x) (.eqRefl zero)).eqTrans
    (at_fields _ _ _ _ _ _ _ hx (le_refl one)))).eqTrans (at_element _ _ _ _ hm)

theorem at_response (A m U N G X z t x j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] value (cell (response (packet A m U N G X) t) x j) (pred m) z ≐
      sample A m (cell (response U t) x j) z := by
  have e : Γ ⊢[PRAAx] response (packet A m U N G X) t ≐ fields A m (response U t) X N := by
    refine (entry_congr (fst_pair _ _) (.eqRefl t)).eqTrans
      ((sequence_decode translationBody (x := pairT (pairT A m) (pairT U (pairT X N))) ht).eqTrans ?_)
    ipra_eval [translationBody]
  exact (TerminalCrossPolynomial.congr ((cell_congr e (.eqRefl x) (.eqRefl j)).eqTrans
    (at_fields _ _ _ _ _ _ _ hx hj))).eqTrans (at_element _ _ _ _ hm)

#print axioms at_group
#print axioms at_support
#print axioms at_response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTracePacket
