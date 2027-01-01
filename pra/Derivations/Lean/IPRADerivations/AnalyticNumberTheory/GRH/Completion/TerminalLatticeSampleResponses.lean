import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFamily

/-! # Reading the response component of a sampled family

The selected prefix stores lists of translates. The suffix stores
the direct response matrix. Both are read from the first component. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (cell table table_lookup)
open RationalArithmetic (select_one select_zero)
open TerminalThetaPolynomial (response)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j t c k G : PTm n}

def responseTable (W P c N k G X r : PTm n) :=
  table (fstT familyBody) c k (data W P N G X r)

ipra_subst responseTable

theorem responseTable_at (W P N G X r : PTm n) (hh : Γ ⊢[PRAAx] lt h c)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (responseTable W P c N k G X r) h j ≐
      fstT (column W (cell P h j) N G X r j) := by
  refine (table_lookup (fstT familyBody) c k (data W P N G X r) h j hh hj).eqTrans ?_
  ipra_eval [familyBody,data]

theorem responseTable_selected (W P N X : PTm n) {r : PTm n}
    (hh : Γ ⊢[PRAAx] lt h c) (hj : Γ ⊢[PRAAx] lt j k)
    (sel : Γ ⊢[PRAAx] lt j r) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] entry (cell (responseTable W P c N k G X r) h j) t ≐
      matrix W (response (cell P h j) t) X N := by
  have e := responseTable_at W P N G X r hh hj
  unfold column at e
  have a := Common.sg_of_one_le (Common.one_le_monus_of_lt j r sel)
  exact (entry_congr (e.eqTrans (congrFst (select_one _ _ _ a))) (.eqRefl _)).eqTrans
    (response_at _ _ _ _ _ _ ht)

theorem responseTable_direct (W P N G X : PTm n) {r : PTm n}
    (hh : Γ ⊢[PRAAx] lt h c) (hj : Γ ⊢[PRAAx] lt j k) (aux : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (responseTable W P c N k G X r) h j ≐
      matrix W (fstT (cell P h j)) G N := by
  have e := responseTable_at W P N G X r hh hj
  unfold column at e
  have a := (Common.congrSg aux).eqTrans Signum.sg_zero
  exact e.eqTrans (select_zero _ _ _ a).fstE

#print axioms subst_responseTable
#print axioms responseTable_at
#print axioms responseTable_selected
#print axioms responseTable_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
