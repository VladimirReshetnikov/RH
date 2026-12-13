import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralLabels

/-! Construct the full address packet for arbitrary positive support and group sizes. The two weight columns use only the first index, and all response rows read the same prescribed coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open TerminalThetaPolynomial (response support group)
open TerminalLatticeSample (selected matrix matrix_at response_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def needle (N z o : PTm n) :=
  table (choose (fstT (var 2)) (sndT (var 2)) zero (var 0)) N one (pairT z o)
ipra_subst needle

def row (K X z a u j : PTm n) :=
  table (choose (fstT (fstT (var 2))) (sndT (fstT (var 2)))
      (fstT (sndT (var 2)) + var 1) (sndT (sndT (var 2)))) X K
    (pairT (pairT z a) (pairT u j))
ipra_subst row

def program (K G X z o a c j : PTm n) :=
  pairT (sequence (var 1) G (row K X z a (K*c) j))
    (pairT (needle X z o) (needle G z o))
ipra_subst program

theorem needle_at (N z o r : PTm n) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] cell (needle N z o) r zero ≐ choose z o zero r := by
  refine (table_lookup _ _ _ _ _ _ hr (le_refl one)).eqTrans ?_
  ipra_eval [inst3,subst_choose]

theorem row_at (K X z a u j r t : PTm n) (hr : Γ ⊢[PRAAx] lt r X)
    (ht : Γ ⊢[PRAAx] lt t K) :
    Γ ⊢[PRAAx] cell (row K X z a u j) r t ≐ choose z a (u+t) j := by
  refine (table_lookup _ _ _ _ _ _ hr ht).eqTrans ?_
  ipra_eval [inst3,subst_choose]

theorem response_row (K G X z o a c j g : PTm n) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] response (program K G X z o a c j) g ≐ row K X z a (K*c) j :=
  (entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans
    (sequence_decode (var 1) (x := row K X z a (K*c) j) hg)

theorem support_eq (W P K G X : PTm n) :
    Γ ⊢[PRAAx] support (selected W P K G X) ≐ matrix W (support P) X one :=
  (snd_pair _ _).fstE

theorem group_eq (W P K G X : PTm n) :
    Γ ⊢[PRAAx] group (selected W P K G X) ≐ matrix W (group P) G one :=
  (snd_pair _ _).sndE

#print axioms needle_at
#print axioms row_at
#print axioms response_row
#print axioms support_eq
#print axioms group_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
