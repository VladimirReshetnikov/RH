import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageExact

/-! On a fixed right assignment, only the left determinant varies with the source point. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalMonicReduction (evaluate_congr)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open MinorSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightData (Y m S V r a : PTm n) :=
  pairT (pairT Y m) (pairT (pairT S V) (pairT r a))
ipra_subst weightData

def weight : PTm 2 :=
  let p := fstT (var 1)
  let q := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  qmul (sndT t) (rightValue (fstT p) (sndT p) (fstT q) (sndT q) (fstT t) (var 0))

theorem weight_at (Y m S V r a i : PTm n) :
    Γ ⊢[PRAAx] scalar weight i (weightData Y m S V r a) ≐ qmul a (rightValue Y m S V r i) := by
  unfold scalar
  ipra_eval [weight,weightData,subst_rightValue,subst_qmul]

theorem left_at (b z Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] leftValue (powerSites b z Q N m) m S V r i ≐
      evaluate (rowPolynomial (family false N m S V r) b r i) z :=
  (left_word_value (powerVector b z (volume Q N m)) _ _ _ _ _ _ _ layout fits hi).eqTrans
    ((power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ layout fits hi)).eqTrans
      (evaluate_congr (family_polynomial false b N m S V r i hi) (.eqRefl z)).eqSymm)

#print axioms weight_at
#print axioms left_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
