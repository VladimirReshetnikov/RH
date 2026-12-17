import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableRaw

/-! Sum the signed determinant grid by permutation and by degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalFubini (column row_entry column_entry)
open GaussianRationalMatrixFiniteSums (delta_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianPolynomialDeterminantTerms (signPoint subst_signPoint)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress signedTermAtDegree
  subst_signedTermAtDegree signedWordsAtDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedData (w b N E m : PTm n) := pairT (point w b N) (pairT E m)
ipra_subst signedData

def signedGrid : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  qmul (inst2 weight (var 0) x)
    (signedTermAtDegree (fstT y) (fstT (sndT x)) (sndT y) (var 1) (var 0))

theorem signed_grid_at (w b N E m e t : PTm n) :
    Γ ⊢[PRAAx] inst3 signedGrid e t (signedData w b N E m) ≐
      qmul (monomial w b N e) (signedTermAtDegree E b m t e) := by
  ipra_eval [weight,subst_monomial,signedGrid,signedData,point,subst_inst2,subst_qmul,subst_signedTermAtDegree]

theorem signed_row (w b N E m e : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row signedGrid e (count m) (signedData w b N E m) ≐
      qmul (monomial w b N e) (signedWordsAtDegree E b m e) := by
  refine Prf.eqTrans ?_ (sum_multiply TerminalFillingPolynomialMinor.signedBody _ _
    (pairT E (pairT b (pairT m e))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_signedData,subst_pairT,subst_monomial]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((signed_grid_at _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (TerminalFillingPolynomialMinor.signed_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem signed_column (w b N E m t d : PTm n)
    (hd : Γ ⊢[PRAAx] lt (termAddress E b m (wordCode m t) m) d) :
    Γ ⊢[PRAAx] column signedGrid t d (signedData w b N E m) ≐
      qmul (signPoint m (wordCode m t)) (monomial w b N (termAddress E b m (wordCode m t) m)) := by
  refine Prf.eqTrans ?_ (weight_delta _ _ _ _ _ _ hd)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_he] using [subst_pairT,subst_signedData,subst_point,subst_termAddress,
    subst_wordCode,subst_signPoint]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((signed_grid_at _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (delta_body_at _ _ _ _).eqSymm
  unfold signedTermAtDegree
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    ((multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (weight_at _ _ _ _)))).eqSymm
  exact (qmul_commutative _ _).eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
    (qmul_associative _ _ _))

#print axioms signed_grid_at
#print axioms signed_row
#print axioms signed_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
