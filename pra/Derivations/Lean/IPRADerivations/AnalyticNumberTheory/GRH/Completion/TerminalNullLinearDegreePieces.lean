import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeMonomial

/-! Read a coefficient of the whole linear form as a sum of the
corresponding coefficients of its sparse entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearPieceData (M i b H e : PTm n) := pairT (linearBufferData M i b H) e
ipra_subst linearPieceData

def linearPieceBody : PTm 2 :=
  let y := fstT (var 1)
  let u := fstT y
  let v := sndT y
  exponentCoefficient (linearPiece (fstT u) (sndT u) (fstT v) (sndT v) (var 0))
    (sndT v) (sndT (var 1))

theorem linear_piece_coefficient (M i b H e a : PTm n) :
    Γ ⊢[PRAAx] inst2 linearPieceBody a (linearPieceData M i b H e) ≐
      exponentCoefficient (linearPiece M i b H a) H e := by
  ipra_eval [linearPieceBody,linearPieceData,linearBufferData,subst_exponentCoefficient,
    subst_linearPiece]

theorem linear_polynomial_coefficient (M m i b H e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (linearPolynomial M m i b H) H e ≐
      sum linearPieceBody m (linearPieceData M i b H e) := by
  ipra_induct_upto m using [subst_exponentCoefficient,subst_linearPolynomial,subst_sum,
    subst_linearPieceData]
  · ipra_rw [linear_polynomial_zero M i b H] using [subst_exponentCoefficient]
    exact (linear_zero_coefficient _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
  · ipra_step [ih,_ha] using [subst_exponentCoefficient,subst_linearPolynomial,subst_sum,
      subst_linearPieceData]
    ipra_rw [linear_polynomial_step] using [subst_exponentCoefficient]
    refine (linear_add_coefficient _ _ _ _).eqTrans ?_
    exact (qadd_congr ih (linear_piece_coefficient _ _ _ _ _ _).eqSymm).eqTrans
      (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm

#print axioms linear_piece_coefficient
#print axioms linear_polynomial_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
