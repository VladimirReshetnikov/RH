import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexDilation

/-! Scale the original action before descent. Read the sampled
eigenvalue directly from column zero of the rational matrix product.
The residual on every column uses this same scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values_congr evaluation_congr)
open GaussianPolynomialMonicNorm (input)
open GaussianPolynomialMultiplicationMatrix (stage_zero pairing_stage_evaluation normalized_values_evaluation)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr scalarZero)
open RationalMatrixProductDeterminant (product subst_product)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalIndexedMatrix (mul lift)
open TerminalIndexSplit (dilate subst_dilate scaled_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (F H c m : PTm n) := dilate c (multiplicationMatrix F H m) m
def image (F H c T m : PTm n) := product (vandermonde T m) (action F H c m) m
def defect (F H c T m i j : PTm n) :=
  qnegative (qmul (embed c) (qmul (rootError F T m i) (correction F H T m i j)))

ipra_subst action [subst_dilate,subst_multiplicationMatrix]
ipra_subst image
ipra_subst defect

private theorem scale (F H c T m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift (vandermonde T m) m) (lift (action F H c m) m) m) i j ≐
      qmul (embed c) (cell (mul (lift (vandermonde T m) m) (embeddedMatrix F H m) m) i j) :=
  (TerminalIndexedMatrix.get (scaled_coordinates _ _ _ _) hi hj).eqTrans
    (TerminalIndexedScale.left _ _ _ _ _ hi hj)

theorem first (F H c T m i : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell (image F H c T m) i zero) ≐ qmul (embed c) (value H T m i) := by
  have u : Γ ⊢[PRAAx] lt zero m := h.andE₁
  refine (embedded (vandermonde T m) (action F H c m) m m m i zero hi u).eqTrans
    ((scale _ _ _ _ _ _ _ hi u).eqTrans (qmul_congr (.eqRefl _) ?_))
  refine (pairing _ _ _ _ _ _ h hi u).eqTrans
    ((pairing_stage_evaluation _ _ _ _ _ _ _ _ h.andE₁ u).eqTrans ?_)
  exact (evaluation_congr (values_congr (stage_zero _ _ _ _ _) (.eqRefl _) (.eqRefl _))
    (.eqRefl _)).eqTrans (normalized_values_evaluation _ _ _ _)

private theorem rearrange (c a w b e : PTm n) (h : Γ ⊢[PRAAx] qsub (qmul a w) b ≐ e) :
    Γ ⊢[PRAAx] qmul c b ≐ qadd (qmul (qmul c a) w) (qnegative (qmul c e)) := by
  ipra_rw [h.eqSymm]
  ipra_gauss_eq

theorem scaled (F H c T m i j : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift (vandermonde T m) m) (lift (action F H c m) m) m) i j ≐
      qadd (qmul (embed (cell (image F H c T m) i zero)) (cell (lift (vandermonde T m) m) i j))
        (defect F H c T m i j) := by
  ipra_rw [first F H c T m i h hi]
  exact (scale _ _ _ _ _ _ _ hi hj).eqTrans (rearrange _ _ _ _ _ (evaluation_residual _ _ _ _ _ _ h hi hj))

#print axioms first
#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
