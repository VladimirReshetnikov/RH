import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassConjugate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionCoefficients

/-! Principal term of a level loss. Only the identity coefficient
of the projection and the mean-square estimate on the averaged
character need numerical bounds. The trace itself uses the original
character. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadProjectionPairing (orthogonal)
open SpreadGramError (inner sub_congr principal_of_lists)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def symmetrize (c t : PTm n) := qmul (naturalPoint c) (qadd t (point t))

def meanEnergy (Y p : PTm 2) (N G x y : PTm n) :=
  let z := pairT G (pairT x y)
  inner (average Y p) (average Y p) N z z

theorem principal (Y p q : PTm 2) (N G k P y a b c d w : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le one G)
    (hp : Γ ⊢[PRAAx] orthogonal P N)
    (hc : Γ ⊢[PRAAx] central coeff p q N G (pairT k P) y)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (qmul (naturalPoint (k*k)) (cell P zero zero))))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (meanEnergy Y p N G (pairT k P) y)))
    (fit : Γ ⊢[PRAAx] le (c*(a+b)) (d*w)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w))
      (symmetrize c (inner coeff Y N (pairT k P) y))) := by
  let x := pairT k P
  let z := pairT G (pairT x y)
  have e := average_pair coeff Y p q N G x y hG hc
  have back := (reverse (Γ := Γ) coeff (average Y p) N x z).eqSymm.eqTrans (point_congr e)
  exact principal_of_lists coeff (average Y p) N x z a b d w c _
    (positive_congr (sub_congr (.eqRefl _) (coeff_energy k P N hN hp).eqSymm) hx)
    hy fit (qmul_congr (.eqRefl _) (qadd_congr e back))

#print axioms principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
