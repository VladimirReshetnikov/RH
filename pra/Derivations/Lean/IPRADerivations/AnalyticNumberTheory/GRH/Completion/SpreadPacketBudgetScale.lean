import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetGram

/-! For the singleton source, cancel all common factors in the raw allowance. The squared Gaussian error in unnormalized units is at most 4096 divided by b to the fourth power times d. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadGramError (unitFraction sub_congr)
open SpreadPacketProjection (allowance rawCost small)
open SpreadProjectedOrbit (sixth)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tolerance (b d : PTm n) := allowance (b*b*b*b*d) (num 8*num 8*num 8*num 8)

theorem tolerance_eq (b d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] tolerance b d ≐ rawCost (accuracy b*accuracy b)
      (allowance ((sixth b*sixth b)*((one+zero)*(d*d))) (one*d)) := by
  unfold tolerance rawCost allowance unitFraction naturalPoint accuracy sixth
  ipra_gauss_eq with [hb,hd]

theorem replace_bound {u v x y : PTm n}
    (a : Γ ⊢[PRAAx] u ≐ v) (e : Γ ⊢[PRAAx] y ≐ x)
    (h : Γ ⊢[PRAAx] small u x) : Γ ⊢[PRAAx] small v y :=
  positive_congr (sub_congr a (qmul_congr e (point_congr e)).eqSymm) h

#print axioms tolerance_eq
#print axioms replace_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
