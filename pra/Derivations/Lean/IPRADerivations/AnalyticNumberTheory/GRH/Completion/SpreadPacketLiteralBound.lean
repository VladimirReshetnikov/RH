import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralPerfect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetEnergy

/-! Exact Gram cancellation gives the raw singleton scalar tests at their original normalization, without any tolerance hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalConjugation (point)
open GaussianRationalMetric (qsub)
open GaussianRationalFiberVandermonde (delta)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_natural)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedTable (translate)
open SpreadPacketProjection (small allowance)
open SpreadPacketBudget (rawSquare tolerance tolerance_eq replace_bound)
open SpreadRamifiedBudget (accuracy)
open SpreadGramError (sub_congr)
open SpreadPairingCaps (fraction_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem erase (x y z : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul x y) (qmul (qsub z z) (point (qsub z z))) ≐ qmul x y := by
  ipra_gauss_eq

theorem scalar (S : PTm 3) (M d y b i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] cell (gram (translate S M d zero y) M d) i j ≐
      qmul (naturalPoint (accuracy b*accuracy b)) (delta i j)) :
    Γ ⊢[PRAAx] small (rawSquare b d)
      (SpreadPacketBudget.error S M d y (accuracy b*accuracy b) i j) := by
  have u := Common.one_le_mul _ _ hb hb
  have p := Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ u hb) hb) hd
  let z := qmul (naturalPoint (accuracy b*accuracy b)) (delta i j)
  refine replace_bound (tolerance_eq b d hb hd) (sub_congr (.eqRefl z) e) ?_
  exact positive_congr (erase _ _ z).eqSymm
    (positive_multiply _ _ (fraction_positive _ p) (positive_natural _))

#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
