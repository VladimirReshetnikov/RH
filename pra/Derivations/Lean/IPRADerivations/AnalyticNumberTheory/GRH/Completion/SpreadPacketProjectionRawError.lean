import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionExactError
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingCaps

/-! Test the error in the unnormalized amplitudes themselves. The allowed squared discrepancy is multiplied by the square of the principal scale before the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point point_mul point_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive_congr positive_multiply)
open SpreadPairingCaps (fraction_positive)
open SpreadGramError (unitFraction real_fraction sub_congr normalized)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawCost (b a : PTm n) := qmul (naturalPoint b) (qmul (naturalPoint b) a)

private theorem unscale (b a x z : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let f := unitFraction b
    Γ ⊢[PRAAx] qmul f (qmul f (qsub (rawCost b a) (qmul x z))) ≐
      qsub a (qmul (qmul f x) (qmul f z)) := by
  dsimp only [rawCost,unitFraction,naturalPoint]
  ipra_gauss_eq with [hb]

theorem small_fraction (b a x : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (c : Γ ⊢[PRAAx] small (rawCost b a) x) :
    Γ ⊢[PRAAx] small a (qmul (unitFraction b) x) := by
  have h := fraction_positive b hb
  have t := (point_mul (unitFraction b) x (Γ := Γ)).eqTrans
    (qmul_congr (real_fraction b hb) (.eqRefl _))
  exact positive_congr ((unscale b a x (point x) hb).eqTrans
    (sub_congr (.eqRefl _) (qmul_congr (.eqRefl _) t.eqSymm)))
    (positive_multiply _ _ h (positive_multiply _ _ h c))

theorem raw_error (b a x y z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] z ≐ normalized b b x y)
    (c : Γ ⊢[PRAAx] small (rawCost b a) (qsub (qmul (naturalPoint b) y) x)) :
    Γ ⊢[PRAAx] small a z :=
  positive_congr (sub_congr (.eqRefl _) (qmul_congr e (point_congr e)).eqSymm)
    (small_fraction b a _ hb c)

#print axioms small_fraction
#print axioms raw_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
