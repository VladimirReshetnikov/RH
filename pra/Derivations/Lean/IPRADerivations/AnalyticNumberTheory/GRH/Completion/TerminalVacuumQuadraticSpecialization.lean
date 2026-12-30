import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianQuadraticSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussSquare

/-! Apply the quadratic specialization bound to the native Gauss sum. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSpecialization

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open TerminalVacuumQuadraticGaussSquare (signed_square_paid squareClock)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The quadratic-basis multiplication agrees with the product of
literal complex observations at every sufficiently late phase clock. -/
theorem observed_product (d p a b c e A C D : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] bounded b A one) (he : Γ ⊢[PRAAx] bounded e C one)
    (late : Γ ⊢[PRAAx] le (squareClock d D) p) :
    let w := gaussSum d p
    Γ ⊢[PRAAx] distanceBounded (qmul (specialize w a b) (specialize w c e))
      (product d w (qmul a c) (qmul a e) (qmul b c) (qmul b e)) (A*C) D := by
  intro w
  exact distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (product_distance d w a b c e A C D hD hb he (signed_square_paid d p D hd class7 hD late))

#print axioms observed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSpecialization
