import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedPoint

/-! # Specializing a quadratic algebra at a Gaussian rational

For an approximate root of X² + d the multiplicative error is the
square error times the product of the two linear coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSpecialization

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (bounded_product_one)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def specialize (w a b : PTm n) := qadd a (qmul w b)
def normFactor (d : PTm n) := qnegative (embed (fraction d one))

def product (d w ac ae bc be : PTm n) :=
  specialize w (qadd ac (qmul (normFactor d) be)) (qadd ae bc)

theorem specialize_add (w a b c e : PTm n) :
    Γ ⊢[PRAAx] specialize w (qadd a c) (qadd b e) ≐ qadd (specialize w a b) (specialize w c e) := by
  unfold specialize
  ipra_gauss_eq

private theorem product_defect (d w a b c e : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (specialize w a b) (specialize w c e))
      (product d w (qmul a c) (qmul a e) (qmul b c) (qmul b e)) ≐
      qmul (qmul b e) (qsub (qmul w w) (normFactor d)) := by
  unfold product specialize
  ipra_gauss_eq

theorem product_distance (d w a b c e A C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] bounded b A one) (he : Γ ⊢[PRAAx] bounded e C one)
    (square : Γ ⊢[PRAAx] distanceBounded (qmul w w) (normFactor d) one D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (specialize w a b) (specialize w c e))
      (product d w (qmul a c) (qmul a e) (qmul b c) (qmul b e)) ((A*C)*one) D := by
  have err := GaussianRationalReciprocal.bounded_product_one_left hD (bounded_product_one hb he) square
  exact GaussianRationalReciprocal.bound_congr (product_defect d w a b c e).eqSymm
    (.eqRefl _) (.eqRefl _) err

#print axioms specialize_add
#print axioms product_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSpecialization
