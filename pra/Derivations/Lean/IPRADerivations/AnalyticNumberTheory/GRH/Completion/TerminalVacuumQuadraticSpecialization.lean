import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussSquare

/-! Specialization in the native Gauss basis respects addition
exactly and multiplication with the signed square error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSpecialization

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open RationalGaussianEmbedding (embed)
open TerminalVacuumQuadraticGaussSquare (signed_square_paid squareClock)
open TwistThetaOrdinaryGaussRows (gaussSum)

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

#print axioms specialize_add
#print axioms observed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSpecialization
