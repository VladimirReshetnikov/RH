import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMomentBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareReciprocalMajorant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistNonsquareReciprocalMajorant

/-! Sum the actual square-box and nonsquare rectangular row comparisons
with the same positive rational time factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMomentFromRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalAxisMajorant (rows sum_bound)
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open TwistSquarePairIndex (pairSize)
open TwistSquarePairBox (boxSize)
open TwistSquarePairReindex (boxRows square_reindex_sum)
open TwistThetaMaskedPairs (timedRows nonsquareRows)
open TwistThetaTimedMoment (timedMoment)
open TwistThetaMomentBudget (squareCost nonsquareCost totalCost timed_moment_bound)
open TwistSquareReciprocalMajorant renaming clock → squareClock,
  majorantRows → squareMajorantRows, boxParam → squareParam,
  positive_majorant_bound_at_clock → square_budget
open TwistNonsquareReciprocalSample renaming clock → nonsquareClock
open TwistNonsquareReciprocalMajorant renaming
  majorantRows → nonsquareMajorantRows, majorantData → nonsquareParam,
  positive_majorant_bound_at_clock → nonsquare_budget

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_sum_bound (g : PTm 2) (nRows x A M H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] bounded (sum g nRows x) A one) :
    Γ ⊢[PRAAx] bounded (sum (multiplyBody g) nRows (pairT (radiusPoint M H) x)) (M*A) H :=
  bound_congr (sum_multiply g (radiusPoint M H) nRows x).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_right hH (radius_bounded M H hH) h)

/-- The row comparisons at the computed reciprocal precision give the
finite second-moment bound with the original constant and cutoff. -/
theorem from_rows (f : PTm 2) (N T U V x k p M H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hk : Γ ⊢[PRAAx] le two k) (hH : Γ ⊢[PRAAx] le one H)
    (square : Γ ⊢[PRAAx] rows (boxRows (timedRows f)) (multiplyBody squareMajorantRows) (boxSize N)
      (pairT N (pairT N (pairT (radiusPoint U V) (pairT (T*T) x))))
      (pairT (radiusPoint (M*(T*T)) H) (squareParam (squareClock k N p) k N)))
    (nonsquare : Γ ⊢[PRAAx] rows (nonsquareRows (timedRows f)) (multiplyBody nonsquareMajorantRows) (pairSize N)
      (pairT N (pairT N (pairT (radiusPoint U V) (pairT (T*T) x))))
      (pairT (radiusPoint (M*(two*succ (two*k)*(T*T))) H) (nonsquareParam (nonsquareClock k N p) k N))) :
    Γ ⊢[PRAAx] bounded (timedMoment f N (T*T) U V x) (T*T*M*totalCost k) H := by
  let d := pairT N (pairT (radiusPoint U V) (pairT (T*T) x))
  let A := two+two*k
  let Z := succ (two*k)
  let CS := num 8*A*A*A+one
  let CN := (two*(one+two*k))*(two*(one+two*k))+one
  have sqScale := scaled_sum_bound squareMajorantRows (boxSize N) (squareParam (squareClock k N p) k N)
    CS (M*(T*T)) H hH (square_budget k N p hk hN)
  have nsScale := scaled_sum_bound nonsquareMajorantRows (pairSize N) (nonsquareParam (nonsquareClock k N p) k N)
    CN (M*(two*Z*(T*T))) H hH (nonsquare_budget k N p (le_trans Common.one_le_two hk) hN)
  have sqBound := sum_bound _ _ _ _ _ _ _ hH square sqScale
  have nsBound := sum_bound _ _ _ _ _ _ _ hH nonsquare nsScale
  have sCost : Γ ⊢[PRAAx] M*(T*T)*CS ≐ T*T*M*squareCost k := by
    unfold squareCost
    dsimp only [CS, A]
    ipra_rw [pw_succ (two+two*k) two, Common.pw_two (two+two*k)]
    ipra_ring
  have nCost : Γ ⊢[PRAAx] M*(two*Z*(T*T))*CN ≐ T*T*M*nonsquareCost k := by
    unfold nonsquareCost
    dsimp only [CN, Z]
    ipra_rw [Common.pw_two (succ (two*k))]
    ipra_ring
  exact timed_moment_bound f N T U V x k M H hN hH
    (bound_congr (square_reindex_sum (timedRows f) N d hN).eqSymm sCost (.eqRefl _) sqBound)
    (bound_congr (.eqRefl _) nCost (.eqRefl _) nsBound)

#print axioms from_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMomentFromRows
