import IPRADerivations.Algebra.DividedPowers.CurveSeriesTwist
import IPRADerivations.Algebra.FiniteSeries.LiftedTwistFactor

/-! # An integral twist from the polynomial test before lifting

The inverse is needed only modulo p. Use the computed coefficient
lift in the primitive residue test and in the conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open TableRing
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [UnitReduction]

theorem curve_series_lifted_twist (p k F R S X d a h z j m P e u l g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le (succ d) k)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffLift p k F R S z) (pred (pw p l)))
    (inv : Γ ⊢[PRAAx] rem (g*j) p ≐ one)
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h)
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S z two) h) ≐ coeffScale q F j h)
    (test :
      let q := pw p k
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a (coeffZero q F) z j m P (ofTable c (jetConst q F d e))) :
    Γ ⊢[PRAAx] integralTwist p k F R S d l (coeffLift p k F R S z) g
      (curveSeries p k F R S X d a h) := by
  have act := curve_series_factor p k F R S X d a h z j m P e u hp hq hF hR hP norm he balance test
  have lift := translated_factor_dilation p k F R S X d a (succ (succ m)) P hp hq hF hR hd div
  have init := jet_rescale_initial _ _ _ _ d X _ hq hF hR
    (split_series_initial p k F R S d a h hp hq hF hR)
  have eq := twist_quotient_lift p k F R S d z g (curveSeries p k F R S X d a h) j _
    hp hd hk hF hR (jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR) init inv
    (act.eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) lift.eqSymm))
  refine .andI gen ?_
  ipra_rw [eq] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp (le_trans (le_succ_self _) hk)

#print axioms curve_series_lifted_twist

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
