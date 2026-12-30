import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianScaledEnergy
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianEnergyBox
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianEnergyOrder
import IPRADerivations.Analysis.Names.Order.GaussianInitialObservationOrder

/-! # A single rational test for a scaled energy lower bound

Noncontainment at any one common precision supplies the required
lower bound at the first observation of the scaled energy. A unit
of slack then pays the full error of that observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedEnergy

open_ipra

open GaussianBoundedConstantProductName (clock)
open GaussianConstantName (constantF)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalNaturalScale (naturalPoint)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem initial_lower (f : PR 2) (t : PTm 2) (D N x k A B J : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le (two*(two*B)) A)
    (hc : Γ ⊢[PRAAx] le ((two*B)*(two*B)*(D*J)) (A*A))
    (h : Γ ⊢[PRAAx] regularRows f t N x) (out : Γ ⊢[PRAAx] neg (inside f t N x k A B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J))
      (fstT (ap2 (scaledF f t) zero (scaledData D N x))) := by
  have low := outside_lower f t N x k (clock zero one) A B (D*J) hb ha hc h out
  exact rationalLE_congr (.eqRefl _) (congrFst (scaled_at f t zero D N x)).eqSymm
    (GaussianEnergyOrder.divided_lower J D _ hd (sample_positive _ _ _ _ _) low)

theorem order_of_outside (f : PR 2) (t : PTm 2) (D N x k A B J : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le (two*(two*B)) A)
    (hc : Γ ⊢[PRAAx] le ((two*B)*(two*B)*(D*succ J)) (A*A))
    (h : Γ ⊢[PRAAx] regularRows f t N x) (out : Γ ⊢[PRAAx] neg (inside f t N x k A B)) :
    Γ ⊢[PRAAx] realOrder constantF (scaledF f t) (naturalPoint J) (scaledData D N x) :=
  GaussianNaturalSampleLower.order_of_initial _ _ _ (scaled_regular f t D N x hd h)
    (initial_lower f t D N x k A B _ hd hb ha hc h out)

#print axioms initial_lower
#print axioms order_of_outside

end LeanProofs.IPRA.Analysis.GaussianNamedEnergy
