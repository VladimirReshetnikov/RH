import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedShellObservation
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedShellInput

/-! # A reciprocal for a translated Gaussian shell series

The integer sign table is arbitrary. The program selects one finite
binary word from the observations of the unweighted amplitudes and
uses it for the whole series. The proof only needs the arithmetic
conditions on shell sizes, denominators and times. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedShell

open_ipra

open GaussianBinaryAverage (diagonal_peak inverse_at_anchor)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianShellDecay (decayF)
open GaussianNameReciprocal (anchor nameData)
open GaussianNameRingLaws (oneF)
open GaussianRationalSyntheticDivision (qone)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem observation_lower (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT (ap2 (nameF B len A f t) (anchor one) (data x))) :=
  rationalLE_congr (.eqRefl _) (congrFst (exact_anchor B len A f t x).eqSymm)
    (diagonal_peak _ _ _ _)

theorem regular (B : PTm 3) (len a b : PTm 2) (x N c : PTm n)
    (h : Γ ⊢[PRAAx] input len a b x N c) :
    Γ ⊢[PRAAx] pointCN (nameF B len one decayF (GaussianShellDecay.data a b)) (data x) :=
  GaussianFixedTranslation.regular (series B len one decayF (GaussianShellDecay.data a b)) _ _
    (GaussianShellSeries.regular _ _ _ _ (regular_shells B len a b x N c h)
      (geometric B len a b x N c h))

def invertible (f : PR 2) (y : PTm n) : Fm PTm n :=
  let g := GaussianNameReciprocal.nameF f
  pointCN f y ⋏ (pointCN g (nameData one y) ⋏
    crossEquivalent (multiplyF f g) oneF (multiplyData f g y (nameData one y)) y)

ipra_subst invertible

theorem inverse_of_regular (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN (nameF B len A f t) (data x)) :
    Γ ⊢[PRAAx] invertible (nameF B len A f t) (data x) :=
  .andI hf (inverse_at_anchor B (flat len A f t) (size len x) x _ _ hf
    (exact_anchor B len A f t x))

theorem inverse (B : PTm 3) (len a b : PTm 2) (x N c : PTm n)
    (h : Γ ⊢[PRAAx] input len a b x N c) :
    Γ ⊢[PRAAx] invertible (nameF B len one decayF (GaussianShellDecay.data a b)) (data x) :=
  inverse_of_regular _ _ _ _ _ _ (regular B len a b x N c h)

theorem inverse_closed (B : PTm 3) (len a b : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (input len a b (var 0) (var 1) (var 2) ⟶
      invertible (nameF B len one decayF (GaussianShellDecay.data a b)) (data (var 0))) :=
  closeUniv 3 (.impI (inverse B len a b _ _ _ Prf.hyp0))

#print axioms observation_lower
#print axioms regular
#print axioms inverse_of_regular
#print axioms inverse
#print axioms inverse_closed

end LeanProofs.IPRA.Analysis.GaussianSignedShell
