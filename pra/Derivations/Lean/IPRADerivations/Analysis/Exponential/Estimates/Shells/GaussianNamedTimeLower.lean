import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianRationalDyadicDecay

/-! # Lower bounds for exponential samples at varying nonnegative times

Read a nonnegative real name at the time precision requested by the
exponential series. If its observations are at least J and the input
radius is at least J, the positive Taylor sample is at least 2^J.
The time program may return a different rational at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTime

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNaturalExponentialDyadicBound (natural_scalar_partial_lower)
open GaussianPositiveExponentialOrder (argument_and_cutoff_monotone)
open GaussianPositiveRationalExponentialDecay (degree_in_cutoff)
open GaussianPositiveRealArithmetic (positive positive_natural)
open GaussianRadiusExponentialName (sample index inputPrecision query)
open GaussianRationalLowerBounds (lower lower_congr name_lower)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRealMaximum (lower_of_real)
open RationalArgmin (rationalLE transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def above (z J : PTm n) : Fm PTm n :=
  positive z ⋏ rationalLE (fstT (naturalPoint J)) (fstT z)

def floorBound (f : PR 2) (x J : PTm n) : Fm PTm n :=
  .all (above (ap2 f (var 0) (Syn.shift x)) (Syn.shift J))

def input (f : PR 2) (U x J : PTm n) : Fm PTm n :=
  GaussianRadiusExponentialName.input f (U+U) x ⋏ (le J U ⋏ floorBound f x J)

ipra_subst above
ipra_subst floorBound [Syn.subst_shift,Syn.shift_subst]
ipra_subst input

theorem above_at (f : PR 2) (x J p : PTm n) (h : Γ ⊢[PRAAx] floorBound f x J) :
    Γ ⊢[PRAAx] above (ap2 f p x) J := by
  ipra_elim h at p using [floorBound,subst_above]

theorem scalar_lower (z J K : PTm n) (hz : Γ ⊢[PRAAx] above z J)
    (hk : Γ ⊢[PRAAx] le J K) : Γ ⊢[PRAAx] lower (scalarSum z K) (unit J) one :=
  lower_of_real _ _ _ (le_refl _) (transitive (natural_scalar_partial_lower J)
    (argument_and_cutoff_monotone (naturalPoint J) z J K (positive_natural J)
      hz.andE₁ hz.andE₂ hk))

theorem sample_lower (f : PR 2) (U x J p : PTm n) (h : Γ ⊢[PRAAx] input f U x J) :
    Γ ⊢[PRAAx] lower (sample f (U+U) p x) (unit J) one :=
  lower_congr (GaussianRadiusExponentialName.sample_at f (U+U) p x).eqSymm
    (.eqRefl _) (.eqRefl _) (scalar_lower (query f (U+U) p x) J (index (U+U) p)
      (above_at f x J (inputPrecision (U+U) p) h.andE₂.andE₂)
      (le_trans h.andE₂.andE₁ (degree_in_cutoff U U p)))

def positiveF (f : PR 2) := GaussianRadiusExponentialName.nameF f
def positiveData (U x : PTm n) := GaussianRadiusExponentialName.data (U+U) x
ipra_subst positiveData

theorem apart (f : PR 2) (U x J : PTm n) (h : Γ ⊢[PRAAx] input f U x J) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart (positiveF f) zero (positiveData U x) :=
  GaussianNameReciprocal.lower_congr (.eqRefl _) (pw_zero two).eqSymm
    (name_lower _ _ _ (unit_positive J) (le_refl one)
      (sample_lower f U x J (GaussianNameReciprocal.anchor zero) h))

#print axioms above_at
#print axioms scalar_lower
#print axioms sample_lower
#print axioms apart

end LeanProofs.IPRA.Analysis.GaussianNamedTime
