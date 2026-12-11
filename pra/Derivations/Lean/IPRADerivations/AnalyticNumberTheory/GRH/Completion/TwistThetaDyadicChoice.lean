import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaExcludedMassDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalChoice

/-! Convert a paid sequence of dyadic annuli into a first successful
fixed table test at the final cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDyadicChoice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (add)
open RationalSupMetric (numeratorOf denominatorOf)
open TwistChoiceSelection (candidateBit candidateBody chosen markedBody)
open TwistThetaExcludedMassDyadic (cutoff mass paidShells prefix_le)
open TwistThetaReciprocalChoice (reciprocalMass choose_of_reciprocal_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The initial finite reciprocal mass is computed directly. The
tail of the excluded set adds at most the paid geometric cost C. -/
def paidCap (test : PTm 2) (B e C x : PTm n) : PTm n :=
  add (mass (markedBody test) B e zero x) (fraction C one)

/-- An integer upper bound can be read directly from a rational
code, using positivity of the code's denominator. -/
def integerCap (r : PTm n) : PTm n := (numeratorOf r).pos

theorem le_integer_cap (r : PTm n) :
    Γ ⊢[PRAAx] rationalLE r (fraction (integerCap r) one) := by
  let z := numeratorOf r
  let D := denominatorOf r
  have hD : Γ ⊢[PRAAx] le one D := RationalArgmin.denominator_positive r
  apply RationalArithmetic.order_of_representations _ _ z (ZT.ofNat z.pos) D one
    (RationalRepresentations.represents_self r) (fraction_represents _ _ (le_refl one)) hD (le_refl one)
  apply zle_of_toZ (z.pos * monus D one + z.neg)
  have delta := natEq (eq_add_of_le hD)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_simps
  linear_combination -𝔞 z.pos * delta

/-- Exact reciprocal supply exceeding the computed cap yields the
first candidate that passes the original fixed test. -/
theorem choose_of_paid_shells (test : PTm 2) (B e C H x : PTm n)
    (shells : Γ ⊢[PRAAx] paidShells (markedBody test) B e C H x)
    (supply : Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody (cutoff B e H) x) (paidCap test B e C x))) :
    let D := cutoff B e H
    let d := chosen test D x
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d x ≐ one) ⋏ (inst2 test d x ≐ zero) :=
  choose_of_reciprocal_budget test (cutoff B e H) x (paidCap test B e C x) supply
    (prefix_le (markedBody test) B e C H x shells)

/-- Integer reciprocal supply can use the same finite schedule. -/
theorem choose_of_integer_supply (test : PTm 2) (B e C H x : PTm n)
    (shells : Γ ⊢[PRAAx] paidShells (markedBody test) B e C H x)
    (supply : Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody (cutoff B e H) x)
      (fraction (integerCap (paidCap test B e C x)) one))) :
    let D := cutoff B e H
    let d := chosen test D x
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d x ≐ one) ⋏ (inst2 test d x ≐ zero) := by
  apply choose_of_paid_shells test B e C H x shells
  ipra_enter [tooSmall] with [supply]
  exact supply.impE (transitive tooSmall (le_integer_cap _))

#print axioms choose_of_paid_shells
#print axioms choose_of_integer_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDyadicChoice
