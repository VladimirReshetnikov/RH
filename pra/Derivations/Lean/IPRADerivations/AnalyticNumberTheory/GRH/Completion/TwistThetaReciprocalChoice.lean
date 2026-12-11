import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaExcludedMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection

/-! Select a passing test on an exact scalar reciprocal mass gap. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalChoice

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BoundedReflection (exB ex_cases ex_none)
open GaussianEuclideanDistanceName (subst_fraction)
open GaussianRationalSyntheticBounds (natCode_congr subst_natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (subst_multiply)
open RationalFiniteSum (sum)
open TwistChoiceSelection (candidateBit candidateBody candidate_partition chosen chosen_of_hit markedBody unmarkedBody)
open TwistThetaExcludedMass (reciprocalBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact rational mass includes slots zero through the inclusive cutoff. -/
def reciprocalMass (marks : PTm 2) (D x : PTm n) : PTm n :=
  sum (reciprocalBody marks) (succ D) x

private theorem reciprocal_congr (f g : PTm 2) (i x : PTm n)
    (equal : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 g i x) :
    Γ ⊢[PRAAx] inst2 (reciprocalBody f) i x ≐ inst2 (reciprocalBody g) i x := by
  simp only [inst2, reciprocalBody, subst_multiply, subst_natCode, subst_fraction, Syn.subst_var,
    Matrix.cons_val_zero, PTm.subst_succ, PTm.subst_zero, one]
  exact RationalAlgebra.multiply_congr (natCode_congr equal) (.eqRefl _)

/-- A strict reciprocal mass gap finds the first candidate that passes the
same fixed test used to define the excluded mass. -/
theorem choose_of_reciprocal_gap (test : PTm 2) (D x : PTm n)
    (gap : Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody D x)
      (reciprocalMass (markedBody test) D x))) :
    let d := chosen test D x
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d x ≐ one) ⋏ (inst2 test d x ≐ zero) := by
  let mask := unmarkedBody test
  have hit : Γ ⊢[PRAAx] exB mask (succ D) x ≐ one := by
    ipra_cases (ex_cases (Γ := Γ) mask (succ D) x) as [empty, found] with [gap]
    · have same : (exB mask (succ D) x ≐ zero) :: Γ ⊢[PRAAx]
          reciprocalMass candidateBody D x ≐ reciprocalMass (markedBody test) D x := by
        unfold reciprocalMass
        ipra_qsum_congr [hi] with [empty] using [BoundedReflection.exB, BoundedReflection.nB,
          BoundedReflection.allB, BoundedReflection.sgB]
        let d : PTm (n+1) := var 0
        let x' := Syn.shift x
        have absent := ex_none mask empty hi
        have clear := (candidate_partition test d x').eqSymm.eqTrans
          ((congrAdd (.eqRefl _) absent).eqTrans (add_zero _))
        exact GaussianRationalLinearProduct.rational_eq_of_code (reciprocal_congr candidateBody (markedBody test) d x' clear)
      exact .botE _ (gap.impE (rationalLE_congr (.eqRefl _) same (reflexive _)))
    · exact found
  exact chosen_of_hit test D x hit

/-- A common rational cap can be compared separately to the exact
candidate mass and to the reciprocal mass excluded by the fixed test. -/
theorem choose_of_reciprocal_budget (test : PTm 2) (D x cap : PTm n)
    (supply : Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody D x) cap))
    (budget : Γ ⊢[PRAAx] rationalLE (reciprocalMass (markedBody test) D x) cap) :
    let d := chosen test D x
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d x ≐ one) ⋏ (inst2 test d x ≐ zero) := by
  apply choose_of_reciprocal_gap
  ipra_enter [noGap] with [supply, budget]
  exact supply.impE (transitive noGap budget)

#print axioms choose_of_reciprocal_gap
#print axioms choose_of_reciprocal_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalChoice
