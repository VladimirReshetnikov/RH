import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSupplyCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthHeadChoice
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! Schedule the detector from an Euler reciprocal cutoff. The supply
statement and the shell count are fixed before choosing the test data. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEulerSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalSyntheticBounds (natCode_congr subst_natCode)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (subst_multiply)
open TwistChoiceSelection (candidateBit candidateBody candidate_body_at chosen parameters)
open TwistThetaExcludedMass (reciprocalBody)
open TwistThetaExcludedMassDyadic (cutoff)
open TwistThetaReciprocalChoice (reciprocalMass)
open TwistThetaSupplyCutoff (power_le_cutoff supply_at_detector_cutoff)
open TwistThetaWidthAnnulus (primeCutoff widthAt cutoff_at_width)
open TwistThetaWidthChoice (acceptsOnWidths tailCost)
open TwistThetaWidthHeadChoice (choose_of_length_supply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem candidate_row_data (i q a x y : PTm n) :
    Γ ⊢[PRAAx] inst2 candidateBody i (parameters q a x) ≐ inst2 candidateBody i (parameters q a y) := by
  rw [candidate_body_at, candidate_body_at]
  let X := parameters q a x
  let Y := parameters q a y
  have qRead := (fst_pair (Γ := Γ) q (pairT a x)).eqTrans (fst_pair q (pairT a y)).eqSymm
  have aRead (u : PTm n) : Γ ⊢[PRAAx] fstT (sndT (parameters q a u)) ≐ a :=
    (congrFst (snd_pair q (pairT a u))).eqTrans (fst_pair a u)
  have gcdRead : Γ ⊢[PRAAx] gcd (fstT X) i ≐ gcd (fstT Y) i := by
    simpa only [inst2, gcd, subst_ex2, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrInst2 (gcd (var 0) (var 1)) qRead (.eqRefl i)
  change Γ ⊢[PRAAx] candidateBit i X ≐ candidateBit i Y
  unfold candidateBit
  exact congrMul (.eqRefl _) (congrMul
    (Common.congrEqb (congrAp2 remF (.eqRefl i) qRead) ((aRead x).eqTrans (aRead y).eqSymm))
    (congrMul (.eqRefl _) (Common.congrEqb gcdRead (.eqRefl one))))

/-- The candidate reciprocal sum is independent of the attached test data. -/
theorem reciprocal_candidate_data (D q a x y : PTm n) :
    Γ ⊢[PRAAx] reciprocalMass candidateBody D (parameters q a x) ≐
      reciprocalMass candidateBody D (parameters q a y) := by
  unfold reciprocalMass
  ipra_qsum_congr [_hi] using [subst_pairT]
  let i : PTm (n+1) := var 0
  let q' := Syn.shift q
  let a' := Syn.shift a
  let x' := Syn.shift x
  let y' := Syn.shift y
  let Δ := lt (var 0) (succ (Syn.shift D)) :: Γ.map Fm.shift
  have same : Δ ⊢[PRAAx] inst2 (reciprocalBody candidateBody) i (parameters q' a' x') ≐
      inst2 (reciprocalBody candidateBody) i (parameters q' a' y') := by
    simp only [inst2, reciprocalBody, subst_multiply, subst_natCode, subst_fraction, Syn.subst_var,
      Matrix.cons_val_zero, PTm.subst_succ, PTm.subst_zero, one]
    exact RationalAlgebra.multiply_congr (natCode_congr (candidate_row_data i q' a' x' y')) (.eqRefl _)
  exact GaussianRationalLinearProduct.rational_eq_of_code same

/-- The shell count is the least dyadic exponent that covers the Euler cutoff. -/
def shellCount (Z : PTm n) : PTm n := binaryLength Z

def finalWidth (W Z : PTm n) : PTm n := widthAt W (shellCount Z)

def finalCutoff (q k W Z : PTm n) : PTm n := cutoff (primeCutoff q k W) (two*k) (shellCount Z)

/-- The last annulus ends at the actual cutoff of the largest width. -/
theorem final_cutoff_read (q k W Z : PTm n) :
    Γ ⊢[PRAAx] finalCutoff q k W Z ≐ primeCutoff q k (finalWidth W Z) :=
  cutoff_at_width q k W (shellCount Z)

theorem euler_cutoff_le_final (q k W Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le Z (finalCutoff q k W Z) :=
  le_trans (binary_length_correct Z).andE₁ (power_le_cutoff q k W (shellCount Z) hq hk hW)

/-- Strict reciprocal supply at the promised cutoff is phrased in the
fixed candidate class and compared to the test-independent head and tail cap. -/
def eulerSupply (q a k W Z : PTm n) : Fm PTm n :=
  neg (rationalLE (reciprocalMass candidateBody Z (parameters q a zero))
    (fraction (succ (primeCutoff q k W)+tailCost q k) one))

/-- With native Euler supply at Z, only the fixed-test implication at
each computed width remains to obtain the exact passing selector. -/
theorem choose_of_euler_supply (test : PTm 2) (q a k W Z x s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (supply : Γ ⊢[PRAAx] eulerSupply q a k W Z)
    (passes : Γ ⊢[PRAAx] acceptsOnWidths test q a k W (shellCount Z) x s p z) :
    let D := finalCutoff q k W Z
    let X := parameters q a x
    let d := chosen test D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ (inst2 test d X ≐ zero) := by
  let H := shellCount Z
  let X := parameters q a x
  let cap := fraction (succ (primeCutoff q k W)+tailCost q k) one
  have data := reciprocal_candidate_data (Γ := Γ) Z q a x zero
  have smaller : Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody Z X) cap) := by
    ipra_enter [tooSmall] with [supply, data]
    exact supply.impE (rationalLE_congr data (.eqRefl _) tooSmall)
  exact choose_of_length_supply test q a k W H x s p z pᵣ hq hW hk passes
    (supply_at_detector_cutoff q k W H Z X cap hq (le_trans Common.one_le_two hk) hW
      (binary_length_correct Z).andE₁ smaller)

#print axioms reciprocal_candidate_data
#print axioms choose_of_euler_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEulerSchedule
