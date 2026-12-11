import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDyadicChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthAnnulus

/-! Compose the actual fixed-test annuli of the varying-width detector.
The only local acceptance premise refers to the same fixed test at every
width, while using that width's actual selector data. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthChoice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalLE)
open TwistChoiceCount (meanConst)
open TwistChoiceSelection (candidateBit candidateBody chosen markedBody parameters)
open TwistThetaDyadicChoice (paidCap integerCap choose_of_integer_supply)
open TwistThetaExcludedMask (acceptsUpTo subst_acceptsUpTo)
open TwistThetaExcludedMassDyadic (cutoff paidShells subst_shellMass)
open TwistThetaPrimitiveCatalogueEntries (subst_catalogueDataAtTime)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData marked_count_paid)
open TwistThetaReciprocalChoice (reciprocalMass)
open TwistThetaWidthAnnulus (primeCutoff subst_primeCutoff widthAt subst_widthAt shell_of_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tailCost (q k : PTm n) : PTm n := two*q*meanConst k*pw two (two*k)

ipra_subst tailCost [meanConst]
ipra_subst selectorData [subst_catalogueDataAtTime, GeneratedExponentTables.subst_count]
ipra_subst parameters

/-- At each upper width, a candidate left unmarked by the actual
score selector must pass the one unchanged test. -/
def acceptsOnWidths (test : PTm 2) (q a k W H x s p z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶
    let V := widthAt (Syn.shift W) (succ (var 0))
    acceptsUpTo test selector (primeCutoff (Syn.shift q) (Syn.shift k) V)
      (parameters (Syn.shift q) (Syn.shift a) (Syn.shift x))
      (parameters (Syn.shift q) (Syn.shift a) (selectorData (Syn.shift q) (Syn.shift k) V
        (Syn.shift s) (Syn.shift p) (Syn.shift z))))

ipra_subst acceptsOnWidths [Syn.subst_shift, Syn.shift_subst]

/-- The checked literal score budget at each width pays all the annuli
of the single fixed exclusion set. -/
theorem paid_shells (test : PTm 2) (q a k W H x s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (passes : Γ ⊢[PRAAx] acceptsOnWidths test q a k W H x s p z) :
    Γ ⊢[PRAAx] paidShells (markedBody test) (primeCutoff q k W) (two*k) (tailCost q k) H
      (parameters q a x) := by
  unfold paidShells
  ipra_enter [hj] with [hq, hW, hk, passes] using
    [subst_acceptsOnWidths, subst_primeCutoff, subst_tailCost, subst_parameters]
  let j : PTm (n+1) := var 0
  let q' := Syn.shift q
  let a' := Syn.shift a
  let k' := Syn.shift k
  let W' := Syn.shift W
  let x' := Syn.shift x
  let s' := Syn.shift s
  let p' := Syn.shift p
  let z' := Syn.shift z
  let V := widthAt W' (succ j)
  let Y := selectorData q' k' V s' p' z'
  have hV := Common.one_le_mul W' (pw two (succ j)) hW (pw_one_le Common.one_le_two _)
  have count := marked_count_paid q' a' k' V s' p' z' (Syn.shift pᵣ) hq hV hk
  ipra_specialize passes at j as pass with [hj] using
    [acceptsOnWidths, subst_widthAt, subst_primeCutoff, subst_acceptsUpTo, subst_parameters,
      subst_selectorData, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact shell_of_width test selector q' a' k' W' (two*q'*meanConst k') j x' Y hW count pass

/-- The actual detector count, one fixed test acceptance implication
at each width, and reciprocal prime supply select a passing prime. -/
theorem choose_of_reciprocal_supply (test : PTm 2) (q a k W H x s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (passes : Γ ⊢[PRAAx] acceptsOnWidths test q a k W H x s p z)
    (supply :
      let B := primeCutoff q k W
      let X := parameters q a x
      Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody (cutoff B (two*k) H) X)
        (fraction (integerCap (paidCap test B (two*k) (tailCost q k) X)) one))) :
    let D := cutoff (primeCutoff q k W) (two*k) H
    let X := parameters q a x
    let d := chosen test D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ (inst2 test d X ≐ zero) :=
  choose_of_integer_supply test (primeCutoff q k W) (two*k) (tailCost q k) H (parameters q a x)
    (paid_shells test q a k W H x s p z pᵣ hq hW hk passes) supply

#print axioms paid_shells
#print axioms choose_of_reciprocal_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthChoice
