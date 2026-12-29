import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHornerDenominators

/-! # A common prime power for a finite table of rational polynomials

The table lists triples of degree, coefficient parameter and rank.
Compute the depth before adjoining the scale to the data. Neither
the separation bound nor the entries of the original family depend
on that extra parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)
open RationalMatrixHorner (coefficientDepth subst_coefficientDepth)
open RationalMatrixValuation (sameFamily familyTraceSeparation_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i : PTm n}

def originalMatrices (G : PTm 2) : PTm 2 := inst2 G (var 0) (sndT (var 1))

def scaledParameters (B : PTm 2) : PTm 2 :=
  let b := inst2 B (var 0) (sndT (var 1))
  pairT (fstT b) (pairT (pairT (fstT (var 1)) (fstT (sndT b))) (sndT (sndT b)))

theorem originalMatrices_at (G : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (originalMatrices G) i (pairT c x) ≐ inst2 G i x := by
  ipra_eval! [originalMatrices,subst_inst2]

theorem scaledParameters_at (B : PTm 2) (i c x : PTm n) :
    let b := inst2 B i x
    Γ ⊢[PRAAx] inst2 (scaledParameters B) i (pairT c x) ≐
      pairT (fstT b) (pairT (pairT c (fstT (sndT b))) (sndT (sndT b))) := by
  ipra_eval! [scaledParameters,subst_inst2]

private def rowDepth (F B : PTm 2) : PTm 2 :=
  let b := inst2 B (var 0) (sndT (var 1))
  coefficientDepth F (fstT (var 1)) (fstT b) (fstT (sndT b))

def tableDepth (F G B : PTm 2) (p m L x : PTm n) :=
  splitDepth G m L x + mx (rowDepth F B) L (pairT p x)

ipra_subst tableDepth [subst_splitDepth,subst_mx,subst_pairT]

theorem tableDepth.separates (c : PTm n) (h : Γ ⊢[PRAAx] le (tableDepth F G B p m L x) a) :
    Γ ⊢[PRAAx] le (splitDepth (originalMatrices G) m L (pairT c x)) a := by
  have e : Γ ⊢[PRAAx] sameFamily (originalMatrices G) G (pairT c x) x := by
    unfold sameFamily
    ipra_enter [] using [subst_pairT,subst_inst2]
    exact originalMatrices_at _ _ _ _
  unfold splitDepth
  ipra_rw [familyTraceSeparation_congr m m L e]
  exact le_trans (le_add_right _ _) h

theorem tableDepth.clears (h : Γ ⊢[PRAAx] le (tableDepth F G B p m L x) a)
    (hi : Γ ⊢[PRAAx] lt i L) :
    let b := inst2 B i x
    Γ ⊢[PRAAx] le (coefficientDepth F p (fstT b) (fstT (sndT b))) a := by
  have u := le_mx (rowDepth F B) (x := pairT p x) hi
  refine le_trans (le_congr ?_ (.eqRefl _) u) (le_trans (le_add_left _ _) h)
  ipra_eval! [rowDepth,subst_coefficientDepth,subst_inst2]

#print axioms originalMatrices_at
#print axioms scaledParameters_at
#print axioms tableDepth.separates
#print axioms tableDepth.clears

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
