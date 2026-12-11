import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaExcludedMask
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaExcludedMassDyadic

/-! Match the report cutoff at a geometric sequence of actual detector
widths to the exact reciprocal annuli. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthAnnulus

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open TwistChoiceSelection (markedBody markedCount parameters)
open TwistThetaExcludedMask (acceptsUpTo annulus_dominated)
open TwistThetaExcludedMassDyadic (cutoff start shellMass shell_le_of_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def widthAt (W j : PTm n) : PTm n := W*pw two j

def primeCutoff (q k W : PTm n) : PTm n := pw q (pred (two*k))*pw W (two*k)

ipra_subst widthAt
ipra_subst primeCutoff

/-- Increasing the width by a factor (2^j) multiplies the original
detector cutoff by (2^{2 k j}). -/
theorem cutoff_at_width (q k W j : PTm n) :
    Γ ⊢[PRAAx] cutoff (primeCutoff q k W) (two*k) j ≐ primeCutoff q k (widthAt W j) := by
  unfold cutoff primeCutoff widthAt
  have exponent : Γ ⊢[PRAAx] pw (pw two j) (two*k) ≐ pw two (two*k*j) :=
    (pw_pow two j (two*k)).eqTrans (congrAp2 powF (mul_comm j (two*k)) (.eqRefl two))
  have spread := (pw_mul_bases (Γ := Γ) W (pw two j) (two*k)).eqTrans
    (congrMul (.eqRefl _) exponent)
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) spread.eqSymm)

/-- The actual upper-width marked detector count pays this annulus
if its unmarked candidates pass the same fixed table test. -/
theorem shell_of_width (test detector : PTm 2) (q a k W C j x y : PTm n)
    (hW : Γ ⊢[PRAAx] le one W)
    (paid :
      let V := widthAt W (succ j)
      let D := primeCutoff q k V
      Γ ⊢[PRAAx] le (V*markedCount detector D (parameters q a y)) (C*D))
    (passes : Γ ⊢[PRAAx] acceptsUpTo test detector (primeCutoff q k (widthAt W (succ j)))
      (parameters q a x) (parameters q a y)) :
    Γ ⊢[PRAAx] rationalLE (shellMass (markedBody test) (primeCutoff q k W) (two*k) j (parameters q a x))
      (fraction (C*pw two (two*k)) (pw two (succ j))) := by
  let B := primeCutoff q k W
  let e := two*k
  let Y := parameters q a y
  let L := start B e j
  let U := start B e (succ j)
  let M := monus U L
  let D := primeCutoff q k (widthAt W (succ j))
  let P := markedCount detector (cutoff B e (succ j)) Y
  have lowerWidth : Γ ⊢[PRAAx] le (pw two (succ j)) (widthAt W (succ j)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hW)
  have grows : Γ ⊢[PRAAx] le (widthAt W j) (widthAt W (succ j)) :=
    mul_le_mul_left W (pw_le_pw_exp Common.one_le_two (le_succ_self j))
  have increasing : Γ ⊢[PRAAx] le L U :=
    le_congr (congrSucc (cutoff_at_width q k W j)).eqSymm (congrSucc (cutoff_at_width q k W (succ j))).eqSymm
      (Order.succ_le_succ (mul_le_mul_left _ (pw_le_pw e grows)))
  have endAt : Γ ⊢[PRAAx] L+M ≐ succ D :=
    (eq_add_of_le increasing).eqSymm.eqTrans (congrSucc (cutoff_at_width q k W (succ j)))
  have contents : Γ ⊢[PRAAx] le (L+M) (succ D) :=
    le_congr endAt.eqSymm (.eqRefl _) (le_refl _)
  have markedRead : Γ ⊢[PRAAx] P ≐ markedCount detector D Y :=
    congrAp2 (sumF (markedBody detector)) (congrSucc (cutoff_at_width q k W (succ j))) (.eqRefl _)
  have funded : Γ ⊢[PRAAx] le (pw two (succ j)*P) (C*cutoff B e (succ j)) :=
    le_trans (mul_le_mul_right P lowerWidth)
      (le_congr (congrMul (.eqRefl _) markedRead).eqSymm
        (congrMul (.eqRefl C) (cutoff_at_width q k W (succ j))).eqSymm paid)
  exact shell_le_of_count (markedBody test) detector B e j C (parameters q a x) Y funded
    (annulus_dominated test detector L M D q a x y contents passes)

#print axioms cutoff_at_width
#print axioms shell_of_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWidthAnnulus
