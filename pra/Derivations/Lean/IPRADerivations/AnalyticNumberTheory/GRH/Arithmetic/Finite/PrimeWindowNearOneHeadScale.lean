import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelAlignedRawPrefix

/-! Choose a logarithmic-size head scale for the actual cofinal raw sum. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadScale

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelAlignedRawPrefix (cofinal_start)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open RawCharacterCofinalTail (cost)
open RawCharacterPrunedSampling (shortCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tailConstant (R : PTm n) :=
  two*(pw (num 3) (num 8)+one)*(num 3+num 3*(num 9*R+two))+num 9

private theorem cost_bound (q R : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (cost q R) (tailConstant R*(q*q)) := by
  ipra_le! with [hq] using [cost, tailConstant]

private def start (q R : PTm n) := binaryLength (two*tailConstant R)+two*binaryLength q

/-- The chosen raw tail index is linear in the bit-length of the
modulus at bounded height. -/
def headStage (q R : PTm n) := start q R+R

/-- Every index in the corresponding head is at most two to this
explicit logarithmic budget. -/
def headLogBudget (q R : PTm n) := binaryLength q+two*headStage q R

ipra_subst headLogBudget [headStage,start,tailConstant,subst_binaryLength,pw]

theorem head_guards (q R : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let t := headStage q R
    let H := shortCutoff q t
    Γ ⊢[PRAAx] le R H ⋏ le (two*cost q R) (unit t) ⋏ le H (unit (headLogBudget q R)) := by
  intro t H
  let C := two*tailConstant R
  let a := binaryLength C
  let b := binaryLength q
  have hR : Γ ⊢[PRAAx] le R H := by
    have raw := cofinal_start (start q R) q R one hq (le_refl one)
    have move : Γ ⊢[PRAAx] shortCutoff q (one*(start q R+R)) ≐ H :=
      congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl _) (one_mul (start q R+R))) (.eqRefl two))
    exact le_congr (.eqRefl _) move raw
  have hb := (binary_length_correct (Γ := Γ) q).andE₁
  have ha := (binary_length_correct (Γ := Γ) C).andE₁
  have hpw : Γ ⊢[PRAAx] unit a*(unit b*unit b) ≐ unit (a+two*b) :=
    (congrMul (.eqRefl _) ((pw_add two b b).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))).eqTrans
      (pw_add two a (two*b)).eqSymm
  have power : Γ ⊢[PRAAx] le (two*cost q R) (unit (a+two*b)) := by
    have p1 := Common.mul_le_mul ha (Common.mul_le_mul hb hb)
    ipra_le! with [cost_bound q R hq, p1, hpw] using [C, unit]
  have rawCost : Γ ⊢[PRAAx] le (two*cost q R) (unit t) := le_trans power (unit_monotone (le_add_right _ _))
  have head : Γ ⊢[PRAAx] le H (unit (headLogBudget q R)) :=
    le_congr (.eqRefl _) (pw_add two b (two*t)).eqSymm (mul_le_mul_right (unit (two*t)) hb)
  exact .andI hR (.andI rawCost head)

/-- At height one the logarithmic head budget has this explicit
affine bound in the modulus bit length. -/
theorem unit_height_log_budget (q : PTm n) :
    Γ ⊢[PRAAx] le (headLogBudget q one) (num 54+num 5*binaryLength q) := by
  let U : PTm n := pw (num 3) (num 8)+one
  let V : PTm n := num 3+num 3*(num 9*one+two)
  let D (k : ℕ) : PTm n := pw two (num k)
  have p : Γ ⊢[PRAAx] le (pw (num 3) (num 8)) (D 16) := by
    have base : Γ ⊢[PRAAx] le (num 3 : PTm n) (pw two two) := by ipra_le! with [Common.pw_two (Γ := Γ) two]
    exact le_congr (.eqRefl _) ((pw_pow two two (num 8)).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl two))) (pw_le_pw (num 8) base)
  have uBound : Γ ⊢[PRAAx] le U (D 17) := by
    have hPow : Γ ⊢[PRAAx] le one (D 16) := by ipra_pos using [D]
    have h17 : Γ ⊢[PRAAx] D 17 ≐ D 16*two := pw_succ two (num 16)
    ipra_le! with [p, hPow, h17] using [U]
  have vBound : Γ ⊢[PRAAx] le V (D 6) := by
    have h6 : Γ ⊢[PRAAx] D 6 ≐ num 64 := pw_numeral 2 6
    ipra_le! with [h6] using [V]
  have double : Γ ⊢[PRAAx] le (two*(two*U*V)) (D 25) := by
    have e : Γ ⊢[PRAAx] D 17*D 6*num 4 ≐ D 25 :=
      (congrMul (pw_add two (num 17) (num 6)).eqSymm (pw_numeral 2 2).eqSymm).eqTrans
        ((pw_add two _ two).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
    ipra_le! with [Common.mul_le_mul uBound vBound, e]
  have all : Γ ⊢[PRAAx] le (two*tailConstant one) (D 26) := by
    have h5 : Γ ⊢[PRAAx] D 5 ≐ num 32 := pw_numeral 2 5
    have hm : Γ ⊢[PRAAx] le (D 5) (D 25) := unit_monotone (by ipra_le!)
    have h26 : Γ ⊢[PRAAx] D 26 ≐ D 25*two := pw_succ two (num 25)
    ipra_le! with [double, h5, hm, h26] using [tailConstant, U, V]
  have bits : Γ ⊢[PRAAx] le (binaryLength (two*tailConstant one)) (num 26) := by
    refine .orE (lt_or_le (num 26) (binaryLength (two*tailConstant one))) ?_ Prf.hyp0
    exact .botE _ ((GaussianRootSchedule.binary_length_minimal _ _ Prf.hyp0).impE all.wk)
  ipra_le! with [bits] using [headLogBudget, headStage, start]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadScale
