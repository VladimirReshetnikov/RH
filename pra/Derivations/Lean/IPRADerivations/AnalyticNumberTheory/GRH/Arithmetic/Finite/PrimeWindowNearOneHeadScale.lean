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
  let C : PTm n := pw (num 3) (num 8)+one
  let A := num 9*R+two
  have intermediate : Γ ⊢[PRAAx] le (num 3+(num 3*q)*A) ((num 3+num 3*A)*q) := by
    ipra_le 3*sl hq
  have first := mul_le_mul_left (two*(q*C)) intermediate
  have rest : Γ ⊢[PRAAx] le (num 3*(num 3*q)) (num 9*(q*q)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 9*q) hq)
  exact le_congr (.eqRefl _) (by dsimp only [A,C,tailConstant]; ipra_ring) (add_le_add₂ first rest)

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
  let C := two*tailConstant R
  let a := binaryLength C
  let b := binaryLength q
  let t := headStage q R
  let H := shortCutoff q t
  have stage0 : Γ ⊢[PRAAx] le (a+two*b) t := le_add_right _ _
  have hR : Γ ⊢[PRAAx] le R H := by
    have raw := cofinal_start (start q R) q R one hq (le_refl one)
    have move : Γ ⊢[PRAAx] shortCutoff q (one*(start q R+R)) ≐ H :=
      congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl _) (one_mul (start q R+R))) (.eqRefl two))
    exact le_congr (.eqRefl _) move raw
  have hb := (binary_length_correct (Γ := Γ) q).andE₁
  have ha := (binary_length_correct (Γ := Γ) C).andE₁
  have sq : Γ ⊢[PRAAx] le (q*q) (unit (two*b)) :=
    le_congr (.eqRefl _) ((pw_add two b b).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
      (Common.mul_le_mul hb hb)
  have power : Γ ⊢[PRAAx] le (C*(q*q)) (unit (a+two*b)) :=
    le_congr (.eqRefl _) (pw_add two a (two*b)).eqSymm (Common.mul_le_mul ha sq)
  have rawCost : Γ ⊢[PRAAx] le (two*cost q R) (unit t) :=
    le_trans (le_congr (.eqRefl _) (mul_assoc two (tailConstant R) (q*q)).eqSymm
      (mul_le_mul_left two (cost_bound q R hq))) (le_trans power (unit_monotone stage0))
  have head : Γ ⊢[PRAAx] le H (unit (headLogBudget q R)) :=
    le_congr (.eqRefl _) (pw_add two b (two*t)).eqSymm (mul_le_mul_right (unit (two*t)) hb)
  exact .andI hR (.andI rawCost head)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadScale
