import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortBounds

/-! Pay both transform tails at the cutoff of the real continuation.
The rounded denominator depends on the cutoff through its bit length.
A linear lower bound on the cutoff exponent suffices for both errors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTails

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourInitialModel (tails cutoff)
open RHContourInitialPower (resolution)
open RHContourInitialPrime (rowCost)
open RHContourInitialTransfer (mesh digits)
open RHContourShortBounds (cost_bits linear)
open RHContourShortCutoff (bits cost tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (q m : PTm n) := num 32*(m+num 40)+num 8*binaryLength (succ (count q))

ipra_subst threshold

private theorem length_bound (k L : PTm n) (hi : Γ ⊢[PRAAx] le L (k+succ k)) :
    Γ ⊢[PRAAx] le (num 64*binaryLength (L+num 4)) (k+num 64*num 8) := by
  let t := quo k (num 64)
  have p := Common.pos_of_one_le (show Γ ⊢[PRAAx] le one (num 64 : PTm n) by ipra_pos)
  have low : Γ ⊢[PRAAx] le (num 64*t) k := Division.mul_quo_le p
  have high : Γ ⊢[PRAAx] lt k (num 64*succ t) := Division.lt_mul_succ_quo p
  have e : Γ ⊢[PRAAx] unit (num 8 : PTm n) ≐ num 64*num 4 :=
    (congrAp2 powF (show Γ ⊢[PRAAx] num 8 ≐ num 6+two by ipra_ring) (.eqRefl _)).eqTrans
      ((pw_add two (num 6) two).eqTrans (congrMul (pw_numeral 2 6) (pw_numeral 2 2)))
  have x : Γ ⊢[PRAAx] le (L+num 4) (unit (num 8+t)) :=
    le_trans (show Γ ⊢[PRAAx] le (L+num 4) (num 64*num 4*succ t) by ipra_le! with [hi,high])
      (le_congr (.eqRefl _) ((pw_add two (num 8) t).eqTrans (congrMul e (.eqRefl _))).eqSymm
        (mul_le_mul_left _ (RationalClosure.succ_le_two_pow t)))
  ipra_le! with [low,mul_le_mul_left (num 64) (binary_length_le_of_unit _ _ x)]

theorem mesh_bound (k L m : PTm n) (hl : Γ ⊢[PRAAx] le (succ k) L) :
    Γ ⊢[PRAAx] le (binaryLength (mesh k L m)) (num 3*binaryLength (L+num 4)+num 9+m) := by
  let u := binaryLength (L+num 4)
  have hu : Γ ⊢[PRAAx] le (L+num 4) (unit u) := (binary_length_correct _).andE₁
  have h36 : Γ ⊢[PRAAx] le (two*num 18) (unit (num 6 : PTm n)) :=
    le_congr (.eqRefl _) (pw_numeral 2 6).eqSymm (show Γ ⊢[PRAAx] le (two*num 18) (num 64) by ipra_le!)
  have h6 : Γ ⊢[PRAAx] le (num 6) (unit (num 3 : PTm n)) :=
    le_congr (.eqRefl _) (pw_numeral 2 3).eqSymm (show Γ ⊢[PRAAx] le (num 6) (num 8) by ipra_le!)
  have row : Γ ⊢[PRAAx] le (succ k*rowCost L) (unit (u+u+num 6)) :=
    le_congr (by unfold rowCost; ipra_ring)
      ((pw_add two (u+u) (num 6)).eqTrans (congrMul (pw_add two u u) (.eqRefl _))).eqSymm
      (Common.mul_le_mul (Common.mul_le_mul (le_trans hl (le_trans (le_add_right _ _) hu)) hu) h36)
  have dig : Γ ⊢[PRAAx] le (digits k L m) (u+u+num 6+m) :=
    add_le_add_right _ (binary_length_le_of_unit _ _ row)
  have factor : Γ ⊢[PRAAx] le (num 6*(L+one)) (unit (num 3+u)) :=
    le_congr (.eqRefl _) (pw_add two _ _).eqSymm
      (Common.mul_le_mul h6 (le_trans (by ipra_le!) hu))
  apply binary_length_le_of_unit
  exact le_congr (.eqRefl _) ((pw_add two (num 3+u) (u+u+num 6+m)).eqSymm.eqTrans
    (congrAp2 powF (by unfold u; ipra_ring) (.eqRefl _))) (Common.mul_le_mul factor (unit_monotone dig))

private theorem room (B u k m : PTm n)
    (hu : Γ ⊢[PRAAx] le (num 64*u) (k+num 64*num 8))
    (hk : Γ ⊢[PRAAx] le (num 32*(m+num 40)+num 8*B) k) :
    Γ ⊢[PRAAx] le (two*(B+num 6*(num 3*u+num 9+m)+m+num 15)) k := by
  apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 64 : PTm n) by ipra_pos)
  ipra_le 36*sl hu+28*sl hk+96*sl (zero_le B)+8576

/-- Extra digits for the root sum variation do not enter the observation clocks. -/
def accuracy (m A : PTm n) := succ m+binaryLength A

def denominator (k L m A : PTm n) := mesh k L (accuracy m A)

ipra_subst accuracy
ipra_subst denominator

theorem fine (k L m A : PTm n) :
    let b := denominator k L m A
    Γ ⊢[PRAAx] le one b ⋏ le (mesh k L (succ m)) b ⋏ le (A*unit m) b := by
  intro b
  have h : Γ ⊢[PRAAx] le one (num 6*(L+one)) := by ipra_pos
  have ha : Γ ⊢[PRAAx] le (A*unit m) (unit (binaryLength A+m)) :=
    le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right _ (binary_length_correct _).andE₁)
  have lo : Γ ⊢[PRAAx] le (unit (digits k L (accuracy m A))) b :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h)
  exact .andI (le_trans (unit_positive _) lo)
    (.andI (mul_le_mul_left _ (unit_monotone (add_le_add_left _ (le_add_right _ _))))
      (le_trans ha (le_trans (unit_monotone (by ipra_le! using [digits,accuracy])) lo)))

theorem pay (q k L m A : PTm n) (lower : Γ ⊢[PRAAx] le (succ k) L)
    (upper : Γ ⊢[PRAAx] le L (k+succ k)) (large : Γ ⊢[PRAAx] le (threshold q (accuracy m A)) k) :
    Γ ⊢[PRAAx] tails q (denominator k L m A) k L (succ m) := by
  let b := denominator k L m A
  let u := binaryLength (L+num 4)
  let C := cost q b
  have hb := (fine (Γ := Γ) k L m A).andE₁
  have hm := mesh_bound k L (accuracy m A) lower
  have hr := room _ _ _ _ (length_bound k L upper) large
  have limit : Γ ⊢[PRAAx] le (bits q b (succ m)) k :=
    le_trans (linear q b (succ m) hb) (le_trans (by ipra_le! with [hm] using [b,denominator,accuracy]) hr)
  refine .andI ?_ (le_trans (tail q b (succ m)) (le_trans (unit_monotone limit) (le_succ_self _)))
  have exponent : Γ ⊢[PRAAx] le (u+binaryLength C+(succ (succ m)+two)) k := by
    have high : Γ ⊢[PRAAx] le (binaryLength b) (num 3*u+num 9+accuracy m A) := hm
    have hC : Γ ⊢[PRAAx] le (binaryLength C) (binaryLength (succ (count q))+num 6*binaryLength b+num 12) := cost_bits q b hb
    refine le_trans ?_ hr
    unfold u at high ⊢
    ipra_le! with [high,hC] using [accuracy]
  have factor : Γ ⊢[PRAAx] le (succ (count q)*((two*(L+num 4))*(num 12*(b*b))+one))
      ((L+num 4)*C) := by ipra_le! using [C,cost]
  have base : Γ ⊢[PRAAx] le (succ (count q)*((two*(L+num 4))*(num 12*(b*b))+one))
      (unit (u+binaryLength C)) :=
    le_trans factor (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
      (Common.mul_le_mul (binary_length_correct _).andE₁ (binary_length_correct _).andE₁))
  exact le_trans (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
    (mul_le_mul_right (unit (succ (succ m)+two)) base)) (le_trans (unit_monotone exponent) (le_succ_self _))

#print axioms mesh_bound
#print axioms fine
#print axioms pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTails
