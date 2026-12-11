import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepBudget

/-! Choose a window degree without solving any fixed-point problem.
Given an independent local bound, the dependence on the binary length
of the degree can be absorbed by doubling the chosen exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepOrder

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (modelCap modelRadius)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_minimal)
open ModelGermPole (unit_succ)
open RHContourSweep (startBits)
open RHContourSweepBudget (budget cost turns total)
open RHContourSweepDegree (enough)
open RHContourSweepExit (bits target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem log_bound {x i : PTm n} (h : Γ ⊢[PRAAx] le x (unit i)) :
    Γ ⊢[PRAAx] le (binaryLength x) i :=
  .orE (lt_or_le i (binaryLength x))
    (.botE _ ((binary_length_minimal _ _ Prf.hyp0).impE h.wk)) Prf.hyp0

theorem log_degree (e : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (succ (unit e+(one+one)))) (succ (succ e)) := by
  refine log_bound (le_congr (.eqRefl _) ((unit_succ (succ e)).eqTrans
    (congrMul (.eqRefl _) (unit_succ e))).eqSymm ?_)
  ipra_le! with [unit_positive (Γ := Γ) e]

def height (M r T k : PTm n) := k+binaryLength M+num 7+r+num 9*turns T
def exponent (e : PTm n) := succ (succ (succ e))+e
def degree (M r T k : PTm n) := unit (exponent (height M r T k))

theorem initial (M r T k : PTm n) :
    let e := height M r T k
    let N := degree M r T k+(one+one)
    Γ ⊢[PRAAx] le (budget M N r k) (unit (succ (succ (succ e)))) := by
  intro e N
  have log := log_degree (Γ := Γ) (exponent e)
  have upper : Γ ⊢[PRAAx] le (budget M N r k) (two*(two*(two*succ e))) := by
    unfold budget N degree
    ipra_le! with [log] using [e,exponent,height]
  have he := RationalClosure.succ_le_two_pow (Γ := Γ) e
  exact le_trans upper (le_congr (.eqRefl _) ((unit_succ (succ (succ e))).eqTrans
    (congrMul (.eqRefl _) ((unit_succ (succ e)).eqTrans
      (congrMul (.eqRefl _) (unit_succ e))))).eqSymm
    (mul_le_mul_left _ (mul_le_mul_left _ (mul_le_mul_left _ he))))

theorem covers (M r T k : PTm n) :
    let d := degree M r T k
    Γ ⊢[PRAAx] le (budget M (d+(one+one)) r k * cost (turns T)) d := by
  intro d
  let e := height M r T k
  have guard : Γ ⊢[PRAAx] le (num 9*turns T) e := le_add_left _ _
  exact le_congr (.eqRefl _) (pw_add two (succ (succ (succ e))) e).eqSymm
    (PhiLower.le_mul_mono (initial _ _ _ _) (pw_le_pw_exp Common.one_le_two guard))

/-- The degree of the unweighted window table. Weighting adds two. -/
def order (Ru Rt F A L B T D : PTm n) :=
  degree (B+modelCap Ru Rt one F A L) (binaryLength (modelRadius Ru Rt F A)) T (bits D)

theorem pays (Ru Rt F A L B T D : PTm n) :
    let N := order Ru Rt F A L B T D + (one+one)
    let p := target Ru Rt F A L B N D
    Γ ⊢[PRAAx] enough Ru Rt F A N (startBits Ru Rt F A L B N T p) := by
  intro N p
  let r := binaryLength (modelRadius Ru Rt F A)
  let M := B+modelCap Ru Rt one F A L
  let s := startBits Ru Rt F A L B N T p
  have cover := le_trans (total (Γ := Γ) Ru Rt F A L B N r T D) (covers M r T (bits D))
  have first : Γ ⊢[PRAAx] le (r+(s+two)) (budget M N r s) := by ipra_le! using [budget]
  exact le_trans first (le_trans cover (le_trans (le_add_right _ _) (le_succ_self _)))

#print axioms log_degree
#print axioms covers
#print axioms pays

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepOrder
