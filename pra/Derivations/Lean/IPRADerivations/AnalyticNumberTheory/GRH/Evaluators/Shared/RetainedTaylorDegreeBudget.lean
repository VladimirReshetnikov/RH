import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# The original report degree pays the finite Taylor tail

The outer radius is the anchor less 1/128. The inner radius is the
anchor less 1/64. Their ratio is represented by successive integers.
The proof checks the geometric budget at the literal report degree.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorDegreeBudget

open_ipra
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor strictBinaryLength anchor_positive)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original inverse gap budget for the report disks. -/
def blockSize (J : PTm n) : PTm n := pw two (num 7)*anchor J

/-- Numerator of the exact ratio of the inner to the outer disk radius. -/
def innerNumerator (J : PTm n) : PTm n := monus (blockSize J) two

/-- Denominator of the exact ratio of the inner to the outer disk radius. -/
def outerNumerator (J : PTm n) : PTm n := succ (innerNumerator J)

/-- The common coefficient magnitude in the literal report schedule. -/
def magnitude (q J : PTm n) : PTm n := pw two (num 11)*succ q*pw (succ (anchor J)) two

ipra_subst blockSize [QuarticTaylorCoefficientProgram.subst_anchor,PTm.subst_num]
ipra_subst innerNumerator [two]
ipra_subst outerNumerator
ipra_subst magnitude [QuarticTaylorCoefficientProgram.subst_anchor,PTm.subst_num]

theorem radius_numerators (J : PTm n) :
    Γ ⊢[PRAAx] le one (outerNumerator J) ⋏
      (le (outerNumerator J) (blockSize J) ⋏ blockSize J ≐ succ (outerNumerator J)) := by
  let V := blockSize J
  let b := outerNumerator J
  have h128 : Γ ⊢[PRAAx] le two (pw two (num 7)) := by
    ipra_rw [(pw_numeral 2 7 : Γ ⊢[PRAAx] pw two (num 7) ≐ num 128)]
    exact le_of_eq_add (d := num 126) (by ipra_ring)
  have hV : Γ ⊢[PRAAx] le two V := by
    ipra_le! with [h128, mul_le_mul_left (pw two (num 7)) (anchor_positive J)] using [V, blockSize]
  have he : Γ ⊢[PRAAx] V ≐ succ b :=
    (eq_add_of_le hV).eqTrans (by ipra_lc [b, outerNumerator, innerNumerator, V])
  exact .andI (by ipra_pos) (.andI (by ipra_le! with [he]) he)

private theorem block_half (p v : PTm n) (hv : Γ ⊢[PRAAx] le (succ p) v) :
    Γ ⊢[PRAAx] le (two*pw p v) (pw (succ p) v) := by
  let b := succ p
  let r := monus v b
  have e : Γ ⊢[PRAAx] v ≐ b + r := eq_add_of_le hv
  ipra_rw [congrAp2 powF e (.eqRefl p), congrAp2 powF e (.eqRefl b), pw_add p b r, pw_add b b r]
  ipra_le! with [AnalyticNumberTheory.PhiLower.le_mul_mono (pw_bernoulli_half p) (pw_le_pw r (le_succ_self p))]

theorem block_power (p v t : PTm n) (hv : Γ ⊢[PRAAx] le (succ p) v) :
    Γ ⊢[PRAAx] le (pw two t*pw p (v*t)) (pw (succ p) (v*t)) :=
  le_congr ((pw_mul_bases two (pw p v) t).eqTrans (congrMul (.eqRefl _) (pw_pow p v t)))
    (pw_pow (succ p) v t) (pw_le_pw t (block_half p v hv))

/-- The literal term count pays the geometric remainder of a polynomial
with outer-disk coefficient cap given by the report magnitude. -/
theorem half_precision (q J k : PTm n) :
    let N := termCountFor q J k
    Γ ⊢[PRAAx] le
      (magnitude q J*outerNumerator J*pw (innerNumerator J) N*pw two (succ k))
      (pw (outerNumerator J) N) := by
  let V := blockSize J
  let M := magnitude q J
  let p := innerNumerator J
  let b := outerNumerator J
  let N := termCountFor q J k
  let l := strictBinaryLength (two*M*V)
  let t := k+l
  have hb : Γ ⊢[PRAAx] le b V := (radius_numerators J).andE₂.andE₁
  have hm : Γ ⊢[PRAAx] le (two * M * b) (pw two l) := by
    ipra_le! with [mul_le_mul_left (two * M) hb, Common.le_add_monus (two * M * V) one,
      (binary_length_correct (two + monus (two * M * V) one)).andE₁]
      using [l, strictBinaryLength, LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit]
  have hpay : Γ ⊢[PRAAx] le (M * b * pw two (succ k)) (pw two t) := by
    ipra_rw [pw_succ two k, pw_add two k l]
    ipra_le! with [mul_le_mul_left (pw two k) hm]
  have ho : Γ ⊢[PRAAx] le (pw two t * pw p N) (pw b N) := block_power p V t hb
  ipra_le! with [mul_le_mul_right (pw p N) hpay, ho]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorDegreeBudget
