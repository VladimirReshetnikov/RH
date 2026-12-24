import IPRADerivations.Algebra.IntegerLinearTerm
import IPRADerivations.Combinatorics.NewtonBernoulliPrefix

/-! # The cleared linear term and remainder of one Newton row

Both the linear terms and the quotients by m² are signed integers.
The outer sign cancels from the linear term on each row. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations
open BinomialLinear (sign subst_sign residual subst_residual signed_gb_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def betaSum (N k a j : PTm n) : ZT n :=
  ⟨ap2 (sumF rowBody) j (parameters zero N k a),
   ap2 (sumF rowBody) j (parameters one N k a)⟩

ipra_subst betaSum [ZT.subst,subst_parameters]

theorem betaSum_zero (N k a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (betaSum N k a zero) (ZT.ofNat zero) :=
  ZT.eq_of_parts (sum_zero _ _) (sum_zero _ _)

theorem betaSum_succ (N k a j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (betaSum N k a (succ j))
      (betaSum N k a j + ZT.ofNat (multiplier k j) * signedRow N k a j) := by
  have part (p : PTm n) := (sum_succ' (Γ := Γ) rowBody j (parameters p N k a)).eqTrans
    (congrAdd (.eqRefl _) (row_at p N k a j))
  ipra_lc [betaSum,signedRow] natEq (part zero) - natEq (part one)

def remainderTerm (N k a m j : PTm n) :=
  sign j * residual m k j * signedRow N k a j

ipra_subst remainderTerm [subst_sign,subst_residual,subst_signedRow]

private def remainderBody : ZT 5 := remainderTerm (var 1) (var 2) (var 3) (var 4) (var 0)

def remainderSum (N k a m j : PTm n) := SignedParameterSum.sum remainderBody N k a m j

ipra_subst remainderSum [SignedParameterSum.subst_sum]

theorem remainderSum_zero (N k a m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (remainderSum N k a m zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial _ _ _ _ _

theorem remainderSum_succ (N k a m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (remainderSum N k a m (succ j))
      (remainderSum N k a m j + remainderTerm N k a m j) := by
  simpa only [remainderSum,remainderBody,subst_remainderTerm,Syn.subst_var,Matrix.cons_val] using
    SignedParameterSum.step (Γ := Γ) remainderBody N k a m j

theorem cleared_row (N a m : PTm n) {k j : PTm n} (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k)) * S' N k a m j)
      (expansion m (ZT.ofNat (multiplier k j) * signedRow N k a j) (remainderTerm N k a m j)) := by
  ipra_zlc [S',expansion,multiplier,remainderTerm] ZT.toZ Γ (signedRow N k a j) * signed_gb_linear m hj

#print axioms betaSum_zero
#print axioms betaSum_succ
#print axioms remainderSum_zero
#print axioms remainderSum_succ
#print axioms cleared_row

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
