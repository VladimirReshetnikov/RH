import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.GapDecision
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.RationalArithmetic.Distances.Scalar.RationalSupMetric
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.EvalTactics

/-! Integral differences divided by three. Each successive difference
has strictly smaller uniform bound until the bound reaches zero. An
affine progression which remains bounded has zero increment. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


variable {a b c d : ZT n} {r B : PTm n}

theorem int_zero (h : Γ ⊢[PRAAx] le (zabs a) zero) : ZT.toZ Γ a = 0 := by
  have t := le_antisymm h (zero_le _)
  have e : Γ ⊢[PRAAx] a.pos ≐ a.neg :=
    le_antisymm (Common.add_eq_zero_left t) (Common.add_eq_zero_right t)
  simp only [ZT.toZ,natEq e,sub_self]

theorem diff_bound (ha : Γ ⊢[PRAAx] le (zabs a) B)
    (hb : Γ ⊢[PRAAx] le (zabs b) B)
    (h : ZT.toZ Γ a = ZT.toZ Γ b + ZT.toZ Γ (ZT.ofNat r*c)) :
    Γ ⊢[PRAAx] le (r*zabs c) (two*B) := by
  have e : ZT.toZ Γ (ZT.ofNat r*c) = ZT.toZ Γ a + ZT.toZ Γ (-b) := by
    rw [h,ZT.toZ_neg]
    ring
  exact le_trans (le_congr (zabs_scale _ _) (congrAdd (.eqRefl _) (zabs_neg _)) (zabs_tri e))
    (le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add ha hb))

theorem shrink (ha : Γ ⊢[PRAAx] le (zabs a) (succ B))
    (hb : Γ ⊢[PRAAx] le (zabs b) (succ B))
    (h : Γ ⊢[PRAAx] ZT.eq a (b + ZT.ofNat (num 3)*c)) :
    Γ ⊢[PRAAx] le (zabs c) B := by
  have e := ZT.toZ_eq h
  rw [ZT.toZ_add] at e
  have d := diff_bound ha hb e
  ipra_rcases lt_or_le B (zabs c) as u | u with [d]
  · exact le_lt_absurd _ d (by ipra_le! with [u])
  · exact u

def drift (a b : ZT n) (k : PTm n) := a + ZT.ofNat (num 3*k)*b

theorem drift_base (a b : ZT n) :
    Γ ⊢[PRAAx] zabs (drift a b zero) ≐ zabs a := by
  apply zabs_congr
  simp [drift,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]

theorem drift_step {w : ZT n} (k : PTm n)
    (ha : Γ ⊢[PRAAx] ZT.eq b (a + ZT.ofNat (num 3)*c))
    (hc : Γ ⊢[PRAAx] ZT.eq d (c + ZT.ofNat (num 3)*w)) (hw : Γ ⊢[PRAAx] le (zabs w) zero) :
    Γ ⊢[PRAAx] zabs (drift a c (succ k)) ≐ zabs (drift b d k) := by
  apply zabs_congr
  simp only [drift,ZT.toZ_add,ZT.toZ_eq ha,ZT.toZ_eq hc,int_zero hw,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem drift_stop (ha : Γ ⊢[PRAAx] le (zabs a) B)
    (h : Γ ⊢[PRAAx] le (zabs (drift a b (succ B))) B) :
    Γ ⊢[PRAAx] le (zabs b) zero := by
  have d := diff_bound h ha (ZT.toZ_add (Γ := Γ) a (ZT.ofNat (num 3*succ B)*b))
  ipra_rcases lt_or_le zero (zabs b) as u | u with [d]
  · exact le_lt_absurd _ d (by ipra_le! with [u])
  · exact u

#print axioms int_zero
#print axioms diff_bound
#print axioms shrink
#print axioms drift_base
#print axioms drift_step
#print axioms drift_stop

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
