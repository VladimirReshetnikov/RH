import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceNeighbor
import IPRADerivations.Core.Pigeonhole

/-! A filled column with distinct row indices intersects a list of r
marked indices in at most r boxes. Multiplicity in that list is allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalNullFrame (weightBody weight_at)
open LeanProofs.IPRA.Pigeonhole (cnt noRep count_le_one cnt_succ)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def hitsBody : PTm 2 :=
  let z := var 1
  cnt weightBody (fstT z) (entry (sndT (sndT z)) (var 0)) (fstT (sndT z))

def hits (F J r h : PTm k) := ap2 (sumF hitsBody) h (pairT r (pairT J F))
ipra_subst hits

theorem hits_at (F J r i : PTm k) :
    Γ ⊢[PRAAx] inst2 hitsBody i (pairT r (pairT J F)) ≐
      cnt weightBody r (entry F i) J := by
  ipra_eval [hitsBody,cnt]

theorem hits_succ (F J r h : PTm k) :
    Γ ⊢[PRAAx] hits F J (succ r) h ≐ hits F J r h + cnt weightBody h (entry J r) F := by
  unfold hits cnt
  ipra_sum_lin on h [_hi]
  rw [Permutation.inst3_mB,weight_at]
  ipra_rw [hits_at,hits_at,cnt_succ]
  rw [weight_at]
  exact congrAdd (.eqRefl _) (EulerProduct.eqb_comm' _ _)

theorem hits_le (F J r h : PTm k) (distinct : Γ ⊢[PRAAx] noRep weightBody h F) :
    Γ ⊢[PRAAx] le (hits F J r h) r := by
  ipra_induct r
  · unfold hits
    refine le_congr (Prf.eqSymm ?_) (.eqRefl _) (le_refl zero)
    ipra_sum_zero [_hi]
    ipra_rw [hits_at,sum2_zero]
  · ipra_step [ih] with [distinct]
    ipra_scope i sh Δ shifting [F,J,h]
    have cap := count_le_one (v := entry J' i) distinct
    ipra_rw [hits_succ]
    exact le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add ih cap)

def netBody : PTm 2 :=
  let z := var 1
  let r := fstT (sndT (sndT z))
  let J := fstT (sndT (sndT (sndT z)))
  let F := sndT (sndT (sndT (sndT z)))
  net (fstT z) (cnt weightBody r (entry F (var 0)) J) (fstT (sndT z))

def netColumn (M F J r h : PTm k) :=
  ap2 (sumF netBody) h (pairT M (pairT h (pairT r (pairT J F))))

ipra_subst netColumn

theorem net_at (M F J r h i : PTm k) :
    Γ ⊢[PRAAx] inst2 netBody i (pairT M (pairT h (pairT r (pairT J F)))) ≐
      net M (cnt weightBody r (entry F i) J) h := by
  ipra_eval [netBody,cnt]

private theorem marked_le (x : PTm k) : Γ ⊢[PRAAx] le (marked x) x := by
  unfold marked
  ipra_by_cases e : x ≐ zero
  · ipra_rw [eqb_of_eq e,monus_self]
    exact zero_le _
  · ipra_rw [eqb_of_ne e,monus_zero]
    exact OrderTactics.one_le_of_ne_zero e

private theorem tally (M F J r h m : PTm k) :
    Γ ⊢[PRAAx] le (ap2 (sumF netBody) m (pairT M (pairT h (pairT r (pairT J F)))))
      (marked M * (eqb h one * ap2 (sumF (one : PTm 2)) m zero + low h * hits F J r m)) := by
  unfold hits
  ipra_sum_lin on m [_hi]
  ipra_rw [net_at,hits_at]
  unfold net
  try ipra_rw [Common.mul_one_right]
  exact mul_le_mul_left _ (add_le_add_left _ (mul_le_mul_left _ (marked_le _)))

/-- With r marked indices the net loss from a filled column at a
marked place is one for a singleton, and at most r otherwise. -/
theorem net_column_le (M F J r h : PTm k) (distinct : Γ ⊢[PRAAx] noRep weightBody h F) :
    Γ ⊢[PRAAx] le (netColumn M F J r h) (marked M * (eqb h one + low h * r)) := by
  have oneHeight : Γ ⊢[PRAAx] eqb h one * h ≐ eqb h one := by
    ipra_by_cases e : h ≐ one
    · ipra_rw [e,Common.mul_one_right]
    · ipra_rw [eqb_of_ne e,zero_mul]
  refine le_trans (tally M F J r h h) ?_
  ipra_rw [sum_one_body,oneHeight]
  exact mul_le_mul_left _ (add_le_add_left _ (mul_le_mul_left _ (hits_le F J r h distinct)))

#print axioms net_at
#print axioms net_column_le
#print axioms hits_at
#print axioms hits_succ
#print axioms hits_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
