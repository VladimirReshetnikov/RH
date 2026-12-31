import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.SumOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftDiagrams

/-! # Boxes charged by the last branching map

Only heights k through n−2 on the target contribute. At height k+i
the kept columns occur at multiples of the step 5r+1, and the other
columns descend from height k+i+1. In this range the count is the
same at every infinite place. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchLiftDiagrams (laterColumns subst_laterColumns)
open TerminalGainArchRowReserve (finalRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reducedHalfGap (r : PTm n) := monus (pw r (num 8)) (quo (num 5*r+one) two)

/-- Multiplicity at offset i from the initial rank k. -/
def columns (r i : PTm n) :=
  let s := num 5*r+one
  let a := reducedHalfGap r
  eqb (rem i s) zero*a + eqb (rem (succ i) s) zero*monus (laterColumns r) a

ipra_subst reducedHalfGap [quo]
ipra_subst columns [rem,subst_laterColumns]

private def boxRow : PTm 2 :=
  (fstT (var 1)+var 0)*columns (sndT (var 1)) (var 0)

def tallBoxes (k m r f : PTm n) :=
  f*ap2 (sumF boxRow) (pred (m*(num 5*r+one))) (pairT k r)

def boxLimit (k m r f : PTm n) :=
  let d := finalRank k m r
  f*(d*(d*(two*pw r (num 8))))

ipra_subst tallBoxes
ipra_subst boxLimit [subst_finalRank]

theorem columns_le (r i : PTm n) :
    Γ ⊢[PRAAx] le (columns r i) (two*pw r (num 8)) := by
  let s := num 5*r+one
  let h := pw r (num 8)
  let a := reducedHalfGap r
  have q : Γ ⊢[PRAAx] le (quo s two) s := Division.quo_le_self (.eqRefl two)
  have prev : Γ ⊢[PRAAx] le h (quo s two+a) := Common.le_add_monus _ _
  have raw : Γ ⊢[PRAAx] le (two*h) (s+(a+h)) := by ipra_le sl prev + sl q
  have tail : Γ ⊢[PRAAx] le (monus (laterColumns r) a) h :=
    Order.monus_le_of_le_add (Order.monus_le_of_le_add raw)
  have keep : Γ ⊢[PRAAx] le a h := Common.monus_le_self _ _
  have first := Common.mul_le_mul (Common.eqb_le_one (Γ := Γ) (rem i s) zero) keep
  have last := Common.mul_le_mul (Common.eqb_le_one (Γ := Γ) (rem (succ i) s) zero) tail
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ first last)

private theorem row (k r i : PTm n) :
    Γ ⊢[PRAAx] inst2 boxRow i (pairT k r) ≐ (k+i)*columns r i := by
  ipra_eval [boxRow,subst_columns]

theorem tall_boxes_le (k m r f : PTm n) :
    Γ ⊢[PRAAx] le (tallBoxes k m r f) (boxLimit k m r f) := by
  let u := m*(num 5*r+one)
  let d := finalRank k m r
  have count : Γ ⊢[PRAAx] le (pred u) d :=
    le_trans (Common.predecessor_le u) (le_add_left u k)
  refine mul_le_mul_left f (le_trans (sum_le_uniform_bound boxRow ?_)
    (mul_le_mul_right (d*(two*pw r (num 8))) count))
  ipra_enter [hi] using [u,d,subst_finalRank]
  ipra_scope i sh Δ shifting [k,m,r]
  have top := le_trans (le_of_lt hi) (Common.predecessor_le _)
  exact le_congr (row k' r' i).eqSymm (.eqRefl _)
    (Common.mul_le_mul (add_le_add_left k' top) (columns_le r' i))

#print axioms subst_reducedHalfGap
#print axioms subst_columns
#print axioms subst_tallBoxes
#print axioms subst_boxLimit
#print axioms columns_le
#print axioms tall_boxes_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
