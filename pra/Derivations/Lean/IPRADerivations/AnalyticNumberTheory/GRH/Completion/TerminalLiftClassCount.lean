import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassPrice
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Convert the product of the maximal-level class bound and the
principal-level index bound to the dyadic cardinality test. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_power unit_mul_bound)
open TerminalLiftTuple (small)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def maximal (f r : PTm n) := PTm.num 4*f*(r*r)
def indexCost (f r : PTm n) := two*f*(r*r)

theorem class_count (c G f r X : PTm n)
    (h : Γ ⊢[PRAAx] le (binaryLength c*maximal f r+binaryLength G*indexCost f r)
      (pw X (PTm.num 30))) :
    Γ ⊢[PRAAx] le (pw c (maximal f r)*pw G (indexCost f r)) (classes X) := by
  exact le_trans (unit_mul_bound (binary_power c _) (binary_power G _))
    (pw_le_pw_exp Common.one_le_two h)

theorem class_radices (x k c G f r X : PTm n)
    (h : Γ ⊢[PRAAx] le (binaryLength c*maximal f r+binaryLength G*indexCost f r)
      (pw X (PTm.num 30)))
    (a : Γ ⊢[PRAAx] small s.radix x k (pw c (maximal f r)*pw G (indexCost f r))) :
    Γ ⊢[PRAAx] small s.radix x k (classes X) := by
  have b := class_count c G f r X h
  unfold small
  ipra_enter [hj] with [a,b] using [classes,maximal,indexCost]
  ipra_specialize a at (var 0) as c with [hj] using [small,classes,maximal,indexCost]
  exact le_trans c b

#print axioms class_count
#print axioms class_radices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
