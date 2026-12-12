import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassPrice

/-! Convert the product of the maximal-level class bound and the
principal-level index bound to the dyadic cardinality test. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalLiftTuple (small)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def maximal (f r : PTm n) := PTm.num 4*f*(r*r)
def indexCost (f r : PTm n) := two*f*(r*r)

theorem class_count (c G f r X : PTm n)
    (h : Γ ⊢[PRAAx] le (binaryLength c*maximal f r+binaryLength G*indexCost f r)
      (pw X (PTm.num 30))) :
    Γ ⊢[PRAAx] le (pw c (maximal f r)*pw G (indexCost f r)) (classes X) := by
  have step (M e : PTm n) : Γ ⊢[PRAAx] le (pw M e) (pw two (binaryLength M*e)) :=
    le_congr (.eqRefl _) (pw_pow two _ e) (pw_le_pw e (binary_length_correct M).andE₁)
  exact le_trans (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
    (Common.mul_le_mul (step c _) (step G _))) (pw_le_pw_exp Common.one_le_two h)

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
