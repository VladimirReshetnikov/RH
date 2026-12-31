import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPrincipalRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassCount

/-! # Charge a filtered family of ordinary classes to the lift budget

Use the two short integral matrices at maximal level and one
regular action reduced at the principal level. Both the size and
separation hypotheses refer to the data on retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (shortPairs refined_count
  invertibleActions principalSeparation refinement_of_principal)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueClassBound (G R A B : QBody) (F mask : PTm 2) (N T P U K b x X : PTm n) :=
  let c := succ (b+b)
  shortPairs G R mask N P U b x ⟶
  invertibleActions A B F mask N T P U K x ⟶
  principalSeparation G R A B F mask N T P U K x ⟶
  le (binaryLength c*maximal (phi P) U+binaryLength K*indexCost (phi P) U) (pw X (PTm.num 30)) ⟶
    le (rank mask N x) (classes X)

theorem residue_class_bound (G R A B : QBody) (F mask : PTm 2) (N T P U K b x X : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] residueClassBound G R A B F mask N T P U K b x X := by
  unfold residueClassBound
  ipra_enter [small,inv,sep,budget] with [hp,hk]
  have s := refinement_of_principal G R A B F mask N T P U K x inv sep
  exact le_trans (refined_count G R A F mask N P U K b x hp hk small s)
    (class_count (succ (b+b)) K (phi P) U X budget)

theorem residue_class_bound_closed (G R A B : QBody) (F mask : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (residueClassBound G R A B F mask (var 0) (var 1) (succ (var 2)) (var 3)
        (succ (var 4)) (var 5) (var 6) (var 7)) :=
  closeUniv 8 (residue_class_bound G R A B F mask _ _ _ _ _ _ _ _
    (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms residue_class_bound
#print axioms residue_class_bound_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
