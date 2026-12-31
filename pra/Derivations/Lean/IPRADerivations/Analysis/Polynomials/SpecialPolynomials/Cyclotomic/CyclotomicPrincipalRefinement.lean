import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRefinedCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticLocalInverse

/-! # Refinement by a principal congruence subgroup

At a given row the programs A and B supply mutually inverse
regular actions. A transition from row i to row j belongs to
the principal subgroup if Bᵢ Aⱼ reduces to the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.QBody (agrees localInverse local_inverse_reverse local_inverse_iff subst_localInverse)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows onPairs)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principal (B A : QBody) (F : PTm 2) (T P U K x i j : PTm n) :=
  localInverse (target B) (target A) (-ZT.ofNat T) (ZT.ofNat one) K (U*phi P)
    (frameArgs P U U (inst2 F i x)) (frameArgs P U U (inst2 F j x))

ipra_subst principal [subst_localInverse,ZT.subst_neg,ZT.subst_ofNat,frameArgs,phi,subst_pairT,subst_inst2]

def invertibleAction (A B : QBody) (F : PTm 2) (T P U K x i : PTm n) :=
  principal A B F T P U K x i i ⋏ principal B A F T P U K x i i

ipra_subst invertibleAction [subst_principal]

theorem invertible_action_of_left (A B : QBody) (F : PTm 2) (T P U K x i : PTm n)
    (h : Γ ⊢[PRAAx] principal B A F T P U K x i i) :
    Γ ⊢[PRAAx] invertibleAction A B F T P U K x i :=
  .andI (local_inverse_reverse (target B) (target A) _ _ _ _ _ _ h) h

theorem principal_iff (A B : QBody) (F : PTm 2) (T P U K x i j : PTm n)
    (h : Γ ⊢[PRAAx] invertibleAction A B F T P U K x i) :
    Γ ⊢[PRAAx] Fm.iff (principal B A F T P U K x i j) (equalActions A F P U K x i j) :=
  local_inverse_iff (target A) (target B) (target A) _ _ _ _ _ _ _ h.andE₁ h.andE₂

def invertibleActions (A B : QBody) (F mask : PTm 2) (N T P U K x : PTm n) :=
  onRows mask N x (invertibleAction A B F (Syn.shift T) (Syn.shift P) (Syn.shift U)
    (Syn.shift K) (Syn.shift x) (var 0))

/-- Only the product Bᵢ Aᵢ needs to be checked on each retained row. -/
def leftActions (A B : QBody) (F mask : PTm 2) (N T P U K x : PTm n) :=
  onRows mask N x (principal B A F (Syn.shift T) (Syn.shift P) (Syn.shift U)
    (Syn.shift K) (Syn.shift x) (var 0) (var 0))

theorem invertible_of_left (A B : QBody) (F mask : PTm 2) (N T P U K x : PTm n)
    (h : Γ ⊢[PRAAx] leftActions A B F mask N T P U K x) :
    Γ ⊢[PRAAx] invertibleActions A B F mask N T P U K x :=
  .allI (.impI (.impI (invertible_action_of_left A B F _ _ _ _ _ _ (step_of_all h))))

def principalSeparation (G R A B : QBody) (F mask : PTm 2) (N T P U K x : PTm n) :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let i := pairT (var 1) (up x)
  let j := pairT (var 0) (up x)
  onPairs mask N x
    (agrees G G (up U*up U) (phi (up P)) i j ⟶
      agrees R R (up U*up U) (phi (up P)) i j ⟶
      principal B A F (up T) (up P) (up U) (up K) (up x) (var 1) (var 0) ⟶ var 1 ≐ var 0)

theorem refinement_of_principal (G R A B : QBody) (F mask : PTm 2) (N T P U K x : PTm n)
    (h : Γ ⊢[PRAAx] invertibleActions A B F mask N T P U K x)
    (s : Γ ⊢[PRAAx] principalSeparation G R A B F mask N T P U K x) :
    Γ ⊢[PRAAx] refinement G R A F mask N P U K x := by
  have left := (step_of_all h).shift
  simp only [Fm.shift,subst_invertibleAction] at left
  have u := step_of_all (step_of_all s)
  refine .allI (.impI (.impI (.allI (.impI (.impI ?_)))))
  have m := principal_iff A B F _ _ _ _ _ _ (var 0) left
  refine .impI (.impI (.impI ?_))
  exact (((u.wk.impE .hyp0).wk.impE .hyp0).wk.impE (m.wk2.wk2.wk.iffMpr .hyp0))

#print axioms invertible_action_of_left
#print axioms invertible_of_left
#print axioms principal_iff
#print axioms refinement_of_principal

end LeanProofs.IPRA.Analysis.CyclotomicFrame
