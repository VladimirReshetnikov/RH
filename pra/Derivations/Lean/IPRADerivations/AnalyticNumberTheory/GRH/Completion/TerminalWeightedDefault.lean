import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedShort

/-! Use the negative rounded gain as the exact local shift when
the outer power is one. On changed columns the global determinant
already accounts for the index, leaving the same local price. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedDefault

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalPair (element)
open TerminalLocalSource (exponent)
open TerminalWeightedClearing (global_factor identities)
open TerminalWeightedProgram (quotient read)
open TerminalWeightedShort (matrix checked)
open TerminalWeightedSource (Programs columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def programs (a : ZB) (F m : PTm 1) (L R U V : PTm 2) : Programs :=
  ⟨-a,0,L,R,quotient F m U,V⟩

def multiplier (a : ZB) (p x : PTm n) := ratio p (a.val p x).neg (a.val p x).pos

def inputs (a : ZB) (p r F m P Q h k d x : PTm n) :=
  coefficients p F m ⋏ matrix p (multiplier a p x) r P h k d ⋏ matrix p (multiplier a p x) r Q h k d

theorem tested (a : ZB) (p r F m P Q h k d x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] inputs a p r F m P Q h k d x) :
    Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (multiplier a p x) r F m P Q h k d :=
  .andI b.andE₁ (.andI (checked _ _ _ _ _ _ _ hp b.andE₂.andE₁) (checked _ _ _ _ _ _ _ hp b.andE₂.andE₂))

private theorem read_negative (a : ZB) (p x : PTm n) :
    (-a).val p x = -(a.val p x) := rfl

private theorem read_zero (p x : PTm n) : (0 : ZB).val p x = ZT.ofNat zero := by
  change (⟨inst2 zero p x, inst2 zero p x⟩ : ZT n) = ZT.ofNat zero
  simp only [inst2,PTm.subst_zero]
  rfl

private theorem read_exponent (a : ZB) (r : PTm 1) (p x : PTm n) :
    exponent a (two*r) p x = -(ZT.ofNat (two*scalarAt r x)*a.val p x) := by
  simp only [exponent, scalarAt, PTm.subst_mul, two,one,PTm.subst_succ,PTm.subst_zero]

private theorem cost (r : PTm n) (t : ZT n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (one*(r+r))*(-t)) (-(ZT.ofNat (two*r)*t)) := by
  ipra_zle sl (le_refl r)

private theorem joint_cost (r : PTm n) (t : ZT n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat one*(ZT.ofNat (r+r)*(-t)+ZT.ofNat zero)) (-(ZT.ofNat (two*r)*t)) := by
  ipra_zle sl (le_refl r)

theorem direct (a : ZB) (r F m : PTm 1) (L R U V : PTm 2) (p P Q h k d x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] inputs a p (scalarAt r x) (scalarAt F x) (scalarAt m x) P Q h k d x) :
    Γ ⊢[PRAAx] columns (programs a F m L R U V) p (scalarAt r x) (scalarAt F x) (scalarAt m x)
      P Q h k d one x (exponent a (two*r) p x) := by
  refine .orI₁ ?_
  simp only [programs,TerminalWeightedPrice.test,read_negative,read_exponent]
  exact .andI (tested a _ _ _ _ _ _ _ _ _ _ hp b) (cost _ _)

theorem changed (a : ZB) (r F m : PTm 1) (L R U V : PTm 2) (p P Q h k d x Z C D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (b : Γ ⊢[PRAAx] inputs a p (scalarAt r x) (scalarAt F x) (scalarAt m x)
      (inst2 L p x) (inst2 R p x) h k d x)
    (e : Γ ⊢[PRAAx] identities p (scalarAt F x) (scalarAt m x)
      (element (scalarAt F x) (scalarAt m x) P Q h k d)
      (element (scalarAt F x) (scalarAt m x) (inst2 L p x) (inst2 R p x) h k d) Z C D (inst2 U p x)) :
    Γ ⊢[PRAAx] columns (programs a F m L R U V) p (scalarAt r x) (scalarAt F x) (scalarAt m x)
      P Q h k d one x (exponent a (two*r) p x) := by
  refine .orI₂ ?_
  simp only [programs,TerminalWeightedChange.test,read,read_zero,read_negative,read_exponent]
  exact .andI (tested a _ _ _ _ _ _ _ _ _ _ hp b)
    (.andI (global_factor _ _ _ _ _ _ _ _ _ hp hm b.andE₁ e) (joint_cost _ _))

#print axioms direct
#print axioms changed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedDefault
