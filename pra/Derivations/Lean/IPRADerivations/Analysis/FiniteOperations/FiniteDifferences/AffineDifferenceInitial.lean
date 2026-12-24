import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceProgram
import IPRADerivations.Core.MultiSums

/-! # The empty product and the value of an affine product

The zeroth entry starts at one and acquires one affine factor at
each step. All positive differences of the empty product vanish. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open RowVariation (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem initial_high (A B : ZT 2) (d j i y : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] ZT.eq (D A B d zero (succ j) i y) (ZT.ofNat zero) := by
  have bit : Γ ⊢[PRAAx] eqb (succ j) zero ≐ zero :=
    eqb_zero_of_gt (Common.lt_succ_of_le (zero_le j))
  ipra_lc ZT.toZ_eq (D_zero A B d (succ j) i y (Common.succ_le_succ hj)) + natEq bit

theorem initial_step (A B : ZT 2) (d j i y : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] ZT.eq (D A B d zero j (succ i) y)
      (D A B d zero j i y + D A B d zero (succ j) i y) := by
  have h := le_trans hj (le_succ_self d)
  ipra_zlc D_zero A B d j (succ i) y h - D_zero A B d j i y h - initial_high A B d j i y hj

theorem product_zero (A B : ZT 2) (d i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (D A B d zero zero i y) (ZT.ofNat one) := by
  have bit : Γ ⊢[PRAAx] eqb (zero : PTm n) zero ≐ one := eqb_of_eq (.eqRefl _)
  ipra_lc ZT.toZ_eq (D_zero A B d zero i y (zero_le _)) + natEq bit

theorem product_succ (A B : ZT 2) (d k i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (D A B d (succ k) zero i y)
      ((entry A k y + ZT.ofNat i * entry B k y) * D A B d k zero i y) := by
  ipra_zlc [update] D_succ A B d k zero i y (zero_le _)

#print axioms initial_high
#print axioms initial_step
#print axioms product_zero
#print axioms product_succ

end LeanProofs.IPRA.Analysis.AffineDifference
