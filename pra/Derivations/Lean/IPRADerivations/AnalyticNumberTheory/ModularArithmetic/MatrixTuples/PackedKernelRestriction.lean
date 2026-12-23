import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelSpan
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnRead

/-! # Restriction of an intertwining operator to the kernel

A basis of the kernel gives coordinates for every matrix killed on the
left. When Y intertwines U and W, each column of UV is again killed by Y.
This gives a concrete action on the kernel with no choice of complement. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (coef_congr coef_zero_word)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m l k d Y U W V X C : PTm n}

theorem kernel_column (hp : Γ ⊢[PRAAx] le one p)
    (kill : Γ ⊢[PRAAx] mul p m l d Y X ≐ zero) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] mul p m l one Y (column p l X j) ≐ zero :=
  (column_mul _ _ _ _ hp hj).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) kill (.eqRefl _)).eqTrans (coef_zero_word (pw_one_le hp m) j))

theorem maximalKernel_matrix (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] maximalKernel p m l k Y V)
    (hx : Γ ⊢[PRAAx] lt X (size p l d)) (kill : Γ ⊢[PRAAx] mul p m l d Y X ≐ zero) :
    Γ ⊢[PRAAx] mul p l k d V (mul p k l d (frameInverse p l k V) X) ≐ X := by
  have u := le_trans Common.one_le_two hp.andE₁
  refine ext u (mul_lt _ _ _ _ _ u) hx ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,u,h,kill] using [subst_maximalKernel,subst_entry,subst_mul,subst_frameInverse]
  have a := maximalKernel_spans hp h (column_size _ _ _ u) (kernel_column u kill hj)
  have b := (column_mul _ _ _ _ u hj).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (column_mul _ _ _ _ u hj)).eqTrans a)
  exact (column_at _ _ u hi).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) b (.eqRefl _)).eqTrans (column_at _ _ u hi))

theorem intertwines_kernel (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (kill : Γ ⊢[PRAAx] mul p m l k Y V ≐ zero) :
    Γ ⊢[PRAAx] mul p m l k Y (mul p l l k U V) ≐ zero :=
  (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans ((mul_eq _ _ _ _ e.eqSymm (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ hp).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) kill).eqTrans (mul_zero _ _ _ _ hp))))

def kernelAction (p m l Y U : PTm n) :=
  let k := nullity p m l Y
  let V := kernelBasis p m l Y
  mul p k l k (frameInverse p l k V) (mul p l l k U V)

ipra_subst kernelAction [subst_mul,subst_frameInverse,subst_nullity,subst_kernelBasis]

theorem kernelAction_spec (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U) :
    let k := nullity p m l Y
    let V := kernelBasis p m l Y
    Γ ⊢[PRAAx] mul p l l k U V ≐ mul p l k k V (kernelAction p m l Y U) := by
  have u := le_trans Common.one_le_two hp.andE₁
  have h := nullity_spec m l Y hp.andE₁
  exact (maximalKernel_matrix hp h (mul_lt _ _ _ _ _ u)
    (intertwines_kernel u e h.andE₁.andE₂.andE₂)).eqSymm

theorem kernelAction_full (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] companion p d C)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (full : Γ ⊢[PRAAx] homCount p l d U C ≐ pw p l) :
    let k := nullity p m l Y
    Γ ⊢[PRAAx] homCount p k d (kernelAction p m l Y U) C ≐ pw p k :=
  companion_restrict hp hd hc
    (frameInverse_spec (nullity_spec m l Y hp.andE₁).andE₁.andE₂.andE₁).andE₂
    (kernelAction_spec hp e) full

#print axioms maximalKernel_matrix
#print axioms kernelAction_spec
#print axioms kernelAction_full

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
