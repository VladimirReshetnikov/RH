import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrefixResize
import IPRADerivations.Foundations.BoundedInverseTerms

/-! # A size prefix counts the whole table at the smaller cutoff

Use the two changes of grid as a bounded bijection of intervals.
There is no positivity assumption on the cutoff or on either count. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations

private def resizeOn (E e d D v t : PTm 1) : PTm 2 :=
  resizeIndex (inst1 E (var 1)) (inst1 e (var 1)) (inst1 d (var 1))
    (inst1 D (var 1)) (inst1 v (var 1)) (inst1 t (var 1)) (var 0)

private theorem resizeOn_at (E e d D v t r : PTm 1) :
    inst2 (resizeOn E e d D v t) r (var 0) = resizeIndex E e d D v t r := by
  simp only [inst2,resizeOn,subst_resizeIndex,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {Γ : List (Fm PTm 1)} {E e d D v t : PTm 1}

theorem prefix_count (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ht : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] rowTotal E e d D v t ≐ rowTotal E e d D t t := by
  refine BoundedInverse.card_eq_of_terms (resizeOn E e d D v t) (resizeOn E e d D t v)
    _ _ (var 0) (var 0) ?_ ?_
  · intro r
    simp only [resizeOn_at]
    ipra_enter [hr] with [ord,ht]
    exact resize_down ord ht hr
  · intro s
    simp only [resizeOn_at]
    ipra_enter [hs] with [ord,ht]
    exact resize_up ord ht hs

#print axioms prefix_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
