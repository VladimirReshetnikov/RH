import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatProjection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatCount
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrefixCount
import IPRADerivations.Foundations.FilteredRetractionTerms

/-! # Counting the size prefix by class and word alone

After changing the cutoff, erasure and restoration of the size
coordinate give inverse maps on the two retained sets. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration

private def eraseOn (e d D v : PTm 1) : PTm 2 :=
  eraseSize (inst1 e (var 1)) (inst1 d (var 1)) (inst1 D (var 1)) (inst1 v (var 1)) (var 0)

private def restoreOn (E e d D v : PTm 1) : PTm 2 :=
  restoreSize (inst1 E (var 1)) (inst1 e (var 1)) (inst1 d (var 1))
    (inst1 D (var 1)) (inst1 v (var 1)) (var 0)

private theorem eraseOn_at (e d D v z : PTm 1) :
    inst2 (eraseOn e d D v) z (var 0) = eraseSize e d D v z := by
  simp only [inst2,eraseOn,subst_eraseSize,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

private theorem restoreOn_at (E e d D v z : PTm 1) :
    inst2 (restoreOn E e d D v) z (var 0) = restoreSize E e d D v z := by
  simp only [inst2,restoreOn,subst_restoreSize,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {Γ : List (Fm PTm 1)} {E e d D v t : PTm 1}

theorem rowTotal_flat (v : PTm 1) (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] rowTotal E e d D v v ≐ flatTotal E e d D v := by
  refine rank_eq_via (F := eraseOn e d D v) (G := restoreOn E e d D v)
    (u := var 0) (v := var 0) ?_ ?_
  · apply retractsVia_of_terms
    intro z
    simp only [eraseOn_at,restoreOn_at]
    ipra_enter [_hz,on] with [ord]
    ipra_rcases erase_size ord ((row_kept _ _ _ _ _ _).iffMp on) as ⟨bound,bit,back⟩
    exact ipra_and [bound,(flat_kept _ _ _ _ _ _).iffMpr bit,back]
  · apply retractsVia_of_terms
    intro z
    simp only [restoreOn_at,eraseOn_at]
    ipra_enter [_hz,on] with [ord]
    ipra_rcases restore_size ord ((flat_kept _ _ _ _ _ _).iffMp on) as ⟨bound,bit,back⟩
    exact ipra_and [bound,(row_kept _ _ _ _ _ _).iffMpr bit,back]

theorem prefix_flat (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ht : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] rowTotal E e d D v t ≐ flatTotal E e d D t :=
  (prefix_count ord ht).eqTrans (rowTotal_flat t ord)

#print axioms rowTotal_flat
#print axioms prefix_flat

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
