import IPRADerivations.Foundations.KroneckerSubstitution
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Products of the entries of a coded sequence -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Foundations.SequenceProducts

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entryProduct (Z m : PTm n) := ap2 (prodF degreeBody) m Z
ipra_subst entryProduct

theorem entry_product_succ (Z i : PTm n) :
    Γ ⊢[PRAAx] entryProduct Z (succ i) ≐ entryProduct Z i * entry Z i := by
  simpa only [entryProduct,degree_body_at] using SumTactics.prod_succ' (Γ := Γ) degreeBody i Z

theorem entry_product_mul (A B E m : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ entry (Syn.shift A) (var 0) ≐
      entry (Syn.shift B) (var 0) * entry (Syn.shift E) (var 0))) :
    Γ ⊢[PRAAx] entryProduct A m ≐ entryProduct B m * entryProduct E m := by
  ipra_induct_upto m using [subst_entryProduct]
  · unfold entryProduct
    ipra_rw [prod_zero,prod_zero,prod_zero,one_mul]
  · ipra_step [ih,hi] using [subst_entryProduct]
    have next := h.allOpen.wk.wk.impE hi
    simp only [Syn.shift] at next
    ipra_rw [entry_product_succ,entry_product_succ,entry_product_succ,ih,next]
    ipra_ring

theorem entry_nonzero (X m i : PTm n) (live : Γ ⊢[PRAAx] neg (entryProduct X m ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] neg (entry X i ≐ zero) := by
  ipra_enter [z] with [live,hi]
  refine live.impE (prod_zero_of degreeBody hi ?_)
  rw [degree_body_at]
  exact z

#print axioms entry_product_succ
#print axioms entry_product_mul
#print axioms entry_nonzero

end LeanProofs.IPRA.Foundations.SequenceProducts
