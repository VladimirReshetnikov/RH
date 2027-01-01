import IPRADerivations.Foundations.SequenceRowMajor
import IPRADerivations.Foundations.Table

/-! # Expanding row indices into consecutive addresses

At each position of a rectangular table, replace the list of chosen
row indices by a table of their addresses in a row-major sequence. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceRowMajor

open_ipra
open MasterCertificate (entry subst_entry)
open Table (table table_lookup subst_table cell subst_cell)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def block : PTm 3 :=
  entry (fstT (var 2)) (var 0) * sndT (var 2) + var 1

private def addressBody : PTm 3 :=
  let dims := sndT (var 2)
  let indices := cell (fstT (var 2)) (var 0) (var 1)
  table block (fstT dims) (sndT dims) (pairT indices (sndT dims))

def addresses (B n m s r : PTm k) :=
  table addressBody n m (pairT B (pairT s r))

ipra_subst addresses [subst_table,subst_pairT]

theorem address_at (B n m s r j i a l : PTm k)
    (hj : Γ ⊢[PRAAx] lt j n) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] lt a s) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] cell (entry (entry (addresses B n m s r) j) i) a l ≐
      entry (entry (entry B j) i) a * r + l := by
  have e : Γ ⊢[PRAAx] entry (entry (addresses B n m s r) j) i ≐
      table block s r (pairT (cell B j i) r) := by
    refine (table_lookup _ _ _ _ _ _ hj hi).eqTrans ?_
    ipra_eval! [addressBody,subst_table,subst_cell,subst_pairT]
  ipra_rw [e] using [subst_cell]
  refine (table_lookup _ _ _ _ _ _ ha hl).eqTrans ?_
  ipra_eval! [block,subst_entry,PTm.subst_mul,PTm.subst_add,cell]

#print axioms subst_addresses
#print axioms address_at

end LeanProofs.IPRA.Foundations.SequenceRowMajor
