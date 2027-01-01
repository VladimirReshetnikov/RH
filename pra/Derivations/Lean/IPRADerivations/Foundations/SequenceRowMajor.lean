import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Reading a fixed number of entries from each computed row

Use the requested width for every row, independently of the length
encoded in the row itself. Empty rectangles have empty output. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceRowMajor

open_ipra
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)
open SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body (f : PTm 2) : PTm 2 :=
  let r := fstT (var 1)
  entry (inst2 f (quo (var 0) r) (sndT (var 1))) (rem (var 0) r)

def flat (f : PTm 2) (N r x : PTm n) :=
  sequence (body f) (N*r) (pairT r x)

ipra_subst flat [subst_sequence,PTm.subst_mul,subst_pairT]

theorem flat_length (f : PTm 2) (N r x : PTm n) :
    Γ ⊢[PRAAx] length (flat f N r x) ≐ N*r :=
  sequence_length _ _ _

theorem flat_read (f : PTm 2) (N r x t : PTm n) (ht : Γ ⊢[PRAAx] lt t (N*r)) :
    Γ ⊢[PRAAx] entry (flat f N r x) t ≐ entry (inst2 f (quo t r) x) (rem t r) := by
  ipra_seq ht [body,subst_entry,subst_inst2,quo,rem,subst_ap2]

theorem flat_at (f : PTm 2) (N r x i l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] entry (flat f N r x) (i*r+l) ≐ entry (inst2 f i x) l := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hl)
  have split := div_mod_unique_at pos (congrAdd (mul_comm i r) (.eqRefl l)) hl
  exact (flat_read f N r x _ (Order.mul_add_lt_mul hi hl)).eqTrans
    (entry_congr (congrInst2 f split.andE₁ (.eqRefl x)) split.andE₂)

#print axioms subst_flat
#print axioms flat_length
#print axioms flat_read
#print axioms flat_at

end LeanProofs.IPRA.Foundations.SequenceRowMajor
