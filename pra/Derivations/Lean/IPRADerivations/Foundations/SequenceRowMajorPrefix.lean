import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.SequenceRowMajorAddresses

/-! # Expanding row-major addresses only in a prefix

The first n rows contain index tables. Later rows carry auxiliary
data whose original positions and values must be preserved. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceRowMajor

open_ipra
open IntervalBranch (below subst_below of_lt of_le)
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)
open RangeMaximum (maxT subst_maxT le_maxT_l le_maxT_r)
open SequenceComposition (length subst_length)
open Table (cell subst_cell)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixBody : PTm 2 :=
  let rows := sndT (var 1)
  below (var 0) (fstT (var 1)) (entry (fstT rows) (var 0)) (entry (sndT rows) (var 0))

def prefixAddresses (B n m s r : PTm k) :=
  sequence prefixBody (maxT n (length B)) (pairT n (pairT (addresses B n m s r) B))

ipra_subst prefixAddresses [subst_sequence,subst_maxT,subst_length,subst_addresses]

theorem prefixAddresses_length (B n m s r : PTm k) :
    Γ ⊢[PRAAx] length (prefixAddresses B n m s r) ≐ maxT n (length B) :=
  sequence_length _ _ _

private theorem prefixAddress_read (B n m s r j : PTm k) (hj : Γ ⊢[PRAAx] lt j (maxT n (length B))) :
    Γ ⊢[PRAAx] entry (prefixAddresses B n m s r) j ≐
      below j n (entry (addresses B n m s r) j) (entry B j) := by
  ipra_seq hj [prefixBody,subst_below,subst_entry]

theorem prefixAddress_at (B n m s r j i a l : PTm k)
    (hj : Γ ⊢[PRAAx] lt j n) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] lt a s) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] cell (entry (entry (prefixAddresses B n m s r) j) i) a l ≐
      entry (entry (entry B j) i) a * r + l := by
  have e := prefixAddress_read B n m s r j (lt_of_lt_of_le hj (le_maxT_l _ _))
  ipra_rw [e.eqTrans (of_lt _ _ hj)] using [subst_cell,subst_entry]
  exact address_at B n m s r j i a l hj hi ha hl

theorem prefixAddress_tail (B n m s r j : PTm k)
    (hj : Γ ⊢[PRAAx] le n j) (hb : Γ ⊢[PRAAx] lt j (length B)) :
    Γ ⊢[PRAAx] entry (prefixAddresses B n m s r) j ≐ entry B j :=
  (prefixAddress_read B n m s r j (lt_of_lt_of_le hb (le_maxT_r _ _))).eqTrans (of_le _ _ hj)

#print axioms subst_prefixAddresses
#print axioms prefixAddresses_length
#print axioms prefixAddress_read
#print axioms prefixAddress_at
#print axioms prefixAddress_tail

end LeanProofs.IPRA.Foundations.SequenceRowMajor
