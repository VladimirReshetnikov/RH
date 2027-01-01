import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.SequenceLookupTactic
import IPRADerivations.Foundations.SequenceComposition

/-! # Reducing the entries after a given prefix modulo a common bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceComposition

open_ipra
open IntervalBranch (below subst_below of_lt of_le)
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def residueBody : PTm 2 :=
  let t := entry (fstT (var 1)) (var 0)
  below (var 0) (fstT (sndT (var 1))) t (rem t (sndT (sndT (var 1))))

def tailResidues (V r k m : PTm n) :=
  sequence residueBody k (pairT V (pairT r m))

ipra_subst tailResidues [subst_sequence]

theorem tailResidues_length (V r k m : PTm n) :
    Γ ⊢[PRAAx] length (tailResidues V r k m) ≐ k :=
  sequence_length _ _ _

theorem tailResidues_at (V r k m j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry (tailResidues V r k m) j ≐ below j r (entry V j) (rem (entry V j) m) := by
  ipra_seq hj [residueBody,subst_below,subst_entry,rem,subst_ap2]

theorem tailResidues_agree {j k K : PTm n} (V r m : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hK : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] entry (tailResidues V r K m) j ≐ entry (tailResidues V r k m) j :=
  (tailResidues_at V r K m j hK).eqTrans (tailResidues_at V r k m j hj).eqSymm

theorem tailResidues_prefix (V r k m j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (tailResidues V r k m) j ≐ entry V j :=
  (tailResidues_at V r k m j hj).eqTrans (of_lt _ _ hr)

theorem tailResidues_lt (V r k m j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (entry (tailResidues V r k m) j) m :=
  lt_congr ((tailResidues_at V r k m j hj).eqTrans (of_le _ _ hr)).eqSymm (.eqRefl _)
    (div_mod_at (Common.pos_of_one_le hm)).andE₂

/-- Modulus one pads the suffix with zeros, including after a second
reduction applied to the whole vector. -/
theorem tailResidues_pad (V r k m j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] entry (tailResidues (tailResidues V r k one) zero k m) j ≐ zero := by
  have e := ((tailResidues_at V r k one j hj).eqTrans (of_le _ _ hr)).eqTrans (Division.rem_by_one _)
  exact ((tailResidues_at _ zero k m j hj).eqTrans (of_le _ _ (zero_le j))).eqTrans
    ((congrAp2 remF e (.eqRefl m)).eqTrans (rem_zero m))

#print axioms tailResidues_pad
#print axioms subst_tailResidues
#print axioms tailResidues_length
#print axioms tailResidues_at
#print axioms tailResidues_agree
#print axioms tailResidues_prefix
#print axioms tailResidues_lt

end LeanProofs.IPRA.Foundations.SequenceComposition
