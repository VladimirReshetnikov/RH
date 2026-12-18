import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.SequenceComposition

/-! # Extend an index table by the identity

The first k entries of a table of length N read a given list of indices.
The other entries fix their positions. The readback lemmas also apply
when N cuts the first list short. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceComposition

open_ipra exports
open MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A k N i : PTm n}

private def indexBody : PTm 2 :=
  let b := sg (monus (sndT (var 1)) (var 0))
  b * entry (fstT (var 1)) (var 0) + monus one b * var 0

def extendByIdentity (A k N : PTm n) := sequence indexBody N (pairT A k)

ipra_subst extendByIdentity

theorem extend_length (A k N : PTm n) :
    Γ ⊢[PRAAx] length (extendByIdentity A k N) ≐ N := sequence_length _ _ _

private theorem extend_at (A k : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (extendByIdentity A k N) i ≐
      sg (monus k i) * entry A i + monus one (sg (monus k i)) * i := by
  refine (sequence_decode indexBody (x := pairT A k) hi).eqTrans ?_
  ipra_eval [indexBody,sg]

theorem extend_before (A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (extendByIdentity A k N) i ≐ entry A i := by
  refine (extend_at A k hi).eqTrans ?_
  ipra_rw [sg_lt hk,monus_self one]
  ipra_ring

theorem extend_after (A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] entry (extendByIdentity A k N) i ≐ i := by
  refine (extend_at A k hi).eqTrans ?_
  ipra_rw [sg_le hk,monus_zero one]
  ipra_ring

#print axioms extend_before
#print axioms extend_after

end LeanProofs.IPRA.Foundations.SequenceComposition
