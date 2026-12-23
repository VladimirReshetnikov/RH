import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneMarks
import IPRADerivations.Foundations.PermutationBitSplit

/-! # Equal halves of the class-one units

A permutation preserves the residue test and exchanges the bits
on class one. The mark table may be arbitrary outside that class.
The total is measured in the original residue range, even though
the permutation acts on the shorter list of units. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationTables (siteMap flip_mask equal_partition)
open ReducedResidues (label subst_label)
open ResidueMasks (classOneMask subst_classOneMask)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exchanges (q D M A s : PTm n) : Fm PTm n :=
  let t := entry A s
  let w := classOneMask q (label D s)
  w ≐ classOneMask q (label D t) ⋏ (w ≐ one ⟶ entry M s + entry M t ≐ one)
ipra_subst exchanges [subst_classOneMask,subst_label,subst_entry]

theorem count_halves (q D M A B : PTm n)
    (perm : Γ ⊢[PRAAx] siteMap A B (phi D))
    (swap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (phi (Syn.shift D)) ⟶
      exchanges (Syn.shift q) (Syn.shift D) (Syn.shift M) (Syn.shift A) (var 0))) :
    Γ ⊢[PRAAx] markedCount q D M ≐ liveCount q D M ⋏
      two*markedCount q D M ≐ ap2 (sumF ClassOneCount.body) D (pairT q D) := by
  let z := pairT q (pairT D M)
  refine equal_partition markedBody liveBody A B (phi D) z z _ perm (count_partition q D M) ?_
  ipra_enter [hs] using [z,phi]
  have pair := swap.allOpen.wk.impE hs
  ipra_rw [marked_at,live_at]
  exact flip_mask (Common.eqb_zero_or_one _ _) pair.andE₁ pair.andE₂

#print axioms subst_exchanges
#print axioms count_halves

end LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks
