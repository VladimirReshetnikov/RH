import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Foundations.RuntimePermutationInvolution
import IPRADerivations.Core.SumTactics

/-! # Sum over a permuted table

A left inverse on the live indices suffices. The reverse lookup
need not obey a bound on inputs outside the forward image. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Foundations.PermutationTables

open_ipra
open MasterCertificate (entry subst_entry)
open SequenceEvaluation (applyEntry apply_entry_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution
  (boundedLeftInverse sum_reindex_left_inverse involution_mapped_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def forwardMap : PTm 2 := entry (fstT (var 1)) (var 0)
private def reverseMap : PTm 2 := entry (fstT (sndT (var 1))) (var 0)
private def access (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (sndT (var 1)))

private theorem forward_read (A B x i : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardMap i (pairT A (pairT B x)) ≐ entry A i := by
  ipra_eval [forwardMap]

private theorem reverse_read (A B x i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseMap i (pairT A (pairT B x)) ≐ entry B i := by
  ipra_eval [reverseMap]

private theorem access_read (f : PTm 2) (A B x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (access f) i (pairT A (pairT B x)) ≐ inst2 f i x := by
  ipra_eval! [access,subst_inst2]

theorem reindex_left_inverse (f g : PTm 2) (A B Q x y : PTm n)
    (perm : Γ ⊢[PRAAx] siteMap A B Q)
    (mapped : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 f (entry (Syn.shift A) (var 0)) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF g) Q y ≐ ap2 (sumF f) Q x := by
  let z := pairT A (pairT B x)
  have h : Γ ⊢[PRAAx] boundedLeftInverse forwardMap reverseMap Q z := by
    unfold boundedLeftInverse
    ipra_enter [hi] using [z]
    ipra_rw* [forward_read,reverse_read] using [subst_inst2]
    exact perm.allOpen.wk.impE hi
  refine Prf.eqTrans ?_ ((sum_reindex_left_inverse (access f) _ _ _ _ h).eqTrans ?_)
  · ipra_sum_congr [hi] using [z]
    rw [involution_mapped_at]
    ipra_rw [forward_read,access_read] using [subst_inst2]
    exact mapped.allOpen.wk.impE hi
  · ipra_sum_congr [_hi] using [z]
    exact access_read _ _ _ _ _

theorem site_reindex (f g : PTm 2) (A B Q x y : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation A B Q)
    (mapped : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 f (entry (Syn.shift A) (var 0)) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF g) Q y ≐ ap2 (sumF f) Q x :=
  reindex_left_inverse _ _ _ _ _ _ _ perm.andE₁ mapped

theorem pair_reindex (f g : PTm 2) (A B Q x y z : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation A B Q)
    (mapped : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 f (var 0) (Syn.shift x) + inst2 f (entry (Syn.shift A) (var 0)) (Syn.shift y) ≐
        inst2 g (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) Q x + ap2 (sumF f) Q y ≐ ap2 (sumF g) Q z := by
  have shifted := site_reindex f (applyEntry f) A B Q y (pairT A y) perm (by
    ipra_enter [_hs]
    exact apply_entry_at _ _ _ _)
  refine (congrAdd (.eqRefl _) shifted.eqSymm).eqTrans ?_
  ipra_sum_lin on Q [hs]
  ipra_rw [apply_entry_at]
  exact mapped.allOpen.wk.impE hs

#print axioms reindex_left_inverse
#print axioms site_reindex
#print axioms pair_reindex

end LeanProofs.IPRA.Foundations.PermutationTables
