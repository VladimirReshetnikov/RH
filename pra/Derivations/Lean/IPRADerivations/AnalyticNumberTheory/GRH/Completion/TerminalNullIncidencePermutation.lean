import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidencePair
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! Reindex arbitrary natural sums over sites. The maps only need to be
bounded at live sites, which allows the empty case as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (pw_two_inj prod_pw_two)
open LeanProofs.IPRA.Permutation (invAll retAll FS prod_perm_bounded inst2_FS)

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
  ipra_eval [access,subst_inst2]
  exact congrInst2 f (.eqRefl _) ((congrSnd (snd_pair A (pairT B x))).eqTrans (snd_pair B x))

private theorem sum_sites (f : PTm 2) (A B Q x : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation A B Q) :
    let z := pairT A (pairT B x)
    Γ ⊢[PRAAx] ap2 (sumF (FS f forwardMap)) Q z ≐ ap2 (sumF f) Q z := by
  intro z
  have hr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      lt (inst2 forwardMap (var 0) (Syn.shift z)) (Syn.shift Q)) := by
    ipra_enter [hi] using [z]
    ipra_rw [forward_read]
    exact (perm.andE₁.allOpen.wk.impE hi).andE₁
  have hinv : Γ ⊢[PRAAx] invAll forwardMap reverseMap Q z := by
    unfold invAll
    ipra_enter [hi] using [z]
    ipra_rw [reverse_read,forward_read] using [subst_inst2]
    exact perm.andE₂.allOpen.wk.impE hi
  have hret : Γ ⊢[PRAAx] retAll forwardMap reverseMap Q z := by
    unfold retAll
    ipra_enter [hi] using [z]
    ipra_rw [forward_read,reverse_read] using [subst_inst2]
    exact (perm.andE₁.allOpen.wk.impE hi).andE₂
  have prod := prod_perm_bounded (F := pw two f) hr hinv hret
  have e : FS (pw two f) forwardMap = pw two (FS f forwardMap) := by simp [FS]
  rw [e] at prod
  exact pw_two_inj ((prod_pw_two _ _ _).eqSymm.eqTrans (prod.eqTrans (prod_pw_two _ _ _)))

theorem site_reindex (f g : PTm 2) (A B Q x y : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation A B Q)
    (mapped : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 f (entry (Syn.shift A) (var 0)) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF g) Q y ≐ ap2 (sumF f) Q x := by
  refine .eqTrans ?_ ((sum_sites (access f) A B Q x perm).eqTrans ?_)
  · apply sum_congr_bounded
    ipra_enter [hi]
    rw [inst2_FS]
    ipra_rw [forward_read,access_read] using [subst_inst2]
    exact mapped.allOpen.wk.impE hi
  apply sum_congr_bounded
  ipra_enter [_hi]
  exact access_read _ _ _ _ _

#print axioms site_reindex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
