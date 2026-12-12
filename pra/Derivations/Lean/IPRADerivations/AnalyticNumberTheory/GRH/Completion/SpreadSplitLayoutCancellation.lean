import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutForms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTallyLevel

/-! The support sum now cancels on every failed test for any
addressed matrix layout. The translations use the exact
number of words in the level comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (support dimension upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem layout_direction (D : PTm 3) (X : PTm 2) (p N s m B z d g k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] lt k (pw p m)) :
    Γ ⊢[PRAAx] direction (matrixCode D) (formCode D) X advance retreat p N s (pw p m)
      (payload p N s m B z) d g k := by
  unfold direction along
  refine .andI (word_motions _ _ _ _ hp) ?_
  ipra_enter [hi,hj] with [hp,hk] using [subst_linearAt,subst_payload]
  exact layout_linear _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi hk

theorem layout_complete (D : PTm 3) (X : PTm 2) (p N s m B z R G : PTm n)
    (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] complete (matrixCode D) (formCode D) X (pw p m) G R
      (data p N s (payload p N s m B z)) := by
  refine complete_of_translations _ _ _ advance retreat _ _ _ _ _ _ _ f ?_
  have hp := f.andE₁
  unfold translations directions
  ipra_enter [hd,hg,hk] with [hp] using [subst_direction,subst_payload]
  exact layout_direction _ _ _ _ _ _ _ _ _ _ _ hp hk

theorem support_complete (D : PTm 3) (X : PTm 2) (p r k s B z R G : PTm n)
    (pr : Γ ⊢[PRAAx] Primes.prime p) :
    let N := dimension r k
    let w := payload p N s (upper r k*s) B z
    Γ ⊢[PRAAx] complete (matrixCode D) (formCode D) X (support p r k s) G R (data p N s w) := by
  intro N w
  have hn : Γ ⊢[PRAAx] le one N := by unfold N dimension; ipra_le!
  unfold support
  ipra_rw [pw_pow] using [subst_complete]
  exact layout_complete _ _ _ _ _ _ _ _ _ _ (.andI pr.andE₁ (.andI hn pr))

#print axioms layout_complete
#print axioms support_complete

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
