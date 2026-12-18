import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPairSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLayoutStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutPrograms

/-! Parametrize the dual list by adding a variable matrix to the
tuple B defining the support functional. The free entries are
specified by a second layout, with its own word length. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args)
open SpreadClassMass (unitPhase subst_unitPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualCode (J : PTm 3) : PTm 2 :=
  let t := sndT (var 1)
  let p := fstT (fstT (var 1))
  let N := fstT (fstT t)
  let s := sndT (fstT t)
  let B := fstT (sndT t)
  let z := sndT (sndT t)
  addTuples p N s B (layout J p N s (var 0) z)

def dualValue (J : PTm 3) (p N s a B z i : PTm n) :=
  rem (tracePair p N s a B + tracePair p N s a (layout J p N s i z)) p

ipra_subst dualValue [rem,subst_ap2]

theorem dual_code (J : PTm 3) (p N s m B z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (dualCode J) i (payload p N s m B z) ≐
      addTuples p N s B (layout J p N s i z) := by
  unfold payload radixData
  ipra_eval [dualCode,subst_addTuples,subst_layout]

theorem dual_probe (J : PTm 3) (p N s m a B z i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] inst2 (probe (dualCode J)) i (pairT (args p N s a) (payload p N s m B z)) ≐
      unitPhase p zero (dualValue J p N s a B z i) := by
  have e := (cyclic p N s (inst2 (dualCode J) i (payload p N s m B z)) a hp).eqTrans
    ((pair_congr p N s (.eqRefl a) (dual_code J p N s m B z i)).eqTrans (pair_sum _ _ _ _ _ _ hp))
  refine (probe_at _ _ _ _ _ _ _).eqTrans ?_
  unfold dualValue
  ipra_rw [e] using [subst_unitPhase]

theorem dual_step (J : PTm 3) (p N s q a B z i k j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (pw p q)) (hk : Γ ⊢[PRAAx] lt k (pw p q)) :
    Γ ⊢[PRAAx] dualValue J p N s a B z (step p q i k j) ≐
      rem (dualValue J p N s a B z i + tracePair p N s a (layout J p N s k z) * j) p := by
  refine (congrAp2 remF (congrAdd (.eqRefl _) (layout_pair J p N s q a i k z j hp hi hk)) (.eqRefl _)).eqTrans ?_
  exact offset_step _ _ _ _ _ hp

#print axioms dual_code
#print axioms dual_probe
#print axioms dual_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
