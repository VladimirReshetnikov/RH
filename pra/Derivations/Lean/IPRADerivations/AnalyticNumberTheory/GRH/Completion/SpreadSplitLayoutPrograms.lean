import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWordMotion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLayoutStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDisagreement

/-! Encode the support matrix and its linear functional with a
common parameter. The matrix B represents the functional by
the trace pairing and can have different entries at each place. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def payload (p N s m B z : PTm n) :=
  radixData p m (pairT (pairT N s) (pairT B z))

ipra_subst payload

private def decode (f : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) :=
  let t := sndT (var 1)
  f (fstT (fstT (var 1))) (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t))

def matrixCode (D : PTm 3) : PTm 2 :=
  decode fun p N s _ z => layout D p N s (var 0) z

def formCode (D : PTm 3) : PTm 2 :=
  decode fun p N s B z => tracePair p N s B (layout D p N s (var 0) z)

theorem matrix_code (D : PTm 3) (p N s m B z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (matrixCode D) i (payload p N s m B z) ≐ layout D p N s i z := by
  unfold payload radixData
  ipra_eval [matrixCode,decode,subst_layout]

theorem form_code (D : PTm 3) (p N s m B z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (formCode D) i (payload p N s m B z) ≐
      tracePair p N s B (layout D p N s i z) := by
  unfold payload radixData
  ipra_eval [formCode,decode,subst_tracePair,subst_layout]

theorem scale_step (p u v j t : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (rem (u+j*v) p * t) p ≐ rem (rem (u*t) p + rem (v*t) p * j) p := by
  have pos := Common.pos_of_two_le hp
  refine (rem_mul_congr pos (rem_rem' _ pos) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_add_congr pos (rem_rem' _ pos)
    (rem_mul_congr pos (rem_rem' _ pos) (.eqRefl _))).eqSymm
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

#print axioms matrix_code
#print axioms form_code
#print axioms scale_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
