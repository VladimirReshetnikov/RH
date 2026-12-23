import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierTransfer

/-! # A common mesh for two rational multipliers

The two rational scalars alone determine a sufficient mesh. The prime
cutoff, signed tables, scales and allowances can all be chosen later.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

def multiplierBudget {n : ℕ} (q r : PTm n) :=
  succ (binaryLength (zabs (numeratorOf q)*denominatorOf q + zabs (numeratorOf r)*denominatorOf r))

variable {Γ : List (Fm PTm 1)}

theorem transfer_meshes (s : Scale) (A B C D : ZB) (E F : PTm 1) {q r M d e : PTm 1}
    (funded : Γ ⊢[PRAAx] le (multiplierBudget q r) M)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] transferMesh s A B q M d E ⋏ transferMesh s C D r M e F := by
  let a := zabs (numeratorOf q)*denominatorOf q
  let b := zabs (numeratorOf r)*denominatorOf r
  have bits : Γ ⊢[PRAAx] le (a+b) (pw two M) :=
    le_trans (binary_length_correct _).andE₁
      (pw_le_pw_exp Common.one_le_two (le_trans (le_succ_self _) funded))
  have room {k : PTm 1} (hk : Γ ⊢[PRAAx] le one k) :
      Γ ⊢[PRAAx] le (a+b) (pw two (M*k)) :=
    le_trans bits (pw_le_pw_exp Common.one_le_two
      (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hk)))
  exact .andI (.orI₂ (le_trans (le_add_right a b) (room hd)))
    (.orI₂ (le_trans (le_add_left b a) (room he)))

#print axioms transfer_meshes

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
