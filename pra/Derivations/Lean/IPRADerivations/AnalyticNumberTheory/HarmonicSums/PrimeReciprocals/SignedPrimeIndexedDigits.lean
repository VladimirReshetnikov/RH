import IPRADerivations.Foundations.PairingEnvelope
import IPRADerivations.Foundations.StrictBinaryLength
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

/-! # A single bound on the digits of a doubly indexed family

Compute the required number of digits outside both indices. This
permits choosing the mesh before using any of its logarithms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.PairingEnvelope (bound_covers)
open LeanProofs.IPRA.Foundations.PairingEnvelope renaming bound → envelopeBound
open LeanProofs.IPRA.Foundations.StrictBinaryLength
  (strictBinaryLength le_two_pow_strictBinaryLength)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} {m n M : PTm 1}

def pairDigits (m n x : PTm 1) :=
  envelopeBound (envelopeBound (strictBinaryLength x) (atIndex n)) m

theorem digits_fit (x : PTm 1) (hm : Γ ⊢[PRAAx] le (pairDigits m n x) M) :
    indexed (indexed Γ m) (atIndex n) ⊢[PRAAx] le x (pw two (atIndex (atIndex M))) := by
  let f := strictBinaryLength x
  let g := envelopeBound f (atIndex n)
  have h : indexed Γ m ⊢[PRAAx] le (atIndex (pairDigits m n x)) (atIndex M) := by
    simpa only [atIndex,scalarAt,subst_le] using at_index m hm
  have e : indexed Γ m ⊢[PRAAx] le g (atIndex M) :=
    le_trans (bound_covers g (index_lt m)) h
  have up : indexed (indexed Γ m) (atIndex n) ⊢[PRAAx] le (atIndex g) (atIndex (atIndex M)) := by
    simpa only [atIndex,scalarAt,subst_le] using at_index (atIndex n) e
  exact le_trans (le_two_pow_strictBinaryLength x)
    (pw_le_pw_exp Common.one_le_two (le_trans (bound_covers f (index_lt (atIndex n))) up))

#print axioms digits_fit

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
