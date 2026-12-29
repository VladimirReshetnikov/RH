import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameIncidenceRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineDestinations
import IPRADerivations.Foundations.NaturalFiberTests

/-! # Two-step path counts from incidence rows

For a fixed starting vertex j, a form U with U eᵢ = 1 leads to a vertex r(U).
The return count from r(U) to k is read on the slice UZ = 1 of the original
chart g. Grouping forms by r(U) gives the ordinary product of a forward
row and a return column, including multiplicities in the quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations
open NaturalHistogram (routed fiber_dot)
open FamilyComposition (mapFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g r b : PTm 2} {p t i j k m x y z : PTm n}

def forwardData (p t i x : PTm n) := pairT (pw p t) (pairT (formData p t i) x)
def chartCount (g : PTm 2) (p t y k : PTm n) := ap2 (sumF (destinationBit g)) (pw p t) (pairT y k)

ipra_subst forwardData [subst_formData]
ipra_subst chartCount

theorem path_count (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (fixes : Γ ⊢[PRAAx] lineValue g p t i y j)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw p t)) ⟶
      lt (inst2 r (var 0) (Syn.shift x)) (Syn.shift m)))
    (returns : Γ ⊢[PRAAx] formSums (destinationBit g) (mapFamily b r) p t i (pairT y k) (pairT z x)) :
    Γ ⊢[PRAAx] NaturalGram.dot (oB (routed formBit r)) b m (forwardData p t i x) z ≐
      pw p (monus t two) * (eqb j k + chartCount g p t y k) :=
  (NaturalGram.dot_symm _ _ _ _ _).eqTrans ((fiber_dot _ _ _ _ _ _ _ _ fit).eqTrans
    (weighted_form_sums hp ht hi (destinationBit_zero _ _ _) (destinationBit_lineValue _ fixes) returns))

#print axioms path_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
