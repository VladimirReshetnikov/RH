import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedCentral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStandardConjugate

/-! # Removing the orbit representative from listed masses

Use every matrix code at the signature depth once. Conjugation then
preserves the filtered total over each fibre of a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : PTm 2} {p a m h w j : PTm n}

theorem signatureDepth_piece (a m h : PTm n) :
    Γ ⊢[PRAAx] le (a+pieceDepth a) (signatureDepth a m h) :=
  le_trans (add_le_add_right _ (le_add_right a _)) (signatureDepth_ge a m h)

theorem signatureDepth_recovery (a m h : PTm n) :
    Γ ⊢[PRAAx] le (a+(a+pieceDepth a)) (signatureDepth a m h) :=
  le_trans (Order.le_of_eq (IPRA.add_assoc a a (pieceDepth a)).eqSymm)
    (le_trans (add_le_add_right _ (add_le_add_left a (le_add_right a _))) (signatureDepth_ge a m h))

theorem standardMass.listedOrbit (G : PTm 2) (L u R x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] centralUnits W (pw p (signatureDepth a m h)) m w)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (tj : Γ ⊢[PRAAx] frameTest (pieceModulus p a) m m j ≐ one) :
    let N := size (pw p (signatureDepth a m h)) m m
    let v := listedArgs L (readingContext p a m h u R x) w
    let y := pairT (pw p (signatureDepth a m h)) m
    Γ ⊢[PRAAx] standardMass deepLifts (listedWeights G W) p a m N y v (PackedRectangle.orbitMinimum (pieceModulus p a) m j) ≐
      standardMass deepLifts (listedWeights G W) p a m N y v j := by
  have center := listedWeights.central (a := a) (m := m) (h := h) G L u R x hp c
  have eq := standardMass.orbitMinimum (a := a) (s := signatureDepth a m h) hp
    (signatureDepth_piece a m h) center hj tj
  exact eq

#print axioms signatureDepth_piece
#print axioms signatureDepth_recovery
#print axioms standardMass.listedOrbit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
