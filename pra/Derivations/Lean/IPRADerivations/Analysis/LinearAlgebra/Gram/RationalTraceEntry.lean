import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutEntries
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairInput

/-! # Feeding normalized values to the lattice pair programs

Change only the common metric and the numerator and denominator
of each field term. Keep the integral columns, widths, and index
data that determine the labels and the clearing factor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalMetricGraph (topForm)
open RationalStarAlgebraTraceForm (traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def Side.reprice (x : Side n) (c d : PTm n) : Side n :=
  {x with cut := {x.cut with term := c, minor := d}}

def TracePair.row (s : TracePair n) (x y : Side n) (J l t M N T f k c d c' d' : PTm n) : PairRow n :=
  let h := two*f
  ⟨x.reprice c d, y.reprice c' d', traceForm (topForm s.E s.C h) J l h, l*h, t, M, N, T, f, s.v, k⟩

theorem Side.clearing (x : Side n) {P H U V J O b j t e τ T M N f : PTm n}
    (valid : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f) :
    Γ ⊢[PRAAx] T ≐ x.cut.index*x.cut.weight :=
  valid.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁

#print axioms Side.clearing

end LeanProofs.IPRA.Analysis.PairedDiscriminants
