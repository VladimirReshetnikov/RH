import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCharacter

/-! # Trace formula for a central weighted sum

The regular kernel carries the coefficient function. The target
representation enters only through the weighted sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args permutation)
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (traceExpansion)
open RationalMatrixAlgebra (matEq)
open RationalMatrixAverages (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c U : PTm 2} {q p d f w m P y : PTm n}

theorem central_expansion (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (eq : Γ ⊢[PRAAx] matEq P (weighted c U (total q p d f) w y m) m m) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] traceExpansion U (action (permutation true)) P (centralKernel c N u w)
      (natCode N) m (one*N) N y (data one N u) :=
  trace_expansion hq hp (central_coefficients hq hp hc) eq

#print axioms central_expansion

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
