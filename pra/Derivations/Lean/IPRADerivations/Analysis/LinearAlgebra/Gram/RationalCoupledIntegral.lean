import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Integral coupled frames

Both off-diagonal corners are zero extensions of the negative
scalar border. Only the two diagonal frames need integrality hypotheses. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalCoupled (coupled corner)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_hcat integer_vcat integer_zero integer_neg integer_border)
open RationalStarAlgebraTraceForm (starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M P X Y D b p h t : PTm n}

namespace RationalCoupled

theorem integer_corner (dim : Γ ⊢[PRAAx] b ≐ p+h) (hd : Γ ⊢[PRAAx] integerMatrix D h) :
    Γ ⊢[PRAAx] integerMatrix (corner D p h) b := by
  ipra_rw [dim] using [subst_integerMatrix]
  exact integer_hcat (integer_zero (p+h) p) (integer_vcat (integer_zero p h) hd)

theorem integer_coupled (im : Γ ⊢[PRAAx] integerMatrix M b) (ix : Γ ⊢[PRAAx] integerMatrix X b)
    (iy : Γ ⊢[PRAAx] integerMatrix Y b) (ip : Γ ⊢[PRAAx] integerMatrix P b) :
    Γ ⊢[PRAAx] integerMatrix (coupled M X Y P b) (b+b) :=
  integer_vcat (integer_hcat im ix) (integer_hcat iy ip)

end RationalCoupled

namespace PairedDiscriminants.TracePair

theorem coupled_integral (s : TracePair n) (N : PTm n)
    (im : Γ ⊢[PRAAx] integerMatrix M ((t+one)*h))
    (ip : Γ ⊢[PRAAx] integerMatrix (starAdjoint (s.trace h) M (t+one) (t+one) h) ((t+one)*h)) :
    let b := (t+one)*h
    Γ ⊢[PRAAx] integerMatrix (s.coupledFrame h N M t) (b+b) := by
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have ix := RationalCoupled.integer_corner dim (integer_neg (integer_border N h))
  exact RationalCoupled.integer_coupled im ix ix ip

#print axioms coupled_integral

end PairedDiscriminants.TracePair
end LeanProofs.IPRA.Analysis
