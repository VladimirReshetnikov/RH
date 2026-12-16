import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPoolValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCoordinateRow

/-! # A local fee bound before selecting the short columns

The shift and clearing allowance can be chosen at each prime on the
whole input pool. The selection itself stays fixed over the rationals.
Only the local fee is bounded here. The mesh and horizon still depend
on the determinant of the completed selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open RationalPrimeValuation (value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (selectedRank selectedBlock poolGain pool_gain_le_value)
open RationalLocalOptimalCarry (optCarryCost)

variable {Γ : List (Fm PTm 1)}

def poolFee (z : SourceData) (p H m h r e : PTm 1) (b : ZT 1) :=
  let Z := z.baseLogDen
  valuationFee (Z*Z) (fact z.far) h r z.lifts (inst2 (principal z) p (var 0))
    (inst2 z.signed.neg p (var 0)) (value p (determinant H m) +
      ZT.ofNat two*(ZT.ofNat (h*r)*b - ZT.ofNat e))

theorem coordinate_le_pool_fee (z : SourceData) (p H W m k h r e : PTm 1) (b : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p) (sym : Γ ⊢[PRAAx] symmetric H m)
    (piv : Γ ⊢[PRAAx] positivePivots H m)
    (enough : Γ ⊢[PRAAx] le (h*r) (selectedRank H W m k))
    (cost : Γ ⊢[PRAAx] le (optCarryCost p W m k b) e) :
    Γ ⊢[PRAAx] zle
      ((coordinateRow z H (selectedBlock H W m k (h*r)) m h r).val p (var 0))
      (poolFee z p H m h r e b) := by
  have gain := pool_gain_le_value p H W m k (h*r) b hp sym piv enough
  unfold poolGain at gain
  rw [coordinate_row_at]
  unfold poolFee valuationFee
  ipra_zle 𝔞 (two*(z.baseLogDen*z.baseLogDen)*fact z.far) * (zsl gain + sl cost)

#print axioms coordinate_le_pool_fee

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
