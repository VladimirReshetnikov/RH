import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortBlock

/-! # The local contribution of the short columns alone

Taking the identity as the row system needs no denominator clearing.
The valuation of the row lattice of V bounds the gain on its coordinate
completion at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalDivision (rationalEq_trans)
open RationalPrimeValuation (congr_value)
open RationalPrimeValuationOrder (value_one integral_ratio_zero)
open RationalLocalLattice (hasFullColRank rowLatticeVal rowLatticeVal_le_of_integral_comb)
open RationalLocalInversion (integralRect_scaleMat)
open RationalLocalOptimalCarry (rowLatticeVal_congr_matEq)
open RationalOrthogonalBasis (completeBasis completeBasisGain completeBasis_rank_eq_m)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open PolynomialBisection (zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem identity_rows (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (identityMat N) N N ⋏
      zle (rowLatticeVal p (identityMat N) N N) (ZT.ofNat zero) := by
  let I := identityMat N
  have unit := value_one p hp
  have det := congr_value p _ _ hp unit.andE₁ (rationalEq_trans
    (determinant_congr_matEq _ _ N (matMul_id_left I N N)) (determinant_identityMat N))
  have test := rowLatticeVal_le_of_integral_comb p I I N N hp (le_refl N)
    (integralRect_identityMat p N hp) det.andE₁
  exact .andI test.andE₁ (zle_congr rfl
    ((ZT.toZ_eq det.andE₂).trans (ZT.toZ_eq unit.andE₂)) test.andE₂)

theorem coordinate_gain (p H V N u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric H N)
    (piv : Γ ⊢[PRAAx] positivePivots H N)
    (short : Γ ⊢[PRAAx] positivePivots (metricGram H V N u) u) :
    let B := completeBasis H V N u
    let c := completeBasisGain H V N u
    let I := identityMat N
    Γ ⊢[PRAAx] hasFullColRank p V N u ⋏
      zle (rowLatticeVal p V N u) (gramGain p I B N u c (bestShift p I B N u c)) := by
  intro B c I
  have rows := identity_rows p N hp
  have clear := integralRect_scaleMat _ _ _ _ _ hp (integral_ratio_zero p zero hp)
    (integralRect_identityMat p N hp)
  have gain := completed_gain p H V I N N u zero hp (le_refl N) rows.andE₁ sym piv short clear
  have dim := (completeBasis_rank_eq_m H V N u sym piv short).andE₂.andE₁
  have size := le_congr (.eqRefl _) dim.eqSymm (le_add_right u c)
  have same := rowLatticeVal_congr_matEq _ _ _ _ _ hp size (matMul_id_left V N u) gain.andE₁
  refine .andI same.andE₁ (zle_congr (ZT.toZ_eq same.andE₂) rfl ?_)
  have bound := gain.andE₂
  unfold shortGain at bound
  ipra_zle zsl bound + zsl rows.andE₂

#print axioms identity_rows
#print axioms coordinate_gain

end LeanProofs.IPRA.Analysis.RationalGramDefect
