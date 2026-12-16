import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationRow

/-! # Exact excess of a local fee over the valuation row

Losing d units in the determinant of the basis costs twice d in the
Gram determinant. The clearing factor is the one from the exact row.
This comparison keeps the mesh and the horizon of that row. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open RationalPrimeValuation (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stack_fee_gap (H S h r m X L : PTm n) (k e t g q d : ZT n)
    (gap : Γ ⊢[PRAAx] ZT.eq q
      (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t+d))) :
    Γ ⊢[PRAAx] ZT.eq (stackFee H S h r m X L k e t g)
      (valuationFee H S h r m X L q + ZT.ofNat (two*H*S)*d) := by
  refine ZT.derive ?_
  unfold stackFee valuationFee
  simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul]
  rw [ZT.toZ_eq gap]
  simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem stack_fee_antitone (H S h r m X L : PTm n) (g k e t K E T : ZT n)
    (gain : Γ ⊢[PRAAx] zle (ZT.ofNat (h*r)*k-e-t) (ZT.ofNat (h*r)*K-E-T)) :
    Γ ⊢[PRAAx] zle (stackFee H S h r m X L K E T g)
      (stackFee H S h r m X L k e t g) := by
  unfold stackFee
  ipra_zle 𝔞 (two*H*S) * zsl gain

variable {Δ : List (Fm PTm 1)}

theorem valuation_row_gap (z : SourceData) (Q h r p : PTm 1) (k e t g d : ZT 1)
    (hp : Δ ⊢[PRAAx] prime p)
    (gap : Δ ⊢[PRAAx] ZT.eq (value p Q)
      (g + ZT.ofNat two*(ZT.ofNat (h*r)*k-e-t+d))) :
    let H := z.baseLogDen*z.baseLogDen
    let S := fact z.far
    Δ ⊢[PRAAx] ZT.eq (stackFee H S h r z.lifts (inst2 (principal z) p (var 0))
      (inst2 z.signed.neg p (var 0)) k e t g)
      ((valuationRow z Q h r).val p (var 0) + ZT.ofNat (two*H*S)*d) := by
  intro H S
  have row := valuation_row_at z Q h r p (var 0) hp
  simp only [valuationAt,at_variable] at row
  refine ZT.derive ?_
  rw [ZT.toZ_add,ZT.toZ_eq row,← ZT.toZ_add]
  exact ZT.toZ_eq (stack_fee_gap _ _ _ _ _ _ _ _ _ _ _ _ _ gap)

#print axioms stack_fee_gap
#print axioms stack_fee_antitone
#print axioms valuation_row_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
