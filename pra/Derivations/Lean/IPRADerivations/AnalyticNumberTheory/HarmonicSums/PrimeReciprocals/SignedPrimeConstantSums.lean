import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantRatios
import IPRADerivations.Foundations.SignedIncidence

/-! # Exact sums for a constant family of signed heights

A family of m entries priced at J with scale K contributes m K J
at the real place. Its signed finite sum vanishes at every index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedIncidence (constant_sum)
open GRH.TerminalEmbeddingSource (fees_at)
open GRH.TerminalGainFold (weighted)

variable {n : ℕ} {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm n)}

theorem constant_arch (K J m : PTm 1) :
    ZT.toZ Γ ((constantFamily K J).archSum m) = ZT.toZ Γ (ZT.ofNat (m*(K*J))) := by
  unfold Family.archSum
  refine (constant_sum (K := ZT.ofNat (K*J)) ?_).trans ?_
  · refine .allI (.impI ?_)
    simp only [constantFamily,ZB.val,ZB.ofNat,inst2_shift_var,ZT.subst_ofNat]
    exact ZT.derive rfl
  · simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul]

theorem constant_fees (K J m : PTm 1) (p x : PTm n) :
    ZT.toZ Δ (((constantFamily K J).feeSum m).val p x) = 0 := by
  simp only [Family.feeSum,fees_at,GRH.TerminalEmbeddingMean.total,constantFamily,
    weighted,ZB.ofNat,ZB.toZ_sum,sub_self]

#print axioms constant_arch
#print axioms constant_fees

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
