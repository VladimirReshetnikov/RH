import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeResidualRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantPrices

/-! # Three explicit signed prices for the inverse terms

Round down the norm, projection and pairing allowances separately.
The comparison loses at most three units per copy. All finite charges
are already in the original row, so the three new rows have zero
finite total. The norm allowance may be negative. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds)
open SignedPrimeHeight (Scale balancedBudget signedFamily signed_arch signed_floor_each
  signed_total total total_combine)

variable {Γ : List (Fm PTm 1)} (s : Scale) (β J Y : PTm 1)

def floors : ResidualRows :=
  let price := fun (H : ZT 1) => signedFamily (zfloor (ZT.ofNat s.K*H) (s.U*s.F))
  ⟨price (ZT.ofNat β-ZT.ofNat J),price (ZT.ofNat β),price (ZT.ofNat (two*β+Y))⟩

theorem floor_tests (n : PTm 1) (hT : Γ ⊢[PRAAx] le one (s.U*s.F)) :
    Γ ⊢[PRAAx] (floors s β J Y).tests s n β J Y :=
  .andI (signed_floor_each s n _ hT)
    (.andI (signed_floor_each s n _ hT) (signed_floor_each s n _ hT))

theorem floor_total (n : PTm 1) :
    ZT.toZ Γ (total s ((floors s β J Y).primeSum n)) = 0 := by
  simp only [primeSum,floors,ZT.toZ_eq (total_combine _ _ _ _),ZT.toZ_add,ZT.toZ_mul,
    signed_total]
  ring

theorem floor_allowance (n : PTm 1) (hT : Γ ⊢[PRAAx] le one (s.U*s.F)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (s.K*(two*n))*(ZT.ofNat (num 4*β+Y)-ZT.ofNat J))
      (ZT.ofNat (s.U*s.F)*((floors s β J Y).realSum n + ZT.ofNat (num 3*(two*n)))) := by
  have low (H : ZT 1) := (zfloor_bounds (ZT.ofNat s.K*H) (s.U*s.F) hT).andE₂
  ipra_zle [realSum,floors,signed_arch,two]
    𝔞 (two*n)*(zsl (low (ZT.ofNat β-ZT.ofNat J)) + zsl (low (ZT.ofNat β)) +
      zsl (low (ZT.ofNat (two*β+Y))) + sl (zero_le (num 3)))

/-- A single comparison before choosing any inverse rows. -/
def comparison (n v : PTm 1) (a : ZT 1) (R : ZB) (H : ZT 1) :=
  let T := s.U*s.F
  let k := two*n
  zle (ZT.ofNat (T*s.c)*a + ZT.ofNat (s.K*s.U)*total s R + ZT.ofNat (num 3*T*s.c*v*k))
    (ZT.ofNat (s.K*s.c)*(H + ZT.ofNat (v*k)*(ZT.ofNat (num 4*β+Y)-ZT.ofNat J)))

theorem floor_balance (n v : PTm 1) (a : ZT 1) (R : ZB) (H : ZT 1)
    (hT : Γ ⊢[PRAAx] le one (s.U*s.F)) (pay : Γ ⊢[PRAAx] comparison s β J Y n v a R H) :
    let A := floors s β J Y
    Γ ⊢[PRAAx] balancedBudget s (a-ZT.ofNat v*A.realSum n) R (A.primeSum n) v H := by
  intro A
  have low := floor_allowance s β J Y n hT
  ipra_zle [balancedBudget,comparison,A,floor_total] zsl pay + 𝔞 (s.c*v)*zsl low

#print axioms floor_tests
#print axioms floor_total
#print axioms floor_allowance
#print axioms floor_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.ResidualRows
