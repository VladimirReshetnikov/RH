import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.WeightedSelector

/-! # A common threshold for weighted selectors

For L factors with gain G, allow the whole product half of a loss Y.
The test on each factor uses its signed multiplier value W. Neither
its adjusted cost nor the resulting threshold needs to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil subst_zceil zceil_le zceil_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfThreshold (L H F G Y : PTm n) : ZT n :=
  zceil (ZT.ofNat (two*L*H*G) - ZT.ofNat Y) (two*L*H*(two*F))

ipra_subst halfThreshold [subst_zceil,ZT.subst_sub,ZT.subst_ofNat]

/-- Clear the auxiliary factor p before taking the signed ceiling.
The comparison with R no longer involves the clearing factor F. -/
theorem half_threshold_le {p L H F G Y R : PTm n} {E k : ZT n}
    (hp : Γ ⊢[PRAAx] le one p) (hL : Γ ⊢[PRAAx] le one L)
    (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (loss : Γ ⊢[PRAAx] p*Y ≐ two*F*R)
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat H*E) (ZT.ofNat R))
    (bound : Γ ⊢[PRAAx] zle (ZT.ofNat (p*L)*(ZT.ofNat G - ZT.ofNat (two*F)*k))
      (ZT.ofNat F*E)) :
    Γ ⊢[PRAAx] zle (halfThreshold L H F G Y) k := by
  have pos := Common.one_le_mul _ _ (Common.one_le_two_mul L hL) hH
  apply zceil_le _ _ _ (Common.one_le_mul _ _ pos (Common.one_le_two_mul F hF))
  apply IntOrder.zle_scale_cancel hp
  ipra_zle 𝔞 (two*H)*zsl bound + 𝔞 (two*F)*zsl test with natEq loss

/-- A pays for savings, B for offsets, Z for the initial column.
T counts higher columns and V bounds the remaining scaled surcharge. -/
def netPrice (p L μ A B Z T V c : PTm n) (W : ZT n) : ZT n :=
  ZT.ofNat (p*L)*(ZT.ofNat two*(ZT.ofNat c - W) +
    ZT.ofNat μ*(ZT.ofNat (B+Z) - ZT.ofNat A)) + ZT.ofNat (num 3*(L*T+V))

ipra_subst netPrice [ZT.subst_add,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat]

variable {p L F D I C μ G S U T Z A B X V c : PTm n} {W : ZT n}

/-- The rate identity charges the initial column at the same multiplicity
as the offsets. The scale identity combines the two remaining charges
before using the uniform bound on the ratio. -/
theorem net_price_bound {k : ZT n}
    (hD : Γ ⊢[PRAAx] le one D)
    (rate : Γ ⊢[PRAAx] D*μ ≐ two*I)
    (scale : Γ ⊢[PRAAx] p*monus C one ≐ succ I)
    (ratio : Γ ⊢[PRAAx] le (two*succ I) (num 3*D))
    (save : Γ ⊢[PRAAx] le (μ*F*A) S)
    (cost : Γ ⊢[PRAAx] le U (μ*F*B+X))
    (charge : Γ ⊢[PRAAx] le (p*L*D*X) (succ I*two*(F*V)))
    (paid : Γ ⊢[PRAAx] zle (netAllowance D I C (two*F) G S U T Z) (ZT.ofNat (two*F*D)*k)) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (p*L)*(ZT.ofNat G - ZT.ofNat (two*F)*(W+(k - ZT.ofNat c))))
      (ZT.ofNat F*netPrice p L μ A B Z T V c W) := by
  apply IntOrder.zle_scale_cancel hD
  ipra_zle [netAllowance,netPrice]
    𝔞 (p*L)*zsl paid + 𝔞 (p*L*D)*(sl save + sl cost) + sl charge + 𝔞 (F*(L*T+V))*sl ratio
    with 𝔞 (p*L*F*Z)*natEq rate - 𝔞 (two*F*L*T)*natEq scale

/-- The finite price test implies a common threshold even when the
individual allowances, costs and multipliers differ between factors. -/
theorem net_threshold_le {H Y R : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hL : Γ ⊢[PRAAx] le one L)
    (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D)
    (rate : Γ ⊢[PRAAx] D*μ ≐ two*I)
    (scale : Γ ⊢[PRAAx] p*monus C one ≐ succ I)
    (ratio : Γ ⊢[PRAAx] le (two*succ I) (num 3*D))
    (save : Γ ⊢[PRAAx] le (μ*F*A) S)
    (cost : Γ ⊢[PRAAx] le U (μ*F*B+X))
    (charge : Γ ⊢[PRAAx] le (p*L*D*X) (succ I*two*(F*V)))
    (loss : Γ ⊢[PRAAx] p*Y ≐ two*F*R)
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat H*netPrice p L μ A B Z T V c W) (ZT.ofNat R)) :
    Γ ⊢[PRAAx] zle (halfThreshold L H F G Y)
      (W+(zceil (netAllowance D I C (two*F) G S U T Z) (two*F*D) - ZT.ofNat c)) := by
  have pos := Common.one_le_mul _ _ (Common.one_le_two_mul F hF) hD
  exact half_threshold_le hp hL hH hF loss test
    (net_price_bound hD rate scale ratio save cost charge
      (zceil_bounds (netAllowance D I C (two*F) G S U T Z) _ pos).andE₁)

#print axioms half_threshold_le
#print axioms net_price_bound
#print axioms net_threshold_le

end LeanProofs.IPRA.Analysis.GradedExponential
