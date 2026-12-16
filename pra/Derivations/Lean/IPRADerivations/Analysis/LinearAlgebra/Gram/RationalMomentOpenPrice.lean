import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentHalfPower

/-! # Pay the main term and the error at the common half power -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame (levelPower discPower decay extra)
variable {U V : PTm n}

theorem principal_price (x : Cut n)
    (even : Γ ⊢[PRAAx] s.k ≐ two*quo s.k two)
    (hk : Γ ⊢[PRAAx] le one s.k)
    (hx : Γ ⊢[PRAAx] le one x.term) (hi : Γ ⊢[PRAAx] le one x.index)
    (scale : Γ ⊢[PRAAx] le (pw (U*s.P*levelPower s.level x.rank s.f s.k*s.divisor) two)
      (pw s.b (s.k*s.f)*pw (V*s.cost*s.amount) two)) :
    Γ ⊢[PRAAx] le (num 4*(s.divisor*s.P*pw (pw s.level (two*x.rank*s.f)*x.term) s.k)*U)
      (num 4*s.halfPower*(s.cost*s.amount*pw x.index s.k)*(V*discPower x.term (succ s.ρ) s.k)) := by
  have price : Γ ⊢[PRAAx] le (U*s.P*levelPower s.level x.rank s.f s.k*s.divisor)
      (s.halfPower*(V*s.cost*s.amount)) := by
    apply Common.le_of_sq_le
    have e := congrMul (square_half even).eqSymm (.eqRefl (pw (V*s.cost*s.amount) two))
    exact le_congr (Common.pw_two _) (e.eqTrans (by ipra_pow_eq)) scale
  have big : Γ ⊢[PRAAx] le one (extra (succ s.ρ)) :=
    Common.one_le_mul (num 100000) _ (by ipra_le!) (pw_one_le (Common.one_le_succ s.ρ) (num 4))
  have inc : Γ ⊢[PRAAx] le s.k (extra (succ s.ρ)+pred s.k) := by
    have eq := Common.pos_of_one_le hk
    ipra_le! with [big,eq]
  have factors := Common.mul_le_mul (pw_one_le hi s.k) (pw_le_pw_exp hx inc)
  unfold levelPower at price
  unfold discPower
  exact le_congr (by ipra_pow_eq) (by ipra_ring)
    (mul_le_mul_left (num 4) (Common.mul_le_mul price factors))

theorem error_price {G : PTm n} (I : PTm n)
    (hb : Γ ⊢[PRAAx] le one s.b) (hi : Γ ⊢[PRAAx] le one I)
    (limit : Γ ⊢[PRAAx] le G (decay s.b s.k s.f))
    (paid : Γ ⊢[PRAAx] le (s.divisor*s.P) (s.cost*s.amount*decay s.b s.k s.f)) :
    Γ ⊢[PRAAx] le (num 4*(s.divisor*s.P*G)*one)
      (num 4*s.halfPower*(s.cost*s.amount*pw I s.k)*pw (decay s.b s.k s.f) two) := by
  have h : Γ ⊢[PRAAx] le one s.halfPower := pw_one_le hb _
  exact le_congr (by ipra_ring) (by ipra_pow_eq)
    (mul_le_mul_left (num 4) (Common.mul_le_mul (Common.mul_le_mul paid limit)
      (Common.one_le_mul _ _ h (pw_one_le hi s.k))))

#print axioms principal_price
#print axioms error_price

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
