import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateComplement

/-! Cancel the contribution of all units common to the source volume
and the geometry allowance. Only the class-one prime sum, the prime
mesh error, the column bound and the rounding cost need to be paid. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra

variable {Γ : List (Fm PTm 1)}

def primeBalance (K S E F r v m k c H a P Δ ℓ w A M u X T : PTm 1) (b : ZT 1) :=
  let C := S*(M*F)
  let j := succ (two+two+u*(two+two))
  let residual := complementNet K S E F r v m k c H a P zero Δ ℓ w A
  zle (ZT.ofNat E * (ZT.ofNat (K*r)*(b + ZT.ofNat (m*(M*X + F*T))) + ZT.ofNat (C*succ j)))
    (ZT.ofNat M * residual)

theorem cancel_units (K S E F r v m k c H a P U Δ ℓ w A M u X T V : PTm 1) (b x : ZT 1)
    (split : Γ ⊢[PRAAx] m*V ≐ m*(M*(X+k*U)+F*T))
    (net : Γ ⊢[PRAAx] ZT.eq x (complementNet K S E F r v m k c H a P U Δ ℓ w A))
    (pay : Γ ⊢[PRAAx] primeBalance K S E F r v m k c H a P Δ ℓ w A M u X T b) :
    let C := S*(M*F)
    let j := succ (two+two+u*(two+two))
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (S*E*F)*((ZT.ofNat r*b + ZT.ofNat (r*m*V))*ZT.ofNat K + ZT.ofNat (C*succ j)))
      (ZT.ofNat C*x) := by
  intro C j
  dsimp only [primeBalance,complementNet] at pay net
  dsimp only [C,j]
  ipra_zle 𝔞 (S*F)*zsl pay with
    𝔞 (S*(M*F))*ZT.toZ_eq net - 𝔞 (S*E*F*K*r)*natEq split

#print axioms cancel_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
