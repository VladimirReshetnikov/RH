import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet

/-! After removing the rank share of the unit row, charge the remaining copies against the jet term in the archimedean estimate. A signed allowance transfers the other local costs without splitting them prime by prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr)

variable {Γ : List (Fm PTm 1)}

def jetBudget (E F D m k c H a p J u r v ℓ U : PTm 1) (arch allowance : ZT 1) :=
  zle (ZT.ofNat (E*F)*(arch+allowance-ZT.ofNat (perCopy r v ℓ U))+ZT.ofNat (D*u*m*k*J))
    (ZT.ofNat (D*r)*(ZT.ofNat (m*c*H)-ZT.ofNat (E*a*c*p)))

theorem debit_units (E F D m k c H a p J u r v ℓ U S A Y Δ : PTm 1)
    (arch allowance W W' : ZT 1)
    (gap : Γ ⊢[PRAAx] E*Y+Δ ≐ S*J)
    (row : Γ ⊢[PRAAx] ZT.eq W' (ZT.ofNat (A*u*m*k*Y)+W))
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat D*W) (ZT.ofNat (S*A*F)*allowance))
    (budget : Γ ⊢[PRAAx] jetBudget E F D m k c H a p J u r v ℓ U arch allowance) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p (S*A) r v ℓ U arch W' := by
  have unit : Γ ⊢[PRAAx] le (E*Y) (S*J) := le_congr (.eqRefl _) gap (le_add_right _ _)
  unfold jetBudget at budget
  unfold originalNet
  refine PolynomialBisection.zle_congr ?_ rfl
    (show Γ ⊢[PRAAx] zle
      (ZT.ofNat E*(ZT.ofNat (S*A*F)*(arch-ZT.ofNat (perCopy r v ℓ U))+
        ZT.ofNat D*(ZT.ofNat (A*u*m*k*Y)+W))) _ from ?_)
  · simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq row]
  · ipra_zle 𝔞 (S*A)*zsl budget + 𝔞 E*zsl cost + 𝔞 (D*A*u*m*k)*sl unit

#print axioms debit_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
