import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateResidual

/-! Replace the signed centre correction by the actual archimedean
price. The cleared row contribution retains the marked-place and
uniform-unit factors of the original determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateArchCredit

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_scale_cancel)
open TerminalGainPrice (target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (factor)
open TerminalSourceMeshPrice (check)
open TerminalSourceTarget (charge)

variable {Γ : List (Fm PTm 1)}

def width (F f E m a : PTm 1) := two*(F*F)*f*E*m*a

def rows (F f E m a k c A P Y W R J O : PTm 1) :=
  ZT.ofNat (two*(F*F)*(f*R+f*E*O+E*m*c*a*W))-
    ZT.ofNat (two*(F*F)*(f*m*k*J+f*E*m*c*a*Y+f*E*a*c*P)+two*(E*f)*(f*a*pw A (num 3)))

/-- `U` is the full unit column including its rank multiplier.
The two scalar logarithms `X,N` read the near and far cutoff. -/
def credit (b V H h q u c X N d U w : PTm 1) (z : ZT 1) :=
  let plain := ZT.ofNat (b*(V*H*(h*(u*X+c*q*N)))+d*U)-ZT.ofNat (b*(V*H*(h*(u*N))))
  ZT.ofNat w*plain+ZT.ofNat (b*V*H*h*q)*z

theorem lower (F f E m a k c A P Y W R J O b V H h q u X N d U cp cn : PTm 1)
    (price : Γ ⊢[PRAAx] le (two*(F*F)*(f*R+f*E*O+E*m*c*a*W+f*E*m*c*a*cn))
      (two*(F*F)*(f*m*k*J+f*E*m*c*a*(Y+cp)+f*E*a*c*P)+two*(E*f)*(f*a*pw A (num 3)))) :
    let w := width F f E m a
    let z := rows F f E m a k c A P Y W R J O
    let g := ZT.ofNat (b*(V*H*(h*(u*X+c*q*(N+cp))))+d*U)-
      ZT.ofNat (b*(V*H*(h*(u*N+c*q*cn))))
    Γ ⊢[PRAAx] zle (credit b V H h q u c X N d U w z) (ZT.ofNat w*g) := by
  intro w z g
  dsimp only [credit,w,z,g,rows,width]
  ipra_zle 𝔞 (b*V*H*h*q)*sl price

theorem apply_credit (s : SourceData) (r D d M L w : PTm 1) (v t g g₀ : ZT 1)
    (positive : Γ ⊢[PRAAx] le one w)
    (bound : Γ ⊢[PRAAx] zle g₀ (ZT.ofNat w*g))
    (paid : Γ ⊢[PRAAx] check s r D one (w*d) M L v t g₀) :
    Γ ⊢[PRAAx] check s r D one d M L v t g := by
  dsimp only [check,target] at paid ⊢
  apply zle_scale_cancel positive
  ipra_zle zsl paid + 𝔞 (D*two*r*factor s*charge s)*zsl bound

#print axioms lower
#print axioms apply_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateArchCredit
