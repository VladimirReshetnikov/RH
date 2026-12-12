import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateMainAmount

/-! Eliminate the full unit column against the two jet rows. Their
difference has the exact sign of a debit. The remaining comparison
also drops the rate, the centre horizon and the near factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDirectionCredit

open_ipra
open FinalLevelTargetPower (levelPower)
open TerminalGainPrice (target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateArchCredit (width rows)
open TerminalSourceCredit (factor)
open TerminalSourceMeshPrice (check)
open TerminalSourceTarget (charge)

variable {Γ : List (Fm PTm 1)}

def divisor (F E m q : PTm 1) := F*F*E*m*q

/-- The only rank-weighted charge is the main amount.
Here S is the far factorial and A, P, Y, X, T are log numerators. -/
def credit (F f E m a k c A P Y W R O q u X T S Δ : PTm 1) :=
  ZT.ofNat (F*F*(S*(E*m*a*(u*X+c*q*T)+q*(R+E*O+two*m*c*a*W))))-
    ZT.ofNat (F*F*(S*(E*m*a*(u*T)+q*(E*m*c*a*Y+E*a*c*P))+q*(m*k*Δ))+
      S*q*(E*f*a*pw A (num 3)))

private def common (f a V H N B : PTm 1) := two*f*a*V*H*N*B

private theorem compare (F f m x b k c A P Y W R J O V H N B S q u X T U Δ : PTm 1)
    (gap : Γ ⊢[PRAAx] levelPower f*U+Δ ≐ S*J) :
    let E := levelPower f
    let a := x*b
    let d := V*(H*(q*(N*B)))
    let w := width F f E m a
    let old := TerminalRateArchCredit.credit b V H (x*B*(N*S)) q u c X T d (k*U) w
      (rows F f E m a k c A P Y W R J O)
    let net := credit F f E m a k c A P Y W R O q u X T S Δ
    Γ ⊢[PRAAx] zle (ZT.ofNat (common f a V H N B)*net) old := by
  intro E a d w old net
  dsimp only [E,a,d,w,old,net,credit,common,TerminalRateArchCredit.credit,rows,width,levelPower] at gap ⊢
  ipra_zle 0 with 𝔞 (two*f*(x*b)*V*H*N*B*(F*F*q*m*k))*natEq gap

private theorem paid (s : SourceData) (r D M L F f E m x b V H N B q : PTm 1)
    (v t net old : ZT 1)
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat (common f (x*b) V H N B)*net) old)
    (h : Γ ⊢[PRAAx] check s r D one (divisor F E m q) M L v t net) :
    Γ ⊢[PRAAx] check s r D one (width F f E m (x*b)*(V*(H*(q*(N*B))))) M L v t old := by
  dsimp only [common,check,target,width,divisor] at h lower ⊢
  ipra_zle 𝔞 (two*f*(x*b)*V*H*N*B)*zsl h + 𝔞 (D*two*r*factor s*charge s)*zsl lower

theorem apply_credit (s : SourceData) (r D M L F f m x b k c A P Y W R J O V H N B S q u X T U Δ : PTm 1)
    (v t : ZT 1) (gap : Γ ⊢[PRAAx] levelPower f*U+Δ ≐ S*J) :
    let E := levelPower f
    let a := x*b
    let d := V*(H*(q*(N*B)))
    let w := width F f E m a
    let old := TerminalRateArchCredit.credit b V H (x*B*(N*S)) q u c X T d (k*U) w
      (rows F f E m a k c A P Y W R J O)
    let net := credit F f E m a k c A P Y W R O q u X T S Δ
    (Γ ⊢[PRAAx] check s r D one (divisor F E m q) M L v t net) →
    (Γ ⊢[PRAAx] check s r D one (w*d) M L v t old) := by
  intro E a d w old net h
  exact paid s r D M L F f E m x b V H N B q v t net old
    (compare F f m x b k c A P Y W R J O V H N B S q u X T U Δ gap) h

#print axioms apply_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDirectionCredit
