import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClearing

/-! Cancel the short scalar amounts against the signed gain. Spend
one third of the scalar loss allowance on the change of mesh and
keep the other two thirds, rounded down. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCancellation

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalGainPrice (target)
open TerminalJoinRows (shortPos shortNeg)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (factor)
open TerminalSourceGain (scale)
open TerminalSourceMeshPrice (check)
open TerminalSourceTarget (charge)

variable {Γ : List (Fm PTm 1)}

private theorem halves (a b : PTm 1) :
    ZT.toZ Γ ⟨a,b⟩ = Groth.ι (Q.mk Γ a) - Groth.ι (Q.mk Γ b) := rfl

def keep (E : PTm 1) := quo (two*E) (num 3)

theorem reserve (m Z e V G E : PTm 1)
    (h : Γ ⊢[PRAAx] le (num 3*(m*Z)*e) (V*G*E)) :
    Γ ⊢[PRAAx] le (m*Z*e+V*G*keep E) (V*G*E) := by
  have part : Γ ⊢[PRAAx] le (num 3*keep E) (two*E) :=
    Division.mul_quo_le (Common.succ_pos two)
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) two)
  have paid := mul_le_mul_left (V*G) part
  ipra_le! with [paid,h]

/-- `X,Y` are the original signed scalar amounts, `p,n` the two
corrections, and `A` the contribution of the full unit column. -/
theorem cancel (r D K N b m Z U C V G H X Y E e p n A a l v i T W L : PTm 1)
    (ht : Γ ⊢[PRAAx] T ≐ C*(m*Z)*X) (hw : Γ ⊢[PRAAx] W ≐ C*(m*Z)*Y)
    (hl : Γ ⊢[PRAAx] L ≐ C*E)
    (cleared : Γ ⊢[PRAAx] D*b ≐ K*fact N*C*Z)
    (mesh : Γ ⊢[PRAAx] le (num 3*(m*Z)*e) (V*G*E)) :
    let J := V*K
    let t := completionHeightDifference N b l r v zero L
      (shortPos r zero L W zero a) (shortNeg r T zero) zero zero i
    let t₀ := completionHeightDifference N b l r v zero L
      (a+r*C*keep E) zero zero zero i
    let g := ZT.ofNat (b*(V*G*X+V*H*p)+J*A)-ZT.ofNat (b*(V*G*Y+V*H*n+e))
    let g₀ := ZT.ofNat (b*(V*H*p)+J*A)-ZT.ofNat (b*(V*H*n))
    Γ ⊢[PRAAx] zle (ZT.ofNat (J*(two*fact N*(U*U))*G)*(t₀-t))
      (ZT.ofNat (D*(two*r)*(U*U*m))*(g-g₀)) := by
  intro J t t₀ g g₀
  have room := reserve m Z e V G E mesh
  ipra_zle [t,t₀,g,g₀,J,completionHeightDifference,shortPos,shortNeg,halves]
    𝔞 (two*r*U*U*K*fact N*C)*sl room with
    𝔞 (two*r*U*U*m)*(𝔞 (V*G*X)-𝔞 (V*G*Y)-𝔞 e)*natEq cleared +
    𝔞 (V*K*two*fact N*U*U*G*r)*(natEq hw + natEq hl - natEq ht)

theorem restore (s : SourceData) (r D J M L : PTm 1) (v t g t₀ g₀ : ZT 1)
    (h : Γ ⊢[PRAAx] check s r D one J M L v t₀ g₀)
    (shift : Γ ⊢[PRAAx] zle (ZT.ofNat (J*scale s*fact L)*(t₀-t))
      (ZT.ofNat (D*(two*r)*charge s)*(g-g₀))) :
    Γ ⊢[PRAAx] check s r D one J M L v t g := by
  dsimp only [check,target] at h ⊢
  ipra_zle zsl h + 𝔞 (factor s)*zsl shift

#print axioms cancel
#print axioms restore

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCancellation
