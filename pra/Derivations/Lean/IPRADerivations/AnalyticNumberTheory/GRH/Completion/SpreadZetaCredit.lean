import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadZetaRank

/-! A finite conductor error allowance for the actual weighted shell count. The principal term cancels on clearing denominators. Half the main term is available for all other errors. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparison (C J q x h L : PTm n) :=
  let F := two*fullCount q x
  let P := principal F (degree x) h L
  let Z := total F (degree x) h L
  le (num 3*(J*P)) (two*(C*P)+two*(J*Z))

theorem spend (C J P Z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] le (num 4) T)
    (err : Γ ⊢[PRAAx] le (T*Z) (succ T*P))
    (cmp : Γ ⊢[PRAAx] le (num 3*(J*P)) (two*(C*P)+two*(J*Z))) :
    Γ ⊢[PRAAx] le J (num 4*C) := by
  have e : Γ ⊢[PRAAx] le (num 4*Z) (num 5*P) := by
    apply Common.mul_cancel_le (le_trans (Common.one_le_succ (num 3)) ht)
    ipra_le 4*sl err + sl ht*𝔞 P
  apply Common.mul_cancel_le hp
  ipra_le 2*sl cmp + 𝔞 J*sl e

theorem credit (C J q x h L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (modulus : Γ ⊢[PRAAx] le q x)
    (hx : Γ ⊢[PRAAx] le (num 243) x)
    (cmp : Γ ⊢[PRAAx] comparison C J q x h L) :
    Γ ⊢[PRAAx] le J (num 4*C) := by
  have cap := ordinary q x h L hq modulus hx
  have tall := le_trans (show Γ ⊢[PRAAx] le (num 4) x by ipra_le! with [hx])
    (amplitude_absorb x)
  exact spend C J _ _ _ cap.andE₁ tall cap.andE₂ cmp

#print axioms spend
#print axioms credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta
