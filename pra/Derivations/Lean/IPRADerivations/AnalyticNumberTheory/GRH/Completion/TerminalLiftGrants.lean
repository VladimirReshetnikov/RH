import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMargin

/-! Reserve separate source and restriction terms. The latter may
be negative, so take the signed floor plus one. Both cover their
real target exponents and their sum fits below the x^69 threshold. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftGrants

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open TerminalGainRounding (floor floor_bounds)
open TerminalLiftRateChoice (room margin)
open TerminalRateBudget (scale scale_positive)

variable {Γ : List (Fm PTm 1)}

def source (x J : PTm 1) := ZT.ofNat (J*pw x (num 68))

def size (x k f F P E debit J : PTm 1) :=
  ZT.ofNat J*(ZT.ofNat (E*(F*pw x (num 68)+f*k*pw (auxiliaryRank x) (num 8)*P))
    -ZT.ofNat debit)

def restrict (x k f F P E debit J : PTm 1) :=
  floor (size x k f F P E debit J) (E*F)+ZT.ofNat one

theorem covers (x k f F P E debit J : PTm 1) (hd : Γ ⊢[PRAAx] le one (E*F)) :
    Γ ⊢[PRAAx] zle (size x k f F P E debit J)
      (ZT.ofNat (E*F)*restrict x k f F P E debit J) :=
  (floor_bounds _ _ hd).andE₂

theorem fits (x k f F P E debit H u : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 3) x) (hk : Γ ⊢[PRAAx] le (k*k) (num 4*x))
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one (E*F)) :
    Γ ⊢[PRAAx] room x k f F P E debit H u (source x (scale H u))
      (restrict x k f F P E debit (scale H u)) := by
  let J := scale H u
  have hj := scale_positive H u hh
  have grow : Γ ⊢[PRAAx] le (num 3*pw x (num 68)) (pw x (num 69)) :=
    le_congr (mul_comm _ _) (pw_succ x (num 68)).eqSymm (mul_le_mul_left _ hx)
  have cap : Γ ⊢[PRAAx] le (two*pw x (num 68)+one) (pw x (num 69)) := by
    ipra_le! with [grow,pw_one_le (le_trans (Common.one_le_succ two) hx) (num 68)]
  have r := (floor_bounds (size x k f F P E debit J) (E*F) hd).andE₁
  refine margin x k f F P E debit H u _ _ (le_trans (by ipra_le!) hx) hk hh ?_
  refine LeanProofs.IPRA.zle_of_comb (zsl r + 𝔞 (E*F*J)*sl cap + 𝔞 (E*F)*sl hj) ?_ (by znn)
  ipra_close [source,restrict,size,J]

#print axioms covers
#print axioms fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftGrants
