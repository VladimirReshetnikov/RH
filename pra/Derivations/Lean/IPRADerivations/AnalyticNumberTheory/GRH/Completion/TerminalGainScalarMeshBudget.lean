import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarMesh

/-! A polynomial comparison clock keeps the combined harmonic error
within one third of the original scalar loss unit. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarMeshBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrimeRemainderPairedNearBound (selectedCutoff)
open TerminalGainScalarAmounts (errorUnit)
open TerminalGainScalarMesh (errorBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rate (N : PTm n) := num 128*(succ N*succ N)

private theorem three_rows (u c x N q : PTm n) (hu : Γ ⊢[PRAAx] le u c)
    (hN : Γ ⊢[PRAAx] le x N) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (u*(num 3+num 8*(succ x*q))+u*(num 3+num 8*(succ N*q))+
      c*q*(num 3+num 8*(succ N*one))) (num 33*c*q*succ N) := by
  have atFar := Common.succ_le_succ hN
  have trivial := Common.one_le_succ (Γ := Γ) N
  have grow := Common.mul_le_mul trivial hq
  have scale := mul_le_mul_right q atFar
  have head := mul_le_mul_right (succ N) hq
  ipra_le! with [hu,scale,grow,head,trivial]

private theorem paid (u c x N q m B L F G H K : PTm n)
    (hu : Γ ⊢[PRAAx] le u c) (hN : Γ ⊢[PRAAx] le x N) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le m N) (logs : Γ ⊢[PRAAx] le B L) :
    let R := u*(num 3+num 8*(succ x*q))+u*(num 3+num 8*(succ N*q))+
      c*q*(num 3+num 8*(succ N*one))
    Γ ⊢[PRAAx] le (num 3*(m*pw B (num 4))*(F*G*H*K*R))
      (rate N*G*(c*(q*q)*H*K*F*pw L (num 4))) := by
  intro R
  have rows : Γ ⊢[PRAAx] le R (num 33*c*q*succ N) := three_rows u c x N q hu hN hq
  have mh := le_trans hm (le_succ_self N)
  have pow := pw_le_pw (num 4) logs
  have size := Common.mul_le_mul (Common.mul_le_mul mh pow) rows
  have square := mul_le_mul_right q hq
  have constants : Γ ⊢[PRAAx] le (num 99) (num 128) := by ipra_le!
  ipra_le! with [mul_le_mul_left (num 3*(F*G*H*K)) size,
    mul_le_mul_right (c*succ N*succ N*H*K*F*G*pw L (num 4))
      (Common.mul_le_mul constants square)] using [rate]

/-- Pay the actual three-row change-of-mesh charge with one third
of the original eleven-unit comparison allowance. -/
theorem cofinal {Δ : List (Fm PTm 1)} (s : Inputs) (u c x M L v w : PTm 1)
    (right : s.rightModulus = one)
    (hu : Δ ⊢[PRAAx] le u c) (hN : Δ ⊢[PRAAx] le x (selectedCutoff s u c))
    (hq : Δ ⊢[PRAAx] le one (phi s.leftModulus))
    (hm : Δ ⊢[PRAAx] le w (selectedCutoff s u c)) (logs : Δ ⊢[PRAAx] le M v) :
    let N := selectedCutoff s u c
    Δ ⊢[PRAAx] le (num 3*(w*pw M (num 4))*errorBound s u c x L)
      (rate N*fact L*errorUnit s u c x v) := by
  intro N
  have phiOne : Δ ⊢[PRAAx] phi s.rightModulus ≐ one := by
    rw [right]
    exact LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.phi_one
  dsimp only [errorBound,errorUnit]
  ipra_rw [phiOne]
  exact paid u c x N (phi s.leftModulus) w M v (fact (harmonicHorizon s)) (fact L)
    (x*fact x) (N*fact N) hu hN hq hm logs

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarMeshBudget
