import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiteralTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAddressLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleTranslate

/-! Choose the translate and supplemental packet addresses using
one pivot history. Their evaluation agrees with the completed
ambient stack, for every label tuple and every valid sample key. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open SpreadColumnBasis (ambient lifted)
open SpreadTranslateStack (stack width)
open TerminalWeylCoefficientSplit (coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chosenPackets (P : PTm 3) (σ : PTm 1) (b s x c v A B Z w : PTm n) :=
  lifted A B (stack (ambient σ P) b c s x) Z c v (width b s) w

theorem chosen_table (P : PTm 3) (θ σ : PTm 1) (F m L N u i k G X x y c b s v A B H w r : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook H (k*c) w N)
    (h : Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v)
    (hr : Γ ⊢[PRAAx] r ≐ rank A v (width b s)) (e : Γ ⊢[PRAAx] inst1 σ x ≐ y) :
    let W := pool F m (library L m N) u
    let J := chosenPackets P σ b s x c v A B (book L H k G c w) w
    let Y := stack (ambient σ (packetProgram P θ)) b (k*c) s x
    (Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i k G X) →
    (Γ ⊢[PRAAx] coefficientAgreement (addressTable W J m i c k v G X r)
      (lifted A B Y H (k*c) v (width b s) w) (k*c) v) := by
  intro W J Y a
  have tr := translated_table P θ σ W m i k G X x y c b s a e
  have lit := book_table F m L N u i H k G c w X hi hn hg fit
  exact address_lift W _ _ m i c k G X A B v (width b s) w r Y H h hr tr lit

#print axioms chosen_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
