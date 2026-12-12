import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftActualPrice

/-! Let the matrices see a second, unrestricted datum. The diagram
and the converted jet charges depend only on the first coordinate.
The common price is proved once before choosing any label. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload

open_ipra exports
open TerminalLiftDiagram (terms)
open TerminalLiftKernel.Program (within)
open TerminalLiftScaledRows (input body cost reserve enough pay)
open TerminalLiftSigned

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rates := ZB.ofNat (body (fstB terms))

def packed (X J D y e : PTm n) := input X J D (pairT y e)

def funds (k X J D y : PTm n) (i a z : ZT n) :=
  le one J ⋏ le one D ⋏
    enough k X J D (ap2 (sumF terms) k y) (i+ZT.ofNat one) (a+ZT.ofNat one) z

ipra_subst packed
ipra_subst reserve
ipra_subst enough
ipra_subst funds

theorem entry (j y e : PTm n) :
    Γ ⊢[PRAAx] inst2 (fstB terms) j (pairT y e) ≐ inst2 terms j y := by
  rw [inst2_fstB]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

theorem sum (k y e : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (fstB terms)) k (pairT y e) ≐ ap2 (sumF terms) k y := by
  apply sum_congr_bounded
  ipra_enter [hj]
  exact entry _ _ _

theorem cost_at (j X J D y e : PTm n) :
    Γ ⊢[PRAAx] inst2 rates.pos j (packed X J D y e) ≐ cost terms j X J D y := by
  refine (TerminalLiftScaledRows.read (fstB terms) j X J D (pairT y e)).eqTrans ?_
  unfold cost
  ipra_rw [entry j y e]

theorem converted_sum (k X J D y e : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF rates.pos) k (packed X J D y e) ≐
      ap2 (sumF TerminalLiftDiagram.rates.pos) k (input X J D y) := by
  apply sum_congr_bounded
  ipra_enter [hj]
  exact (cost_at _ _ _ _ _ _).eqTrans (TerminalLiftScaledRows.read terms _ _ _ _ _).eqSymm

theorem approved (k X J D y e : PTm n) (i a z : ZT n)
    (h : Γ ⊢[PRAAx] funds k X J D y i a z) :
    Γ ⊢[PRAAx] within rates (packed X J D y e) J k X (i+ZT.ofNat one) (a+ZT.ofNat one) z := by
  refine pay (fstB terms) k X J D (pairT y e) _ _ _ h.andE₂.andE₁ ?_
  ipra_rw [sum k y e]
  exact h.andE₂.andE₂

#print axioms converted_sum
#print axioms approved

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload
