import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftVariablePrice

/-! Primitive recursive per-step gains. The inputs to a whole
chain carry the common scale and the row data after the translate
and support indices. Use the exponential ceiling one numerator
unit below the local log allowance to pay its own rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open TerminalLiftSigned
open TerminalRateCeiling (under top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def quoteNum (r : ZB) (j J y : PTm n) := top J (r.val j y-ZT.ofNat one)
def quoteDen (r : ZB) (j J y : PTm n) := bottom J (r.val j y-ZT.ofNat one)

ipra_subst quoteNum
ipra_subst quoteDen

def withRates (r : ZB) : Program :=
  let z := sndT (var 1 : PTm 2)
  {s with num := quoteNum r (var 0) (fstT z) (sndT z)
          den := quoteDen r (var 0) (fstT z) (sndT z)}

theorem numerator_at (r : ZB) (j p J y : PTm n) :
    Γ ⊢[PRAAx] inst2 (s.withRates r).num j (pairT p (pairT J y)) ≐ quoteNum r j J y := by
  dsimp only [withRates]
  have h := snd_pair (Γ := Γ) p (pairT J y)
  ipra_congr (quoteNum r (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl j,h.fstE,h.sndE]
    using [inst2,subst_quoteNum]

theorem denominator_at (r : ZB) (j p J y : PTm n) :
    Γ ⊢[PRAAx] inst2 (s.withRates r).den j (pairT p (pairT J y)) ≐ quoteDen r j J y := by
  dsimp only [withRates]
  have h := snd_pair (Γ := Γ) p (pairT J y)
  ipra_congr (quoteDen r (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl j,h.fstE,h.sndE]
    using [inst2,subst_quoteDen]

theorem quoted (r : ZB) (j p J y : PTm n) (hj : Γ ⊢[PRAAx] le one J) :
    let x := pairT p (pairT J y)
    Γ ⊢[PRAAx] under (inst2 (s.withRates r).num j x) (inst2 (s.withRates r).den j x) J (r.val j y) := by
  intro x
  dsimp only [x]
  ipra_rw [s.numerator_at r j p J y,s.denominator_at r j p J y]
  have eq : Γ ⊢[PRAAx] ZT.eq (r.val j y-ZT.ofNat one+ZT.ofNat one) (r.val j y) := by
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_sub]
    ring
  exact spend hj (TerminalRateCeiling.paid J (r.val j y-ZT.ofNat one) hj)
    (le_congr (.eqRefl _) eq (le_refl _))

theorem local_logs (r : ZB) (p y J k : PTm n) (hj : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] (s.withRates r).localLogs r (pairT p (pairT J y)) y J k := by
  unfold localLogs
  ipra_enter [hk] with [hj]
  exact s.quoted _ _ _ _ _ hj

#print axioms quoted
#print axioms local_logs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
