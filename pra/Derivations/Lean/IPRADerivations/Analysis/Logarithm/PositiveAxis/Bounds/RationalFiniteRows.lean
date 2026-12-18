import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFinitePartSupport

/-! # Signed rows for the finite parts of rational factors

Compute the logarithms before packing the cutoff with the old key.
This makes the price change relative to the original row explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open RationalLogarithmRate (factorRow factorRow_read scalarFactors subst_under under_rounded)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  (f : PTm 2) (u N D : PTm 1)

def finiteRow : ZB :=
  let q := inst2 f (var 0) (Syn.shift u)
  let e := logPrice (part (Syn.shift N) q) (Syn.shift D)
  ⟨e.pos,e.neg⟩

def adjustmentRow : ZB :=
  let q := inst2 f (var 0) (Syn.shift u)
  let e := adjustment q (Syn.shift N) (Syn.shift D)
  ⟨e.pos,e.neg⟩

theorem finiteRow_read :
    (finiteRow f u N D).val (var 0 : PTm 2) (var 1) =
      logPrice (part (Syn.shift N) (inst2 f (var 0) (Syn.shift u))) (Syn.shift D) := by
  simp only [ZB.val,finiteRow,inst2_vars]

theorem adjustmentRow_read :
    (adjustmentRow f u N D).val (var 0 : PTm 2) (var 1) =
      adjustment (inst2 f (var 0) (Syn.shift u)) (Syn.shift N) (Syn.shift D) := by
  simp only [ZB.val,adjustmentRow,inst2_vars]

theorem factors (m : PTm 1) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] scalarFactors (family f) (finiteRow f u N D) m (pairT N u) D (var 0) := by
  unfold scalarFactors
  ipra_enter [_hi] with [hd] using [subst_pairT]
  rw [finiteRow_read]
  ipra_rw [entry] using [subst_under,subst_zabs,subst_numeratorOf,subst_denominatorOf]
  exact under_rounded _ (live _ _) (denominator_positive _) hd

theorem row_change (W : PTm 2) (hd : Δ ⊢[PRAAx] le one (Syn.shift D))
    (hq : Δ ⊢[PRAAx] nonzero (inst2 f (var 0) (Syn.shift u))) :
    let old := (factorRow f u D).val (var 0) (var 1)
    let next := (finiteRow f u N D).val (var 0) (var 1)
    let difference := ZT.ofNat W*(next-old)
    let change := (adjustmentRow f u N D).val (var 0) (var 1)
    Δ ⊢[PRAAx] zle difference (ZT.ofNat W*(change+ZT.ofNat two)) ⋏
      zle (ZT.ofNat W*(change-ZT.ofNat (num 4))) difference := by
  dsimp only
  rw [finiteRow_read,adjustmentRow_read,factorRow_read]
  exact weighted_change (Syn.shift N) W hd hq

#print axioms factors
#print axioms row_change

end LeanProofs.IPRA.Analysis.RationalFinitePart
