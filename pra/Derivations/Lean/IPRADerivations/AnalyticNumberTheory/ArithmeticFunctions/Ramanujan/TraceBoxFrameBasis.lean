import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameDenominator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerBlocks

/-! # Transfer from the basis to an arbitrary input of the trace filter

The local linear maps have L φ(P) output coefficients and N input
coefficients. The inverse row can be checked on the N columns of
each map before choosing an input column. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (norm_square scale recovered)
open LeanProofs.IPRA.QBody (blocks blockArgs)
open ModularArithmetic.PrimePowerCRT (basisParts basis_matches flatten blocks_forward)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearSupport (F V : QBody) (L N T P K j z w : PTm n) (η : QT n) :=
  let Y := blocks F V
  entrySupport Y.re Y.im L T P K (blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) N j z w) η

def linearEstimate (F V : QBody) (L N T P H M j z w r : PTm n) (π : QT n) :=
  let Y := blocks F V
  entryEstimate Y.re Y.im L T P H M (blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) N j z w) r π

def inverseBasis (R F : QBody) (L N T P K C E t y z : PTm n) :=
  basisParts R F (-ZT.ofNat T) (ZT.ofNat one) (ZT.ofNat C * ZT.ofNat E) K (L*phi P) N t y z

theorem linear_estimate (F V : QBody) (L N T P H M l j z w r : PTm n) (π : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] linearEstimate F V L N T P H M j z w r π :=
  entry_estimate (blocks F V).re (blocks F V).im L T P H M l
    (blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) N j z w) r π hh data

theorem linear_denominator (R F V : QBody) (L N T P C d E M l j t y z w : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] lt t N) (data : LevelData Γ T P M l π)
    (h : Γ ⊢[PRAAx] linearSupport F V L N T P (P*(C*d*(M*M))) j z w
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π))
    (g : Γ ⊢[PRAAx] inverseBasis R F L N T P (P*(C*d*(M*M))) C E t y z) :
    Γ ⊢[PRAAx] recovered (-ZT.ofNat T) (ZT.ofNat one) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π)
      (scale (ZT.ofNat E) (V.cell t j w)) d (M*M) := by
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  let K := P*(C*d*(M*M))
  let Y := blocks F V
  let x := blockArgs a b (phi P) N j z w
  have u := basis_matches R (flatten Y) F V a b (ZT.ofNat C) (ZT.ofNat E)
    K (L*phi P) N j t (pairT (phi P) x) y z w ht g (blocks_forward F V a b K L (phi P) N j z w)
  exact entry_denominator Y.re Y.im R.re R.im L T P C d E (M*M) l x y _ (V.cell t j w)
    data.conductor hc hd (Common.one_le_mul _ _ data.positive data.positive)
    (norm_square _ _ _ _ data.norm_eq) data.coprime data.annihilator h u

#print axioms linear_estimate
#print axioms linear_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
