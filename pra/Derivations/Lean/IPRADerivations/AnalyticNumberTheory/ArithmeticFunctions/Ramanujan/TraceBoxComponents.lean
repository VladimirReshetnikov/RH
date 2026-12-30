import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxArrays
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPairing
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceRecovery
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSufficiency
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDigitCongruence

/-! # Integral coordinates for the two blocks of a trace box

An independent pair of signed columns a,b presents an input row
if the two blocks are 2a+b and b. A split and a dual witness
suffice for admission. Any accepted word recovers the same
pair, hence the same trace digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra


open LeanProofs.IPRA.Combinatorics.SignedBoxGrid
  (slotData column readArgs readColumn recoverColumn)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (represents)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
  (readDigit readDigit_congr split dual)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (a lift check_of_split recover_pair)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def presents (F f g : ZB) (L N x j y : PTm n) :=
  ZB.combination (readColumn F false) f g N (readArgs L N x j) y y (ZT.ofNat two) (ZT.ofNat one) ⋏
  ZB.sameOn (readColumn F true) g N (readArgs L N x j) y

def integral (f g U V : ZB) (N P r y : PTm n) :=
  split f g U N P r y ⋏ dual traceKernel g V N P P y

theorem row_of_integral (F f g U V : ZB) (L N P r x j y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] presents F f g L N x j y)
    (h : Γ ⊢[PRAAx] integral f g U V N P r y) :
    Γ ⊢[PRAAx] le one (rowTest F L N P r x j) :=
  check_of_split traceKernel _ _ f g U V N P r _ y hp e.andE₁ e.andE₂ h.andE₁ h.andE₂

theorem recover_at (F f g : ZB) (L N P r x s w j y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j L)
    (h : Γ ⊢[PRAAx] le one (accepts L N P r s w)) (e : Γ ⊢[PRAAx] represents F (L*N) x s w)
    (b : Γ ⊢[PRAAx] presents F f g L N x j y) :
    let q := coords L N P r s w j
    Γ ⊢[PRAAx] ZB.sameOn (a (column false) (column true)) f N q y ⋏
      ZB.sameOn (lift (column true)) g N q y :=
  recover_pair traceKernel (column false) (column true) _ _ f g N P r _ _ y hp
    (passes_at _ _ _ _ _ _ _ h hj) (recoverColumn F false _ _ _ _ _ _ e hj)
    (recoverColumn F true _ _ _ _ _ _ e hj) b.andE₁ b.andE₂

theorem trace_on_input (F f g : ZB) (L N P T k s w t v j x y u z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw T k))
    (even : Γ ⊢[PRAAx] dvd two T)
    (hx : Γ ⊢[PRAAx] le one (accepts L N P (root T k) s w))
    (hy : Γ ⊢[PRAAx] le one (accepts L N P (root T k) t v)) (hj : Γ ⊢[PRAAx] lt j L)
    (ex : Γ ⊢[PRAAx] represents F (L*N) x s w) (ey : Γ ⊢[PRAAx] represents F (L*N) y t v)
    (bx : Γ ⊢[PRAAx] presents F f g L N x j u) (by' : Γ ⊢[PRAAx] presents F f g L N y j z) :
    Γ ⊢[PRAAx] inst2 term j (query L N P (root T k) s w t v) ≐
      readDigit traceKernel f g N P P T two u z := by
  have left := recover_at F f g L N P _ x s w j u hp hj hx ex bx
  have right := recover_at F f g L N P _ y t v j z hp hj hy ey by'
  exact (trace_at L N P T k s w t v j hp h even hx hy hj).eqTrans
    (readDigit_congr traceKernel _ _ f g N P P T two _ _ u z hp Common.one_le_two
      left.andE₁ left.andE₂ right.andE₁ right.andE₂)

#print axioms row_of_integral
#print axioms recover_at
#print axioms trace_on_input

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
