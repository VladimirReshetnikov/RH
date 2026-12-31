import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxSignedAdjoint
import IPRADerivations.DiophantineNumberTheory.QuadraticTransportResidue

/-! # Exact division after a unitary translation

For two admissible columns, the negative weighted trace is an
exact multiple of the discriminant times the squared denominator.
Only the two local unitary tests are needed for the change of frame. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
  (weightedTrace movedPair moved_exact)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open LeanProofs.IPRA.QBody (slotSigns)
open LeanProofs.IPRA.ZB (stacked weightedBlocks weighted_symmetric blockParams)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def movedTrace (A G : QBody) (f h : ZB) (M L N T u g x y : PTm n) :=
  weightedTrace T (movedPair A G (stacked f) (stacked h) M (L*N) T u g (pairT N x) (pairT N y))

def traceDenominator (d C P : PTm n) := d*((C*P)*(C*P))

theorem moved_trace_exact (A G : QBody) (f h w : ZB) (M L N P T d C u g x y z m : PTm n)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one m)
    (r : Γ ⊢[PRAAx] signedGram A G w M L N P T C u g z m)
    (e : Γ ⊢[PRAAx] exactExponents f h L N P T x y) :
    Γ ⊢[PRAAx] remainder (-(movedTrace A G f h M L N T u g x y)) (traceDenominator d C P) ≐ zero :=
  moved_exact A G (weightedBlocks traceKernel w) (stacked f) (stacked h)
    M (L*N) T d C P m u g (blockParams N P z) (pairT N x) (pairT N y) _ disc hd hc hp hm
    (weighted_symmetric traceKernel w N L P z (symmetric _ _ hp)) r
    (signed_multiple f h w L N P T x y z hp e)

theorem unitary_exact (f g : PTm 2) (X Y : QBody) (A B : ZB) (T P U V a L H x r s d m : PTm n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (hp : Γ ⊢[PRAAx] le one P) (h6 : Γ ⊢[PRAAx] P ≐ num 6*a)
    (ha : Γ ⊢[PRAAx] lt a (phi P)) (hl : Γ ⊢[PRAAx] le one L)
    (hh : Γ ⊢[PRAAx] le one H) (hm : Γ ⊢[PRAAx] le one m)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (u : Γ ⊢[PRAAx] translatedUnitary X Y T P U V a L H (digitModulus P (L*H) m) x)
    (e : Γ ⊢[PRAAx] exactExponents A B (U*V) (phi P) P T r s) :
    let z := translatedArgs T P U V a (digitModulus P (L*H) m) x
    Γ ⊢[PRAAx] remainder (-(movedTrace (translatedOperator f g X Y) positiveBlocks A B
      (U*V*phi P) (U*V) (phi P) T z (positiveArgs P) r s)) (traceDenominator d (L*H) P) ≐ zero := by
  intro z
  let K := digitModulus P (L*H) m
  let y := pairT V (translatedFrame T P U V a K x)
  have t := translated_gram f g X Y positiveBlocks (slotSigns f g) T P U V a L H x
    (positiveArgs P) y m h2 h3 hp h6 ha hl hh hm u (translated_adjoints f g X Y _ _ _ _ _ _ _ hp)
  exact moved_trace_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ disc hd
    (Common.one_le_mul L H hl hh) hp hm t e

#print axioms moved_trace_exact
#print axioms unitary_exact

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
