import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPhase
import IPRADerivations.DiophantineNumberTheory.QuadraticBlockNumerator
import IPRADerivations.DiophantineNumberTheory.QuadraticTransportDigit

/-! # Signed trace digits after mixing the slots

One Gram congruence on the stacked columns suffices. The moving
matrix may mix the slots. Exact division is needed only on the
original arrays, where the trace box already supplies it. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
  (gramTest movedPair hermitianDigit moved_digit numerator numerators numArgs numerator_at
    weighted_numerator)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder exact_digit)
open LeanProofs.IPRA.ZB (stacked weightedBlocks weighted_symmetric blockParams)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedGram (U G : QBody) (w : ZB) (M L N P T C u g z m : PTm n) :=
  gramTest U G (weightedBlocks traceKernel w) M (L*N) T C ((C*P)*(C*P)*m)
    u g (blockParams N P z)

def movedTraceDigit (U G : QBody) (f h : ZB) (M L N P T d C u g x y m : PTm n) :=
  hermitianDigit T d (C*P) m
    (movedPair U G (stacked f) (stacked h) M (L*N) T u g (pairT N x) (pairT N y))

theorem signed_multiple (f h w : ZB) (L N P T x y z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] exactExponents f h L N P T x y) :
    Γ ⊢[PRAAx] ZT.eq
      (numerator (weightedBlocks traceKernel w) (stacked f) (stacked h) (L*N)
        (blockParams N P z) T (pairT N x) (pairT N y))
      (ZT.ofNat (P*P) * ZB.dot w (exponents f h) L z (exponentArgs N P T x y)) := by
  refine ZT.eq_trans (weighted_numerator traceKernel f h w L N P T x y z (symmetric _ _ hp))
    (ZB.dot_multiple _ _ _ _ _ _ _ _ (.allImpI ?_))
  simp only [Syn.shift,numArgs,exponentArgs,subst_pairT,ZT.subst_ofNat,PTm.subst_mul]
  ipra_scope j sh Δ
  exact ZT.eq_trans (numerator_at traceKernel f h (sh N) (sh P) (sh T) (sh x) (sh y) j)
    e.allImpOpen

theorem moved_trace_digit (U G : QBody) (f h w : ZB) (M L N P T d C u g x y z m : PTm n)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one m)
    (r : Γ ⊢[PRAAx] signedGram U G w M L N P T C u g z m)
    (e : Γ ⊢[PRAAx] exactExponents f h L N P T x y) :
    Γ ⊢[PRAAx] movedTraceDigit U G f h M L N P T d C u g x y m ≐
      remainder (ZB.dot w (exponents f h) L z (exponentArgs N P T x y)) m := by
  have hs := weighted_symmetric traceKernel w N L P z (symmetric _ _ hp)
  exact (moved_digit U G _ (stacked f) (stacked h) M (L*N) T d C P m u g _ (pairT N x)
    (pairT N y) disc hd hc hp hm hs r).eqTrans
    (exact_digit _ _ _ _ (Common.one_le_mul _ _ hp hp) hm (signed_multiple f h w L N P T x y z hp e))

#print axioms signed_multiple
#print axioms moved_trace_digit

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
