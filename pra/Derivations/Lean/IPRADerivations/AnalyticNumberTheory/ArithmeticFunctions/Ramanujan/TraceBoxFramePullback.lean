import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameIsometry
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMovedDigit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPolynomialFrames
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticMatrixPatch

/-! # Patching local changes of frame for the trace digit

The entries of both frame matrices may depend on the prime.
Patch the resulting operators and use their local inverse and
adjoint tests to obtain one Gram congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (operator operatorArgs frameArgs frameAdjoint frame_pullback)
open LeanProofs.IPRA.QBody
  (integerMatrix slotArgs patch pullback pullbackArgs scaledCongr localPullbacks patch_pullback)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjointParts (R A B D G H : QBody) (T P U V x K g h : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    frameAdjoint R A B D G H (Syn.shift T) (Syn.shift P) (Syn.shift U) (Syn.shift V)
      (Syn.shift x) (primePart (var 0) (Syn.shift K)) (var 0) (Syn.shift g) (Syn.shift h))

theorem frame_parts_pullback (R A B D G H : QBody) (e f c : ZT n) (T P U V x K g h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) c)
    (fr : Γ ⊢[PRAAx] frameParts R A B D e f T P U V x K)
    (adj : Γ ⊢[PRAAx] adjointParts R A B D G H T P U V x K g h) :
    Γ ⊢[PRAAx] scaledCongr (pullback (patch (operator A B)) G) H c K (U*V*phi P)
      (pullbackArgs (-ZT.ofNat T) (ZT.ofNat one) (U*V*phi P) (pairT K (operatorArgs T P U V x)) g) h := by
  refine patch_pullback _ _ _ _ _ _ _ _ _ _ _ _ hk ?_
  unfold localPullbacks
  ipra_enter [_hb,hr] with [hp,he] using [operatorArgs,frameArgs,slotArgs,subst_pairT,phi,
    liftZ,ZT.subst_eq,ZT.subst_neg,ZT.subst_ofNat,ZT.subst_mul]
  ipra_scope p sh Δ
  exact frame_pullback R A B D G H (liftZ e) (liftZ f) _ (sh T) (sh P) (sh U) (sh V)
    (sh x) _ p (sh g) (sh h) hp (part_positive _ _ hr) he
    (.impE fr.allImpOpen.wk hr) (.impE adj.allImpOpen.wk hr)

def signedAdjoints (R A B D G : QBody) (w : ZB) (T P U V x K g z : PTm n) :=
  adjointParts R A B D G (integerMatrix (ZB.weightedBlocks traceKernel w))
    T P U V x K g (ZB.blockParams (phi P) P z)

theorem frame_signed_gram (R A B D G : QBody) (w : ZB) (e f : ZT n)
    (T P U V x C g z m : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one C) (hm : Γ ⊢[PRAAx] le one m)
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) (ZT.ofNat (C*C)))
    (fr : Γ ⊢[PRAAx] frameParts R A B D e f T P U V x ((C*P)*(C*P)*m))
    (adj : Γ ⊢[PRAAx] signedAdjoints R A B D G w T P U V x ((C*P)*(C*P)*m) g z) :
    Γ ⊢[PRAAx] signedGram (patch (operator A B)) G w (U*V*phi P) (U*V) (phi P)
      P T C (pairT ((C*P)*(C*P)*m) (operatorArgs T P U V x)) g z m := by
  have d := Common.one_le_mul _ _ hc hp
  exact frame_parts_pullback R A B D G _ e f _ T P U V x _ g _
    hp (Common.one_le_mul _ _ (Common.one_le_mul _ _ d d) hm) he fr adj

#print axioms frame_parts_pullback
#print axioms frame_signed_gram

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
