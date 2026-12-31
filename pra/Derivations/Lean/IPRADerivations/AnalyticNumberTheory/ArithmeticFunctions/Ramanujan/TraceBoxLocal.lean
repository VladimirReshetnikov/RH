import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocalRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerSplit

/-! # Testing a trace array at each prime separately

Apply the local split criterion slot by slot. Exchange the two
bounded universal quantifiers so that the entire frame may be
replaced independently at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open Primes (prime)
open ModularArithmetic.PrimePowerCRT
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ)
open LeanProofs.IPRA.ZB (blockAction blockArgs)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotParts (f g : ZB) (T P K x : PTm n) (a b : ZT n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    mixedAt f g (pred (Syn.shift P)) (Syn.shift T) (primePart (var 0) (Syn.shift K))
      (Syn.shift x) (liftZ a) (liftZ b))

def testsAt (f g : ZB) (L T P K x : PTm n) (a b : ZT n) :=
  rowTests f g L T P K x ⟨a,b⟩

ipra_subst slotParts [Fermat.subst_prime,subst_mixedAt,subst_primePart,liftZ,ZT.subst_up_shift]
ipra_subst testsAt [rowTests,subst_mixedAt,subst_pairT,liftQ,liftZ,ZT.subst_up_shift]

def rowParts (f g : ZB) (L T P K x : PTm n) (a b : ZT n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    testsAt f g (Syn.shift L) (Syn.shift T) (Syn.shift P) (primePart (var 0) (Syn.shift K))
      (Syn.shift x) (liftZ a) (liftZ b))

def bySlot (f g : ZB) (L T P K x : PTm n) (a b : ZT n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    slotParts f g (Syn.shift T) (Syn.shift P) (Syn.shift K)
      (pairT (var 0) (Syn.shift x)) (liftZ a) (liftZ b))

ipra_subst rowParts [Fermat.subst_prime,subst_testsAt,subst_primePart,liftZ,ZT.subst_up_shift]
ipra_subst bySlot [subst_slotParts,subst_pairT,liftZ,ZT.subst_up_shift]

theorem transpose_tests (f g : ZB) (L T P K x : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] Fm.iff (bySlot f g L T P K x a b) (rowParts f g L T P K x a b) := by
  refine .iffI ?_ ?_
  · ipra_enter_only [h]
    unfold rowParts testsAt rowTests
    ipra_enter [hlt,hp,hj] with [h] using [subst_bySlot,subst_primePart,Fermat.subst_prime,liftQ,liftZ,ZT.subst_up_shift]
    ipra_specialize h at (var 0) as row with [hj] using [bySlot,subst_slotParts,subst_pairT,liftZ,ZT.subst_inst_shift]
    ipra_specialize row at (var 1) as result with [hlt,hp] using [slotParts,Fermat.subst_prime,subst_mixedAt,subst_primePart,liftZ,ZT.subst_inst_shift]
    exact result
  · ipra_enter_only [h]
    unfold bySlot slotParts
    ipra_enter [hj,hlt,hp] with [h] using [subst_rowParts,subst_pairT,liftZ,ZT.subst_up_shift]
    ipra_specialize h at (var 0) as row with [hlt,hp] using
      [rowParts,Fermat.subst_prime,subst_testsAt,subst_primePart,liftZ,ZT.subst_inst_shift]
    ipra_specialize row at (var 1) as result with [hj] using [testsAt,rowTests,subst_mixedAt,subst_pairT,liftQ,liftZ,ZT.subst_inst_shift]
    exact result

theorem row_parts (f g : ZB) (L T P K x : PTm n) (η : QT n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (rowTests f g L T P K x η) (rowParts f g L T P K x η.re η.im) := by
  refine Prf.iffTrans ?_ (transpose_tests f g L T P K x η.re η.im)
  unfold rowTests bySlot
  refine .iffAll (.iffImp (.iffRefl _) ?_)
  have e := split_parts f g (pred (Syn.shift P)) (Syn.shift T) (Syn.shift K)
    (pairT (var 0) (Syn.shift x)) (liftQ η) (Order.shift_one_le hk)
  simpa only [slotParts,mixedAt,Syn.shift,PTm.subst_pred,liftQ,liftZ,ZT.subst_up_shift] using e

#print axioms subst_slotParts
#print axioms subst_testsAt
#print axioms subst_rowParts
#print axioms subst_bySlot
#print axioms transpose_tests
#print axioms row_parts

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
