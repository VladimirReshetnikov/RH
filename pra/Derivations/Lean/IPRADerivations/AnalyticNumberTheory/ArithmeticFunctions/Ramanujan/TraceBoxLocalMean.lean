import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameMean
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComparison

/-! # A trace character mean from prime-power data

Use the input at p only modulo the p-part of the clearing modulus.
The support predicate runs the local split tests on those inputs
directly. The mean instead assembles the matrices and the vector
once and works at a single modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open Primes (prime)
open ModularArithmetic.PrimePowerCRT
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ)
open LeanProofs.IPRA.ZB (blockAction blockArgs)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localTests (U V g : ZB) (L W T P K b y : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    rowTests (blockAction U g) (blockAction V g) (Syn.shift L) (Syn.shift T) (Syn.shift P)
      (primePart (var 0) (Syn.shift K)) (blockArgs (phi (Syn.shift P)) (Syn.shift W)
        (pairT (var 0) (Syn.shift b)) (pairT (var 0) (Syn.shift y))) (liftQ η))

theorem local_tests (R S U V f g : ZB) (L W T P K a b x y : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] localMatrix R U (L*phi P) W a b K)
    (hi : Γ ⊢[PRAAx] localMatrix S V (L*phi P) W a b K)
    (hv : Γ ⊢[PRAAx] localVector f g W x y K) :
    Γ ⊢[PRAAx] Fm.iff
      (rowTests (blockAction R f) (blockAction S f) L T P K (blockArgs (phi P) W a x) η)
      (localTests U V g L W T P K b y η) := by
  refine (row_parts _ _ L T P K _ η hk).iffTrans ?_
  unfold rowParts localTests
  refine .iffAll ?_
  have r := hr.allImpOpen
  have i := hi.allImpOpen
  have v := hv.allImpOpen
  simp only [Syn.shift,PTm.subst_mul,phi,subst_ap2] at r i
  have e := Prf.impI (Prf.impI (matrix_tests R S U V f g (Syn.shift L) (Syn.shift W)
    (Syn.shift T) (Syn.shift P) (primePart (var 0) (Syn.shift K)) (Syn.shift a)
    (pairT (var 0) (Syn.shift b)) (Syn.shift x) (pairT (var 0) (Syn.shift y)) (liftQ η)
    (Order.shift_one_le hp).wk.wk (part_positive _ _ Prf.hyp0)
    (r.wk.impE Prf.hyp0) (i.wk.impE Prf.hyp0) (v.wk.impE Prf.hyp0)))
  simp only [Syn.shift,ZB.subst_blockArgs,phi,subst_ap2]
  exact .iffI
    (.impI (.impI (.impI (((e.wk.wk.wk.impE Prf.hyp1).impE Prf.hyp0).iffMp
      ((Prf.hyp2.impE Prf.hyp1).impE Prf.hyp0)))))
    (.impI (.impI (.impI (((e.wk.wk.wk.impE Prf.hyp1).impE Prf.hyp0).iffMpr
      ((Prf.hyp2.impE Prf.hyp1).impE Prf.hyp0)))))

/-- The target is evaluated on the original data. Each prime supplies
its own representatives for the computed support and the character mean. -/
def primeLaw (R S U V f g : ZB) (L W T P H M l a b x y t : PTm n) (π : QT n) :=
  let D := M*M
  let K := P*(H*D)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let z := mixedBit (blockAction R f) (blockAction S f) L T P (H*D) (blockArgs (phi P) W a x) η
  Fm.iff (le one z) (localTests U V g L W T P K b y η) ⋏
    matrixLaw R S (patchMatrix U) (patchMatrix V) f (patched g) L W T P H M l a (pairT K b) x (pairT K y) t π

theorem prime_mean (R S U V f g : ZB) (L W T P H M l a b x y t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π)
    (hr : Γ ⊢[PRAAx] localMatrix R U (L*phi P) W a b (P*(H*(M*M))))
    (hi : Γ ⊢[PRAAx] localMatrix S V (L*phi P) W a b (P*(H*(M*M))))
    (hv : Γ ⊢[PRAAx] localVector f g W x y (P*(H*(M*M)))) :
    Γ ⊢[PRAAx] primeLaw R S U V f g L W T P H M l a b x y t π := by
  have hk := data.modulus_positive hh
  have hd := Common.one_le_mul _ _ hh (Common.one_le_mul _ _ data.positive data.positive)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  refine .andI ?_ (matrix_mean R S _ _ f _ L W T P H M l a _ x _ t π hh data
    (compare_matrix R U _ W a b _ hk hr) (compare_matrix S V _ W a b _ hk hi)
    (compare_vector f g W x y _ hk hv))
  exact (mixed_slots (blockAction R f) (blockAction S f) L T P _ (blockArgs (phi P) W a x)
    η data.conductor hd).iffTrans (local_tests R S U V f g L W T P _ a b x y η data.conductor hk hr hi hv)

/-- Given just the local arrays, use the computed lifts themselves
as the global representatives. -/
def assembledLaw (U V g : ZB) (L W T P H M l b y t : PTm n) (π : QT n) :=
  let K := P*(H*(M*M))
  primeLaw (patchMatrix U) (patchMatrix V) U V (patched g) g L W T P H M l (pairT K b) b (pairT K y) y t π

theorem assembled_mean (U V g : ZB) (L W T P H M l b y t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] assembledLaw U V g L W T P H M l b y t π := by
  have hk := data.modulus_positive hh
  refine prime_mean _ _ U V _ g L W T P H M l _ b _ y t π hh data ?_ ?_ ?_
  · unfold localMatrix
    ipra_enter [hlt,hp] with [hk] using [subst_pairT]
    exact patched_matrix U _ _ _ _ _ hk hp hlt
  · unfold localMatrix
    ipra_enter [hlt,hp] with [hk] using [subst_pairT]
    exact patched_matrix V _ _ _ _ _ hk hp hlt
  · unfold localVector
    ipra_enter [hlt,hp] with [hk] using [subst_pairT]
    exact patched_vector g _ _ _ _ hk hp hlt

#print axioms local_tests
#print axioms prime_mean
#print axioms assembled_mean

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
