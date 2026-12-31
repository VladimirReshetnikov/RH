import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianIndicatorDistance
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeArray

/-! # Character mean from the local entries of a trace array

The local programs can compute each entry by an arbitrary composition
of operations. Lift the final rows, so the character mean does not
need a simultaneous choice of representatives for intermediate data. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ norm_square)
open LeanProofs.IPRA.Analysis
open FiniteFourier (fractionMean)
open GaussianRationalMetric (indicatorDistance indicator_distance)
open GaussianCoefficientNameBounds (unit)
open ModularArithmetic.PrimePowerCRT (patchMatrix patched_matrix part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entrySupport (f g : ZB) (L T P K x : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    primeRows f g (Syn.shift L) (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift K)
      (pairT (var 0) (Syn.shift x)) (liftQ η))

theorem entry_support (f g : ZB) (L T P D l K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (rowTests (patchMatrix f) (patchMatrix g) L T P K (pairT K x) η)
      (entrySupport f g L T P K x η) := by
  refine (row_parts _ _ L T P K _ η hk).iffTrans ?_
  unfold rowParts entrySupport
  refine .iffAll (.iffImpUnder (.iffImpUnder ?_))
  simp only [Syn.shift,subst_pairT]
  have pos := Order.shift_one_le hk
  refine (rowTests_mod _ _ f g _ _ _ _ _ _ (liftQ η)
    (Order.shift_one_le hp).wk.wk (part_positive _ _ Prf.hyp0)
    (patched_matrix f _ _ _ _ _ pos.wk.wk Prf.hyp0 Prf.hyp1)
    (patched_matrix g _ _ _ _ _ pos.wk.wk Prf.hyp0 Prf.hyp1)).iffTrans ?_
  refine prime_rows f g _ (Syn.shift T) (Syn.shift P) (Syn.shift D) (Syn.shift l)
    (var 0) (Syn.shift K) _ (liftQ η) (Order.shift_one_le hp).wk.wk Prf.hyp0
    (Prf.wk2 ?_) (Gcd.shift_coprime hc).wk.wk (Prf.wk2 ?_)
  · simpa [Fm.shift,Syn.shift,liftQ,liftZ,LeanProofs.IPRA.Algebra.HermitianForms.norm] using hn.shift
  · simpa [Fm.shift,Syn.shift,dvd,rem,pw] using ht.shift

def entryEstimate (f g : ZB) (L T P H M x t : PTm n) (π : QT n) :=
  let D := M*M
  let K := P*(H*D)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let N := L*phi P
  let r := patchMatrix f
  let s := patchMatrix g
  let w := fractionMean (mixedRe r s) (mixedIm r s) η D (P*H) N (arrayArgs T P (H*D) (pairT K x)) t
  indicatorDistance (entrySupport f g L T P K x η) w one (pw D N * unit t)

theorem entry_estimate (f g : ZB) (L T P H M l x t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] entryEstimate f g L T P H M x t π := by
  let K := P*(H*(M*M))
  let r := patchMatrix f
  let s := patchMatrix g
  have h := frame_mean r s r s L T P H M l (pairT K x) (pairT K x) t π hh data
    (.allImpI (.allImpI (.eqRefl _))) (.allImpI (.allImpI (.eqRefl _)))
  have a := entry_support f g L T P (M*M) l K x _ data.conductor (data.modulus_positive hh)
    (norm_square _ _ _ _ data.norm_eq) data.coprime data.annihilator
  have b := mixed_slots r s L T P (H*(M*M)) (pairT K x) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π) data.conductor
    (Common.one_le_mul _ _ hh (Common.one_le_mul _ _ data.positive data.positive))
  exact indicator_distance _ _ _ _ _ (Common.eqb_le_one _ _) (b.iffTrans a) h.andE₂.andE₁

#print axioms entry_support
#print axioms entry_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
