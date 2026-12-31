import IPRADerivations.Algebra.QuadraticMatrixSlots
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeEntries
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeQuotient

/-! # The local filter on a two-sided change of frame

Use R = φ(P) rows per slot. The cleared inverse target, input
and source matrices have sizes UR × UR, UR × VR and VR × V.
Their product gives the numerator at denominator P H. Only its
final entries must be lifted simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_congr)
open LeanProofs.IPRA.QBody (slots slotArgs moved slots_at)
open ModularArithmetic.PrimePowerCRT (primePart part_positive patchMatrix)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def movedSupport (A X B : QBody) (U V T P K x : PTm n) (η : QT n) :=
  let f := slots A X B
  entrySupport f.re f.im (U*V) T P K (slotArgs T U V (phi P) x) η

def movedEstimate (A X B : QBody) (U V T P H M x t : PTm n) (π : QT n) :=
  let f := slots A X B
  entryEstimate f.re f.im (U*V) T P H M (slotArgs T U V (phi P) x) t π

theorem moved_estimate (A X B : QBody) (U V T P H M l x t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] movedEstimate A X B U V T P H M x t π :=
  entry_estimate (slots A X B).re (slots A X B).im (U*V) T P H M l _ t π hh data

theorem moved_rows (A X B : QBody) (U V T P D l K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l))
    (h : Γ ⊢[PRAAx] movedSupport A X B U V T P K x η) :
    let f := slots A X B
    Γ ⊢[PRAAx] rowTests (patchMatrix f.re) (patchMatrix f.im) (U*V) T P K
      (pairT K (slotArgs T U V (phi P) x)) η :=
  (entry_support _ _ _ T P D l K _ η hp hk hn hc ht).iffMpr h

/-- This quotient uses all the primes once and has no local prime parameter. -/
def movedQuotient (A X B : QBody) (U V T P H D x i j k : PTm n) (η : QT n) :=
  let f := slots A X B
  patchQuotient f.re f.im T P H D (slotArgs T U V (phi P) x) (i*V+j) k η

def agrees (u v : QT n) (Q : PTm n) :=
  remainder u.re Q ≐ remainder v.re Q ⋏ remainder u.im Q ≐ remainder v.im Q

def movedRecovery (A X B : QBody) (U V T P H D x i j k p : PTm n) (η : QT n) :=
  let w := movedQuotient A X B U V T P H D x i j k η
  let v := scale (ZT.ofNat H) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) η w)
  agrees (moved A X B T U V (phi P) p x i j k) v (primePart p (P*(H*D)))

theorem moved_quotient (A X B : QBody) (U V T P H D l x i j k p : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l))
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (hr : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] lt p (succ (P*(H*D))))
    (h : Γ ⊢[PRAAx] movedSupport A X B U V T P (P*(H*D)) x η) :
    Γ ⊢[PRAAx] movedRecovery A X B U V T P H D x i j k p η := by
  have pos := Common.one_le_mul _ _ hp (Common.one_le_mul _ _ hh hd)
  have a := moved_rows A X B U V T P D l _ x η hp pos hn hc ht h
  have b := local_quotient _ _ _ T P H D _ _ _ p η hp hh hd hn (Order.mul_add_lt_mul hi hj) hk hr hb a
  have e := slots_at A X B T U V (phi P) p x i j k hj
  have q := part_positive p (P*(H*D)) hr
  exact .andI ((remainder_congr q e.andE₁).eqSymm.eqTrans b.andE₁)
    ((remainder_congr q e.andE₂).eqSymm.eqTrans b.andE₂)

#print axioms moved_estimate
#print axioms moved_rows
#print axioms moved_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
