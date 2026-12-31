import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxArray
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxClearing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerMatrix
import IPRADerivations.Foundations.SignedBinders

/-! # A common principal quotient for local trace entries

The assembled entry at each slot is exactly H η times a quadratic
integer. Reducing that equality at each prime recovers the original
local entries with the same quotient at all primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (entry liftQ liftZ principal_at quotient scale fraction_quotient)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_congr)
open ModularArithmetic.PrimePowerCRT (part_positive patchMatrix primePart)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_quotient (f g : ZB) (L T P H D x j i : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (h : Γ ⊢[PRAAx] rowTests f g L T P (P*(H*D)) x η) :
    let u := entry f g i (pairT j x)
    let w := quotient (-ZT.ofNat T) (ZT.ofNat one) η u (H*D)
    Γ ⊢[PRAAx] QT.eqFm u (scale (ZT.ofNat H) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) η w)) := by
  have q := Common.one_le_mul _ _ hh hd
  ipra_specialize h at j as r with [hj] using
    [rowTests,subst_mixedAt,subst_pairT,liftQ,liftZ,ZT.subst_inst_shift]
  have a := (mixed_forces_level f g T P (H*D) (pairT j x) η hp q).impE r
  ipra_rw [rank_phi P hp] at a using [subst_levelAt]
  exact fraction_quotient _ _ η _ D H hd hh hn (principal_at f g _ _ η _ _ _ i q hi a)

def patchQuotient (f g : ZB) (T P H D x j i : PTm n) (η : QT n) :=
  let K := P*(H*D)
  let y := entry (patchMatrix f) (patchMatrix g) i (pairT j (pairT K x))
  quotient (-ZT.ofNat T) (ZT.ofNat one) η y (H*D)

theorem local_quotient (f g : ZB) (L T P H D x j i p : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hr : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ (P*(H*D))))
    (h : Γ ⊢[PRAAx] rowTests (patchMatrix f) (patchMatrix g) L T P (P*(H*D))
      (pairT (P*(H*D)) x) η) :
    let u := entry f g i (pairT j (pairT p x))
    let w := patchQuotient f g T P H D x j i η
    let v := scale (ZT.ofNat H) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) η w)
    let Q := primePart p (P*(H*D))
    Γ ⊢[PRAAx] remainder u.re Q ≐ remainder v.re Q ⋏ remainder u.im Q ≐ remainder v.im Q := by
  have hk := Common.one_le_mul _ _ hp (Common.one_le_mul _ _ hh hd)
  have hq := part_positive p (P*(H*D)) hr
  have a := row_quotient _ _ L T P H D _ j i η hp hh hd hn hj hi h
  have m := fun c => (ModularArithmetic.PrimePowerCRT.matrix_at c _ x p j i hk hr hlt).eqSymm
  exact .andI ((m f).eqTrans (remainder_congr hq a.andE₁)) ((m g).eqTrans (remainder_congr hq a.andE₂))

#print axioms row_quotient
#print axioms local_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
