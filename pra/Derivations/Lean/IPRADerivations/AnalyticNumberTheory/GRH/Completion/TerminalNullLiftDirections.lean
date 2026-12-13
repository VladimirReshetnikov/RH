import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackLiftMatrix

/-! Use the same basis over the lifted monic algebra. Its determinant has a certified inverse, and every live row of the lifted directions reduces to the computed field row. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem change_reduce (p D S H g U h m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] sameRow p D (liftMatrix p D S H g U h h m) (matrix p D S g U h h m) i m := by
  unfold sameRow
  ipra_enter [hk] with [hp,hD,hi] using [Fermat.subst_prime,subst_fieldCell,subst_liftMatrix,subst_matrix]
  ipra_scope k sh Δ shifting [p,D,S,H,g,U,h,m,i]
  exact (field_lift_matrix p' D' S' H' g' U' h' h' m' i' k hp hD hi hk).eqTrans
    (field_matrix p' D' S' g' U' h' h' m' i' k hp hi hk).eqSymm

def Site.liftRows (s : Site n) (p D S H m J N h : PTm n) :=
  liftMatrix p D S H (s.basisAt p D S m J N h) s.raw h h m

def Site.divisible (s t : Site n) (p D S H m J N e h h' i j : PTm n) :=
  multiple p D (liftPairing p D S H e (s.liftRows p D S H m J N h) (t.liftRows p D S H m J N h') i j m)

theorem Site.lift_unit (s : Site n) (p D S H m J N h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) :
    let X := liftDet p D S H (s.basisAt p D S m J N h) h
    Γ ⊢[PRAAx] liftMul p D S H X (liftInverse p D S H X) ≐ unit (liftPacket p D S H) :=
  lift_det_inverse p D S H _ h hp hD (s.basis_unit p D S m J N h hp hD hh)

theorem Site.lift_pair (s t : Site n) (p D S H m J N e h h' i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h')
    (z : Γ ⊢[PRAAx] s.paired t p D S m J N e h h' i j) :
    Γ ⊢[PRAAx] s.divisible t p D S H m J N e h h' i j :=
  pairing_divisible p D S H e _ _ _ _ i j m hp hD
    (change_reduce p D S H (s.basisAt p D S m J N h) s.raw h m i hp hD hi)
    (change_reduce p D S H (t.basisAt p D S m J N h') t.raw h' m j hp hD hj) z

#print axioms change_reduce
#print axioms Site.lift_unit
#print axioms Site.lift_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
