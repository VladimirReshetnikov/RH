import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneLabel

/-! # Removing the two scaling factors of a local projector

An ambient equation at precision e+(e+k) gives a rectangular
equation at precision k. The scale on the prescribed label
survives both cancellations. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 18900

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_comm scaleMat_congr_matEq)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k e H A V W X Y m b r K B C D U Z : PTm n}

def twice (p e X m : PTm n) :=
  let c := natCode (pw p e)
  scaleMat c (scaleMat c X m m) m m

ipra_subst twice [subst_scaleMat,subst_natCode,subst_ap2]

theorem commute_twice (p e s X m : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (twice p e X m) m m) (twice p e (scaleMat s X m m) m) m m :=
  matEq_trans (scaleMat_comm _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_comm _ _ _ _ _))

theorem remove_square (hp : Γ ⊢[PRAAx] prime p)
    (xy : Γ ⊢[PRAAx] modAt p (e+(e+k)) Y (twice p e X m) m m)
    (eq : Γ ⊢[PRAAx] modAt p (e+(e+k))
      (matAdd (twice p e V m) (scaleMat (natCode H) Y m m) m m) (twice p e W m) m m) :
    Γ ⊢[PRAAx] modAt p k (matAdd V (scaleMat (natCode H) X m m) m m) W m m := by
  have s := congrAt hp (scaleAt H hp xy) (matEq_refl _ _ _) (commute_twice _ _ _ _ _)
  have l := addAt hp (eqAt hp (matEq_refl (twice p e V m) m m)) s
  refine cancelPowerAt (e := e) hp (cancelPowerAt (e := e) hp
    (congrAt hp (transAt hp (symmAt hp l) eq) ?_ (matEq_refl _ _ _)))
  unfold twice
  ipra_mat_expr

theorem local_sylvester (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (id : Γ ⊢[PRAAx] integralRect p D m r) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D r m r) (identityMat r) r r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ix : Γ ⊢[PRAAx] integralRect p X b r)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat (e+(e+k))))
    (ab : Γ ⊢[PRAAx] modAt p (e+(e+k)) (matMul A B m m b)
      (scaleMat (natCode (pw p e)) B m b) m b)
    (za : Γ ⊢[PRAAx] bound p (matMul Z A m m m) m m (ZT.ofNat (e+k)))
    (az : Γ ⊢[PRAAx] modAt p (e+k) (matMul A Z m m m) (scaleMat (natCode (pw p e)) Z m m) m m)
    (eq : let Y := sandwich (pw p e) A (embed B U X m b r) m
      Γ ⊢[PRAAx] modAt p (e+(e+k))
        (matAdd (twice p e (matMul K Z m m m) m) (scaleMat (natCode H) Y m m) m m)
        (twice p e (matMul Z K m m m) m) m m) :
    let W := compress C B K m b b
    let T := compress U D K m r r
    let z := compress C D Z m b r
    Γ ⊢[PRAAx] modAt p k (matAdd (matMul W z b b r) (scaleMat (natCode H) X b r) b r)
      (matMul z T b r r) b r := by
  have lo : Γ ⊢[PRAAx] le (e+k) (e+(e+k)) := le_add_left _ _
  have ua' := bound_mono (s := ZT.ofNat (e+k)) (le_congr (add_zero _).eqSymm (add_zero _).eqSymm lo) ua
  have blocks := radical_blocks hp iz iu ib ua' (lowerAt lo ab) za az
  have h := remove_square hp (sandwich_embed hp ia ib iu ix ua ab) eq
  refine congrAt hp (compress_equation hp ik ic id part blocks.andE₁ blocks.andE₂ h)
    ?_ (matEq_refl _ _ _)
  unfold compress embed
  ipra_mat_expr [cb,ud]

#print axioms commute_twice
#print axioms remove_square
#print axioms local_sylvester

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
