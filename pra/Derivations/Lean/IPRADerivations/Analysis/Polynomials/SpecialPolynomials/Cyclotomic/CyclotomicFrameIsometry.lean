import IPRADerivations.Algebra.QuadraticGramInverse
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameTests

/-! # A Gram identity from local frame tests

The same reverse operator that recovers each input coefficient
determines the pullback of the form. It suffices to check that
the reverse operator is adjoint for the two forms. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (slotArgs basisRow inverseRows adjointMod scaledCongr pullback pullbackArgs gram_of_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem frame_rows (R A B D : QBody) (e f c : ZT n) (T P U V x K p : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) c)
    (tests : Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K p) :
    let z := pairT p (operatorArgs T P U V x)
    Γ ⊢[PRAAx] inverseRows (operator R D) (operator A B) (-ZT.ofNat T) (ZT.ofNat one)
      c K (U*V*phi P) z z := by
  intro z
  unfold inverseRows z
  ipra_enter [ht] with [hp,hk,he,tests] using
    [operatorArgs,frameArgs,slotArgs,subst_pairT,phi,liftZ,ZT.subst_eq,ZT.subst_mul,
      ZT.subst_neg,ZT.subst_ofNat,subst_frameTests]
  ipra_scope t sh Δ
  have r := flat_inverse R A B D _ _ _ (sh T) (sh P) (sh U) (sh V) (sh x) (sh K) (sh p)
    t hp hk ht he tests
  exact QBody.local_basis (operator R D) (operator A B) _ _ _ _ _ _ _ _ hk r

def frameAdjoint (R A B D G H : QBody) (T P U V x K p g h : PTm n) :=
  let z := pairT p (operatorArgs T P U V x)
  adjointMod (operator A B) (operator R D) G H (-ZT.ofNat T) (ZT.ofNat one) K (U*V*phi P) z z g h

theorem frame_pullback (R A B D G H : QBody) (e f c : ZT n) (T P U V x K p g h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) c)
    (tests : Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K p)
    (adj : Γ ⊢[PRAAx] frameAdjoint R A B D G H T P U V x K p g h) :
    Γ ⊢[PRAAx] scaledCongr (pullback (operator A B) G) H c K (U*V*phi P)
      (pullbackArgs (-ZT.ofNat T) (ZT.ofNat one) (U*V*phi P) (pairT p (operatorArgs T P U V x)) g) h :=
  gram_of_inverse _ _ _ _ _ _ _ _ _ _ _ _ _ hk
    (frame_rows R A B D e f c T P U V x K p hp hk he tests) adj

#print axioms frame_rows
#print axioms frame_pullback

end LeanProofs.IPRA.Analysis.CyclotomicFrame
