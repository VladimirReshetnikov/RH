import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChangeMarking
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Integer matrices after changing a lattice at one prime

For an integer action or form the only remaining integrality test is
at the prime of the patch. At every other prime the marking theorem
applies at depth zero, independently of the level. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalIndependentColumns (complement subst_complement)
open RationalIntegralBlocks (integerRect subst_integerRect rectTests integer_of_rectTests
  integral_of_integer)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k D X A m : PTm n}

private theorem patch_depth_zero (q D : PTm n) : Γ ⊢[PRAAx] dvd (pw q zero) D :=
  dvd_congr_left (pw_zero q).eqSymm (dvd_of_multiple (one_mul D).eqSymm)

theorem patchMove_action_integer (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integerRect A m m)
    (iy : Γ ⊢[PRAAx] integralRect p (movedAction A (patchMove p a k D X m) m) m m) :
    Γ ⊢[PRAAx] integerRect (movedAction A (patchMove p a k D X m) m) m m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hq] with [hp,ia,iy] using [rectTests,subst_prime,subst_integerRect,
    subst_integralRect,subst_movedAction,subst_patchMove]
  ipra_rcases eq_or_ne (var 0) (Syn.shift p) as hit | ne with [hp,hq,ia,iy]
  · exact integralRect_congr hit.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) iy
  exact (patchMove_action_away (Syn.shift a) (Syn.shift k) (Syn.shift X) hp hq ne
    (patch_depth_zero _ (Syn.shift D)) (integral_of_integer hq ia)).andE₁

theorem patchMove_form_integer (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integerRect A m m)
    (iy : let V := complement (patchMove p a k D X m) m
          Γ ⊢[PRAAx] integralRect p (matMul (matMul (transpose V m m) A m m m) V m m m) m m) :
    let V := complement (patchMove p a k D X m) m
    Γ ⊢[PRAAx] integerRect (matMul (matMul (transpose V m m) A m m m) V m m m) m m := by
  dsimp only at iy ⊢
  apply integer_of_rectTests
  ipra_enter [_bound,hq] with [hp,ia,iy] using [rectTests,subst_prime,subst_integerRect,
    subst_integralRect,subst_matMul,subst_transpose,subst_complement,subst_patchMove]
  ipra_rcases eq_or_ne (var 0) (Syn.shift p) as hit | ne with [hp,hq,ia,iy]
  · exact integralRect_congr hit.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) iy
  exact (patchMove_form_away (Syn.shift a) (Syn.shift k) (Syn.shift X) hp hq ne
    (patch_depth_zero _ (Syn.shift D)) (integral_of_integer hq ia)).andE₁

#print axioms patchMove_action_integer
#print axioms patchMove_form_integer

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
