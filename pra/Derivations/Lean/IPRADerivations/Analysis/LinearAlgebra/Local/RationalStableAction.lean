import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSignedMatrixScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Endomorphisms on one fixed local lattice

Use the same coordinates for all summands and factors. Sums retain
a common lower valuation bound and products add the signed bounds.
Rectangular tests can give these coordinates by taking a row basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat matAdd matNeg)
open RationalFullRankSolver (fullColumns left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (bound subst_bound of_equal of_integral bound_mono change_bound
  zero_bound sum_bound neg_bound product bound_scale bound_ratio
  integral_of_scaled_bound bound_of_scaled_integral)
open RationalPrimeSumFloor (atLeast)
open RationalPrimeValuation (ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B X Y C D L m c : PTm n} {s t : ZT n}

/-- In the coordinates given by B, every entry of X has valuation at least t.
Full rank of B is supplied separately. -/
def stableAt (p B X m : PTm n) (t : ZT n) :=
  bound p (conjugate B X m) m m t

ipra_subst stableAt [subst_bound,subst_conjugate]

theorem stable_mono (st : Γ ⊢[PRAAx] zle s t) (x : Γ ⊢[PRAAx] stableAt p B X m t) :
    Γ ⊢[PRAAx] stableAt p B X m s :=
  bound_mono st x

theorem stable_change (st : Γ ⊢[PRAAx] s.eq t) (x : Γ ⊢[PRAAx] stableAt p B X m t) :
    Γ ⊢[PRAAx] stableAt p B X m s :=
  change_bound st x

theorem stable_congr (hp : Γ ⊢[PRAAx] prime p) (e : Γ ⊢[PRAAx] matEq X Y m m)
    (y : Γ ⊢[PRAAx] stableAt p B Y m t) : Γ ⊢[PRAAx] stableAt p B X m t := by
  refine of_equal hp ?_ y
  unfold conjugate
  ipra_mat_mul [e]

theorem stable_zero (B m : PTm n) (t : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] stableAt p B (zeroMat m m) m t := by
  refine of_equal hp ?_ (zero_bound p m m t)
  unfold conjugate
  ipra_mat_expr

theorem stable_identity (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns B m m) :
    Γ ⊢[PRAAx] stableAt p B (identityMat m) m (ZT.ofNat zero) := by
  refine of_equal hp ?_ (of_integral hp (integralRect_identityMat p m hp))
  unfold conjugate
  ipra_mat_mul [right_of_equal_width (.eqRefl m) (left_inverse B m m rank)]

theorem stable_add (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] stableAt p B X m t) (y : Γ ⊢[PRAAx] stableAt p B Y m t) :
    Γ ⊢[PRAAx] stableAt p B (matAdd X Y m m) m t := by
  refine of_equal hp ?_ (sum_bound hp x y)
  unfold conjugate
  ipra_mat_expr

theorem stable_neg (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] stableAt p B X m t) :
    Γ ⊢[PRAAx] stableAt p B (matNeg X m m) m t := by
  refine of_equal hp ?_ (neg_bound hp x)
  unfold conjugate
  ipra_mat_expr

theorem stable_sub (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] stableAt p B X m t) (y : Γ ⊢[PRAAx] stableAt p B Y m t) :
    Γ ⊢[PRAAx] stableAt p B (matSub X Y m m) m t :=
  stable_add hp x (stable_neg hp y)

theorem stable_mul (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns B m m)
    (x : Γ ⊢[PRAAx] stableAt p B X m s) (y : Γ ⊢[PRAAx] stableAt p B Y m t) :
    Γ ⊢[PRAAx] stableAt p B (matMul X Y m m m) m (s+t) := by
  refine of_equal hp ?_ (product hp x y)
  unfold conjugate
  ipra_mat_mul [left_inverse B m m rank]

theorem conjugate_scale (c B X m : PTm n) :
    Γ ⊢[PRAAx] matEq (conjugate B (scaleMat c X m m) m)
      (scaleMat c (conjugate B X m) m m) m m := by
  unfold conjugate
  ipra_mat_expr

theorem stable_scale (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] atLeast p s c)
    (x : Γ ⊢[PRAAx] stableAt p B X m t) :
    Γ ⊢[PRAAx] stableAt p B (scaleMat c X m m) m (s+t) :=
  of_equal hp (conjugate_scale _ _ _ _) (bound_scale hp h x)

theorem stable_ratio (s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] stableAt p B X m t) :
    Γ ⊢[PRAAx] stableAt p B (scaleMat (ratio p s.pos s.neg) X m m) m (s+t) :=
  of_equal hp (conjugate_scale _ _ _ _) (bound_ratio s hp x)

theorem stable_iff_scaled (B X m : PTm n) (t : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (stableAt p B X m t)
      (integralRect p (conjugate B (scaleMat (ratio p t.neg t.pos) X m m) m) m m) := by
  have e := conjugate_scale (Γ := Γ) (ratio p t.neg t.pos) B X m
  refine .andI (.impI ?_) (.impI ?_)
  · exact integralRect_congr_matEq _ _ _ _ _ hp.wk (wellFormedRect_matMul _ _ _ _ _)
      e.wk (integral_of_scaled_bound (s := t) hp.wk Prf.hyp0)
  · exact bound_of_scaled_integral (s := t) hp.wk (integralRect_congr_matEq _ _ _ _ _ hp.wk
      (wellFormedRect_scaleMat _ _ _ _) (matEq_symm e.wk) Prf.hyp0)

theorem stable_of_transport (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns C L m)
    (act : Γ ⊢[PRAAx] matEq (matMul C (scaleMat (ratio p t.neg t.pos) X m m) L m m)
      (matMul D C L L m) L m)
    (h : Γ ⊢[PRAAx] integralRect p D L L) :
    Γ ⊢[PRAAx] stableAt p (rowBasis p C L m) X m t :=
  (stable_iff_scaled (rowBasis p C L m) X m t hp).iffMpr (row_transport hp rank rank act h)

theorem stable_of_bound (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns C L m)
    (act : Γ ⊢[PRAAx] matEq (matMul C X L m m) (matMul D C L L m) L m)
    (h : Γ ⊢[PRAAx] bound p D L L t) :
    Γ ⊢[PRAAx] stableAt p (rowBasis p C L m) X m t := by
  refine stable_of_transport (t := t) hp rank ?_ (integral_of_scaled_bound hp h)
  ipra_mat_expr [act]

theorem scaled_of_stable (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns B m m)
    (x : Γ ⊢[PRAAx] stableAt p B X m t) :
    Γ ⊢[PRAAx] scaledLattice p X m t :=
  lattice_of_conjugate (X := scaleMat (ratio p t.neg t.pos) X m m) rank
    ((stable_iff_scaled B X m t hp).iffMp x)

#print axioms stable_add
#print axioms stable_mul
#print axioms stable_ratio
#print axioms stable_of_transport
#print axioms stable_of_bound
#print axioms scaled_of_stable

end LeanProofs.IPRA.Analysis.RationalLocalLattice
