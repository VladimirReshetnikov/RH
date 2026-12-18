import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeCutoff
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalEigenvalueCount
import IPRADerivations.Foundations.BoundedRetention

/-!
# Computing the exact depth of a rational matrix

Bounded search for the first failed Smith quotient test computes the
largest r for which X is a right multiple of W^r over the local integers.
Reaching the cutoff detects the zero matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bit_subst bit_zero_iff bit_nonzero_iff)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power)
open private integralRectB from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalEigenvalueCount
open RationalLocalInversion (localSmithInv)
open RationalMatrixAlgebra
open RationalMatrixValuation (nilpotentAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m W X r d : PTm n}

private def test : BFm 5 :=
  let p := var (n := 5) 0
  let W := var (n := 5) 1
  let m := var (n := 5) 2
  let X := var (n := 5) 3
  let r := var (n := 5) 4
  integralRectB p (matMul X (localSmithInv p (power W m (succ r)) m) m m m) m m

private theorem test_eval : formula test = depth (var 0) (var 1) (var 2) (var 3) (succ (var 4)) := rfl

private def check (p W m X r : PTm n) := bit test ![p,W,m,X,r]
ipra_subst check [bit_subst]

private def data (p W m X : PTm n) := pairT (pairT p W) (pairT m X)

private def checkBody : PTm 2 :=
  let y := var (n := 2) 1
  check (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y)) (sndT (sndT y)) (var 0)

private theorem check_at (p W m X r : PTm n) :
    Γ ⊢[PRAAx] inst2 checkBody r (data p W m X) ≐ check p W m X r := by
  ipra_eval [checkBody,data,subst_check]

private theorem earlier (h : Γ ⊢[PRAAx] neg (inst2 checkBody r (data p W m X) ≐ zero)) :
    Γ ⊢[PRAAx] depth p W m X (succ r) := by
  have e := (bit_nonzero_iff (Γ := Γ) test ![p,W,m,X,r]).iffMp
    (.impI (h.wk.impE ((check_at _ _ _ _ _).eqTrans Prf.hyp0)))
  simpa [test_eval,subst_depth] using e

private theorem failed (h : Γ ⊢[PRAAx] inst2 checkBody r (data p W m X) ≐ zero) :
    Γ ⊢[PRAAx] neg (depth p W m X (succ r)) := by
  have e := (bit_zero_iff test ![p,W,m,X,r]).iffMp ((check_at _ _ _ _ _).eqSymm.eqTrans h)
  simpa [test_eval,subst_depth,neg] using e

def order (p W m X d : PTm n) :=
  Search.mu checkBody (height p X m * d) (data p W m X)
ipra_subst order [Search.mu,data,subst_height]

theorem depth_order (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (W : PTm n) :
    Γ ⊢[PRAAx] depth p W m X (order p W m X d) := by
  ipra_cases (zero_or_succ (order p W m X d)) as [h0,hs] with [hp,x]
  · ipra_rw [h0] using [subst_depth]
    exact depth_zero _ hp x
  · have h := lt_congr (.eqRefl _) hs.eqSymm (le_refl _)
    have a := earlier (Search.search_minimal (f := checkBody) h)
    ipra_rw [← hs] at a using [subst_depth]
    exact a

theorem order_spec (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] basis p W m)
    (nil : Γ ⊢[PRAAx] nilpotentAt p W m d) (x : Γ ⊢[PRAAx] integralRect p X m m) :
    let k := order p W m X d
    let limit := height p X m * d
    Γ ⊢[PRAAx] ((k ≐ limit) ⋏ matEq X (zeroMat m m) m m) ⋎
      (lt k limit ⋏ depth p W m X k ⋏ neg (depth p W m X (succ k))) := by
  have a := depth_order d hp x W
  have s := Search.search_spec (Γ := Γ) (f := checkBody) (height p X m*d) zero (data p W m X)
  ipra_cases (lt_or_eq_of_le s.andE₁) as [hit,last] with [s,a,hp,w,nil]
  · exact .orI₂ (.andI hit (.andI a (failed (s.andE₂.andE₁.impE hit))))
  · have eq : _ ⊢[PRAAx] order p W m X d ≐ height p X m*d := last
    ipra_rw [eq] at a using [subst_depth]
    exact .orI₁ (.andI eq (zero_of_depth hp w nil a))

#print axioms depth_order
#print axioms order_spec

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
