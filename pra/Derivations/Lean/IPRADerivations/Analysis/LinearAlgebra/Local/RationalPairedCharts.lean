import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedActions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPatchPreservation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedSkew
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartCommutation

/-! # A pair of local charts for a symmetric form

The two column families are paired with each other's row maps
at the chosen precision. This gives the inverse transpose test
for an isometry, and a common patch preserving the form and all
operators acting by scalars in the two charts. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt subst_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p s a k G H J L A B C F D X t u m b : PTm n}

def pairedCharts (p s G B C F D m b : PTm n) :=
  disjointCharts p B C F D m b b ⋏
  modAt p s (matMul G B m m b) (transpose D b m) m b ⋏
  modAt p s (matMul G F m m b) (transpose C b m) m b

ipra_subst pairedCharts [subst_disjointCharts,subst_modAt,subst_matMul,subst_transpose]

def pairedMap (B C F D X m b : PTm n) := chartSum B C F D X (dualMove X b) m b b

ipra_subst pairedMap [subst_chartSum,subst_dualMove]

theorem pairedCharts.actions (hp : Γ ⊢[PRAAx] prime p)
    (ch : Γ ⊢[PRAAx] pairedCharts p s G B C F D m b)
    (ig : Γ ⊢[PRAAx] integerRect G m m) (ih : Γ ⊢[PRAAx] integerRect H m m)
    (iso : Γ ⊢[PRAAx] modAt p s (matMul (matMul (transpose H m m) G m m m) H m m m) G m m)
    (ij : Γ ⊢[PRAAx] integralRect p J b b) (wl : Γ ⊢[PRAAx] wellFormedRect L b b)
    (j : Γ ⊢[PRAAx] chartAction p s H J B C m b)
    (l : Γ ⊢[PRAAx] chartAction p s H L F D m b) :
    Γ ⊢[PRAAx] integralRect p L b b ⋏
      modAt p s (matMul (transpose J b b) L b b b) (identityMat b) b b := by
  have h := integral_of_integer hp ih
  have c := ch.andE₁
  unfold disjointCharts at c
  ipra_obtain ⟨_,_,iF,iD,_,df,_⟩ := c
  have il := chartAction.integral hp h iF iD df wl l
  exact .andI il (chartAction.paired hp (integral_of_integer hp ig) h ij il ch.andE₁
    j l iso ch.andE₂.andE₂)

theorem disjointCharts.paired_square_zero (hp : Γ ⊢[PRAAx] prime p)
    (ch : Γ ⊢[PRAAx] disjointCharts p B C F D m b b)
    (ix : Γ ⊢[PRAAx] integralRect p X b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X b b b) (zeroMat b b) b b) :
    let N := pairedMap B C F D X m b
    Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m := by
  ipra_obtain ⟨ib,ic,iF,iD,cb,df,cf,db⟩ := ch
  exact (paired_chart hp ib ic iF iD ix cb df cf db sq).andE₂.andE₁

theorem pairedCharts.form (h d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ch : Γ ⊢[PRAAx] pairedCharts p (a+(a+k)) G B C F D m b)
    (ig : Γ ⊢[PRAAx] integerRect G m m)
    (sym : Γ ⊢[PRAAx] matEq (transpose G m m) G m m)
    (ix : Γ ⊢[PRAAx] integralRect p X b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X b b b) (zeroMat b b) b b) :
    let V := complement (patchMove p a h d (pairedMap B C F D X m b) m) m
    let T := matMul (matMul (transpose V m m) G m m m) V m m m
    Γ ⊢[PRAAx] integerRect T m m ⋏ modAt p k T G m m := by
  ipra_obtain ⟨_,ic,_,iD,_⟩ := ch.andE₁
  have skew := paired_chart_skew_symmetric hp sym ic iD ix ch.andE₂.andE₁ ch.andE₂.andE₂
  exact patchMove_skew h d hp (disjointCharts.paired_square_zero hp ch.andE₁ ix sq) ig skew

theorem disjointCharts.scalar_action (h d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ch : Γ ⊢[PRAAx] disjointCharts p B C F D m b b)
    (ia : Γ ⊢[PRAAx] integerRect A m m)
    (ix : Γ ⊢[PRAAx] integralRect p X b b)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X b b b) (zeroMat b b) b b)
    (ab : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul A B m m b) (scaleMat t B m b) m b)
    (ca : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul C A b m m) (scaleMat t C b m) b m)
    (af : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul A F m m b) (scaleMat u F m b) m b)
    (da : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul D A b m m) (scaleMat u D b m) b m) :
    let T := movedAction A (patchMove p a h d (pairedMap B C F D X m b) m) m
    Γ ⊢[PRAAx] integerRect T m m ⋏ modAt p k T A m m := by
  ipra_obtain ⟨ib,ic,iF,iD,_⟩ := ch
  have e := chartSum_scalar_commuting hp ib ic iF iD ix (dualMove_integral hp ix) ab ca af da
  exact patchMove_commuting h d hp (disjointCharts.paired_square_zero hp ch ix sq) ia e

#print axioms pairedCharts.actions
#print axioms disjointCharts.paired_square_zero
#print axioms pairedCharts.form
#print axioms disjointCharts.scalar_action

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
