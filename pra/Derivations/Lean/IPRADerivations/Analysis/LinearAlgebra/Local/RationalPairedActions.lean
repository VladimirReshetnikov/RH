import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEffectSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChangeMarking

/-! # Dual actions induced by an ambient isometry

If two families of columns pair to the identity, applying an isometry
to both preserves that pairing. Expressing the two images in their own
coordinates gives the inverse transpose relation at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (integralRect_transpose transpose_congr_matEq transpose_identityMat)
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s m b G H B C F D J L : PTm n}

theorem pairing_of_section (hp : Γ ⊢[PRAAx] prime p) (ib : Γ ⊢[PRAAx] integralRect p B m b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (gf : Γ ⊢[PRAAx] modAt p s (matMul G F m m b) (transpose C b m) m b) :
    Γ ⊢[PRAAx] modAt p s (matMul (matMul (transpose B m b) G b m m) F b m b) (identityMat b) b b := by
  refine congrAt hp (leftAt hp (integralRect_transpose _ _ _ _ ib) gf) ?_ ?_
  · ipra_mat_mul
  exact matEq_trans (matEq_symm (RationalMatrixTranspose.transpose_matMul _ _ _ _ _))
    (matEq_trans (transpose_congr_matEq cb) (transpose_identityMat b))

theorem paired_actions (hp : Γ ⊢[PRAAx] prime p)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iF : Γ ⊢[PRAAx] integralRect p F m b)
    (ij : Γ ⊢[PRAAx] integralRect p J b b) (il : Γ ⊢[PRAAx] integralRect p L b b)
    (iso : Γ ⊢[PRAAx] modAt p s (matMul (matMul (transpose H m m) G m m m) H m m m) G m m)
    (hb : Γ ⊢[PRAAx] modAt p s (matMul H B m m b) (matMul B J m b b) m b)
    (hf : Γ ⊢[PRAAx] modAt p s (matMul H F m m b) (matMul F L m b b) m b)
    (pair : Γ ⊢[PRAAx] modAt p s (matMul (matMul (transpose B m b) G b m m) F b m b)
      (identityMat b) b b) :
    Γ ⊢[PRAAx] modAt p s (matMul (transpose J b b) L b b b) (identityMat b) b b := by
  have start := rightAt hp (leftAt hp (integralRect_transpose _ _ _ _ ij) (symmAt hp pair)) il
  have fl := integralRect_matMul _ _ _ _ _ _ hp iF il
  have left := rightAt hp (transposeAt hp (symmAt hp hb)) (integralRect_matMul _ _ _ _ _ _ hp ig fl)
  have bh := integralRect_transpose _ _ _ _ (integralRect_matMul _ _ _ _ _ _ hp ih ib)
  have right := leftAt hp (integralRect_matMul _ _ _ _ _ _ hp bh ig) (symmAt hp hf)
  have last := rightAt hp (leftAt hp (integralRect_transpose _ _ _ _ ib) iso) iF
  refine transAt hp (congrAt hp start ?_ ?_) (transAt hp left
    (transAt hp (congrAt hp right ?_ ?_) (transAt hp last pair))) <;> ipra_mat_expr

/-- Compression determines the valuation. A well-formed representative
then passes the denominator test for integrality. -/
theorem chartAction.integral (hp : Γ ⊢[PRAAx] prime p) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (wj : Γ ⊢[PRAAx] wellFormedRect J b b) (j : Γ ⊢[PRAAx] chartAction p s H J B C m b) :
    Γ ⊢[PRAAx] integralRect p J b b := by
  have eq : Γ ⊢[PRAAx] modAt p s J (matMul C (matMul H B m m b) b m b) b b := by
    refine congrAt hp (leftAt hp ic (symmAt hp j.andE₁)) ?_ (matEq_refl _ _ _)
    ipra_mat_expr [cb]
  have i := integralRect_matMul _ _ _ _ _ _ hp ic (integralRect_matMul _ _ _ _ _ _ hp ih ib)
  exact integral_of_bound hp wj (from_difference hp (lowerAt (zero_le _) eq) (of_integral hp i))

theorem chartAction.paired (hp : Γ ⊢[PRAAx] prime p)
    (ig : Γ ⊢[PRAAx] integralRect p G m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (ij : Γ ⊢[PRAAx] integralRect p J b b) (il : Γ ⊢[PRAAx] integralRect p L b b)
    (charts : Γ ⊢[PRAAx] disjointCharts p B C F D m b b)
    (j : Γ ⊢[PRAAx] chartAction p s H J B C m b)
    (l : Γ ⊢[PRAAx] chartAction p s H L F D m b)
    (iso : Γ ⊢[PRAAx] modAt p s (matMul (matMul (transpose H m m) G m m m) H m m m) G m m)
    (gf : Γ ⊢[PRAAx] modAt p s (matMul G F m m b) (transpose C b m) m b) :
    Γ ⊢[PRAAx] modAt p s (matMul (transpose J b b) L b b b) (identityMat b) b b := by
  unfold disjointCharts at charts
  ipra_obtain ⟨ib,_,iF,_,cb,_,_,_⟩ := charts
  exact paired_actions hp ig ih ib iF ij il iso j.andE₁ l.andE₁ (pairing_of_section hp ib cb gf)

#print axioms pairing_of_section
#print axioms paired_actions
#print axioms chartAction.integral
#print axioms chartAction.paired

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
