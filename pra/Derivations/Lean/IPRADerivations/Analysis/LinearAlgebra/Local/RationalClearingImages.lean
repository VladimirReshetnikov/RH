import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedClearing

/-! # A uniform clearing estimate for selected images of a block family

Test each original block with one rectangular map. A common per-block
allowance pays for the image of any list selected by absorption.
A scalar map gives the corresponding shifted carry estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (subMat subst_subMat)
open RationalMatrixAlgebra
open RationalLocalDefect (matMul_subMat_cols)
open RationalLocalOptimalCarry (clearCost_congr_matEq optCarryCost)
open RationalLocalInversion (scalarMat scaleMat_eq_mul_left)
open RationalOrthogonalBasis (absorbIdxMatch)
open RationalSelectedColumns (selected_clear_cost)
open RationalPrimeValuation (ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageAllowances (p A W L m k t e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift t) ⟶
    le (clearCost (Syn.shift p)
      (matMul (Syn.shift A) (subMat (Syn.shift W) zero (Syn.shift k*var 0)
        (Syn.shift m) (Syn.shift k)) (Syn.shift L) (Syn.shift m) (Syn.shift k))
      (Syn.shift L) (Syn.shift k)) (Syn.shift e))

ipra_subst imageAllowances [subst_clearCost,subst_subMat,subst_matMul,Syn.subst_shift,Syn.shift_subst]

theorem image_at {p A W L m k t e j : PTm n}
    (cost : Γ ⊢[PRAAx] imageAllowances p A W L m k t e) (hi : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A (subMat W zero (k*j) m k) L m k) L k) e := by
  ipra_elim cost at j with [hi] using [imageAllowances,subst_clearCost,subst_subMat,subst_matMul]

theorem clearCost_images (p A W L m k t e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (cost : Γ ⊢[PRAAx] imageAllowances p A W L m k t e) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A W L m (k*t)) L (k*t)) (e*t) := by
  apply clearCost_blocks _ _ _ _ _ _ hp
  unfold blockAllowances
  ipra_enter [hi] with [hp,cost] using [subst_prime,subst_imageAllowances,
    subst_clearCost,subst_matMul,subst_subMat]
  ipra_scope j sh Δ shifting [p,A,W,L,m,k,t]
  have fit : Δ ⊢[PRAAx] le (k'*j+k') (k'*t') :=
    le_congr (mul_succ k' j) (.eqRefl _) (mul_le_mul_left k' hi)
  exact le_congr (clearCost_congr_matEq p' _ _ L' k' hp
    (matMul_subMat_cols A' W' L' m' (k'*j) k' (k'*t') fit)) (.eqRefl _) (image_at cost hi)

theorem selected_images (p A B W L m k t e u idx c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (cost : Γ ⊢[PRAAx] imageAllowances p A W L m k t e)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c (k*t)) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A (subMat B zero u m c) L m c) L c) (e*t) :=
  le_trans (selected_clear_cost _ _ _ _ _ _ _ _ _ _ hp sel)
    (clearCost_images _ _ _ _ _ _ _ _ hp cost)

theorem carryCost_images (p W m k t e : PTm n) (b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (cost : Γ ⊢[PRAAx] imageAllowances p (scalarMat (ratio p b.neg b.pos) m) W m m k t e) :
    Γ ⊢[PRAAx] le (optCarryCost p W m (k*t) b) (e*t) :=
  le_congr (clearCost_congr_matEq p _ _ m (k*t) hp
    (scaleMat_eq_mul_left (ratio p b.neg b.pos) W m (k*t))).eqSymm (.eqRefl _)
    (clearCost_images _ _ _ _ _ _ _ _ hp cost)

#print axioms clearCost_images
#print axioms selected_images
#print axioms carryCost_images

end LeanProofs.IPRA.Analysis.RationalLocalClearing
