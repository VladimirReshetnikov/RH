import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitRefinement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdaptedBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateInverse

/-! # Refining the first block of an adapted basis

Both changes of coordinates are integral. The refined first two
blocks together satisfy the first system of equations. Their first
block satisfies the second system as well. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9300

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalSplitRefinement (rectangularBlock refineMap refinement block_eq integer_block)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F G W L b e a m : PTm n}

def refined (c d : Adapted n) (a : PTm n) := hcatMat (d.columns a) c.last a (d.p+d.q) c.q

def restore (c d : Adapted n) (m : PTm n) :=
  refineMap d.toNew c.toNew (d.p+d.q) c.p c.q m

def forward (c d : Adapted n) (m : PTm n) :=
  matMul c.toOld (rectangularBlock d.toOld c.p (d.p+d.q) c.q) m (c.p+c.q) (d.p+d.q+c.q)

def result (c d : Adapted n) (F G W L b e a m : PTm n) :=
  let s := d.p+d.q+c.q
  let V := c.refined d a
  let Q := c.restore d m
  m ≐ s ⋏ c.p ≐ d.p+d.q ⋏
  matEq (matMul F (d.columns a) b a (d.p+d.q)) (zeroMat b (d.p+d.q)) b (d.p+d.q) ⋏
  matEq (matMul G d.first e a d.p) (zeroMat e d.p) e d.p ⋏
  integerRect (c.forward d m) m s ⋏ matEq (matMul W (c.forward d m) a m s) V a s ⋏
  integerRect Q s m ⋏ matEq (matMul V Q a s m) W a m ⋏
  matEq (matMul (matMul Q L s m a) V s a s) (identityMat s) s s

theorem refine_valid {c d : Adapted n}
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m)
    (hc : Γ ⊢[PRAAx] c.valid F W b a m) (hd : Γ ⊢[PRAAx] d.valid G c.first e a c.p) :
    Γ ⊢[PRAAx] c.result d F G W L b e a m := by
  unfold valid at hc hd
  ipra_rcases hc as ⟨mc,fc,ic,jc,old,back⟩
  ipra_rcases hd as ⟨pd,gd,id,jd,old',back'⟩
  have dim := mc.eqTrans (congrAdd pd (.eqRefl c.q))
  have fk := matEq_trans (matMul_congr_right F b a _ (matEq_symm old'))
    (matEq_trans (matEq_symm (matMul_assoc F c.first _ b a c.p _))
      (matEq_trans (matMul_congr_left _ b c.p _ fc) (matMul_zero_left _ _ _ _)))
  have both := refinement back back' jc jd
  refine .andI dim (.andI pd (.andI fk (.andI gd (.andI (integer_mul ic (integer_block c.q id))
    (.andI ?_ (.andI both.andE₁ (.andI both.andE₂ (coordinate_inverse inv both.andE₂ dim))))))))
  exact matEq_trans (matEq_symm (matMul_assoc W c.toOld _ a m _ _))
    (matEq_trans (matMul_congr_left _ a _ _ old) (block_eq c.last c.q old'))

theorem twice (F G b e : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m) :
    let c := choose F W b a m
    let d := choose G c.first e a c.p
    Γ ⊢[PRAAx] c.result d F G W L b e a m :=
  refine_valid inv (build F b inv) (build G e (first_inverse F b inv))

#print axioms twice

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted
