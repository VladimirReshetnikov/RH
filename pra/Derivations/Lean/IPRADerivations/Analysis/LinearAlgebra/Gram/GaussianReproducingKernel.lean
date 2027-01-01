import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianIsometryPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Core.Chain

/-! # Commutation from a finite reproducing kernel

The relations W R = D B* and K W R = d B* suffice on the represented
columns. Sandwich the kernel identity by R* and R, then cancel the
nonzero real scalar d on the canonical output products. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianReproducingKernel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianProductCancellation (qmul_cancel_left)
open GaussianRationalConjugation (point point_canonical)
open GaussianRationalHorner (canonical canonical_congr qzero subst_canonical)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at rightMap_canonical
  matScale subst_matScale matScale_at matScale_congr rightMap_scale_left adjoint_scale same_refl)
open SpreadIsometryPairing (absorb_left)
open SpreadMatrixTrace (same row subst_same read chain flip pre post assoc reverse_product star)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N g b W B D K R Z Z' A d : PTm n}

/-- Weighted cross Gram matrix X* K Y. -/
def cross (K X Y N g : PTm n) :=
  rightMap (adjoint X N g) (rightMap K Y N N g) g N g

/-- Weighted row Gram matrix B D B*. -/
def rowGram (B D b N : PTm n) :=
  rightMap B (rightMap D (adjoint B b N) N N b) b N b

ipra_subst cross
ipra_subst rowGram

theorem cancel_scale {X Y : PTm n}
    (hd : Γ ⊢[PRAAx] canonical d) (nz : Γ ⊢[PRAAx] neg (d ≐ qzero))
    (hx : Γ ⊢[PRAAx] canonicalCells X N g) (hy : Γ ⊢[PRAAx] canonicalCells Y N g)
    (h : Γ ⊢[PRAAx] same (matScale d X N g) (matScale d Y N g) N g) :
    Γ ⊢[PRAAx] same X Y N g := by
  unfold same row
  ipra_enter [hi,hj] with [hd,nz,hx,hy,h] using
    [subst_canonical,subst_canonicalCells,subst_matScale,subst_same]
  exact qmul_cancel_left _ _ _ hd (canonical_at hx hi hj) (canonical_at hy hi hj) nz
    (ipra_chain [← matScale_at _ _ _ _ _ _ hi hj,read h hi hj,matScale_at _ _ _ _ _ _ hi hj])

/-- Adjoint transport through the cross Gram matrix, allowing raw input codes. -/
theorem cross_adjoint {L : PTm n} (X Y : PTm n)
    (h : Γ ⊢[PRAAx] same (adjoint K N N) L N N) :
    Γ ⊢[PRAAx] same (adjoint (cross K X Y N g) g g) (cross L Y X N g) g g := by
  let V := rightMap K Y N N g
  exact ipra_chain chain [
    reverse_product (adjoint X N g) V g N g,
    absorb (adjoint V N g) X g N g,
    post X g (reverse_product K Y N N g),
    assoc (adjoint Y N g) (adjoint K N N) X g N N g,
    pre (adjoint Y N g) g (post X g h)]

theorem rowGram_self (B : PTm n) (hD : Γ ⊢[PRAAx] same (adjoint D N N) D N N) :
    Γ ⊢[PRAAx] same (adjoint (rowGram B D b N) b b) (rowGram B D b N) b b := by
  let X := adjoint B b N
  have e : Γ ⊢[PRAAx] same (cross D X X N b) (rowGram B D b N) b b :=
    absorb_left B (rightMap D X N N b) b N b
  exact ipra_chain chain with flip [← star e, cross_adjoint X X hD, e]

/-- The left evaluation identity R* W* K Z = d B Z only needs the action
of K on the represented columns W R. -/
theorem reproduce (Z : PTm n)
    (hr : Γ ⊢[PRAAx] same (rightMap K (rightMap W R N g b) N N b)
      (matScale d (adjoint B b N) N b) N b)
    (hK : Γ ⊢[PRAAx] same (adjoint K N N) K N N)
    (realD : Γ ⊢[PRAAx] point d ≐ d) :
    Γ ⊢[PRAAx] same (rightMap (adjoint R g b) (cross K W Z N g) b g g)
      (matScale d (rightMap B Z b N g) b g) b g := by
  let U := rightMap W R N g b
  let T := adjoint B b N
  have left : Γ ⊢[PRAAx] same (rightMap (adjoint U N b) K b N N)
      (matScale d (adjoint T N b) b N) b N :=
    ipra_chain chain with flip [← pre (adjoint U N b) b hK, ← reverse_product K U N N b,
      star hr, adjoint_scale d T N b, matScale_congr realD (same_refl _ _ _)]
  let V := rightMap K Z N N g
  exact ipra_chain chain with flip [
    ← assoc (adjoint R g b) (adjoint W N g) V b g N g,
    ← post V g (reverse_product W R N g b),
    ← assoc (adjoint U N b) K Z b N N g,
    post Z g left, rightMap_scale_left d (adjoint T N b) Z b N g,
    matScale_congr (.eqRefl d) (absorb_left B Z b N g)]

/-- Evaluating a represented action at both ends returns d times its
product with the weighted row Gram matrix. -/
theorem sandwich_action
    (hw : Γ ⊢[PRAAx] same (rightMap W R N g b) (rightMap D (adjoint B b N) N N b) N b)
    (hr : Γ ⊢[PRAAx] same (rightMap K (rightMap W R N g b) N N b)
      (matScale d (adjoint B b N) N b) N b)
    (hz : Γ ⊢[PRAAx] same (rightMap A (rightMap B W b N g) b b g) (rightMap B Z b N g) b g)
    (hK : Γ ⊢[PRAAx] same (adjoint K N N) K N N)
    (realD : Γ ⊢[PRAAx] point d ≐ d) :
    Γ ⊢[PRAAx] same (cross (cross K W Z N g) R R g b)
      (matScale d (rightMap A (rowGram B D b N) b b b) b b) b b := by
  have action : Γ ⊢[PRAAx] same (rightMap (rightMap B Z b N g) R b g b)
      (rightMap A (rowGram B D b N) b b b) b b :=
    ipra_chain chain with flip [← post R b hz, assoc A (rightMap B W b N g) R b b g b,
      pre A b (assoc B W R b N g b), pre A b (pre B b hw)]
  exact ipra_chain chain with flip [
    ← assoc (adjoint R g b) (cross K W Z N g) R b g g b,
    post R b (reproduce Z hr hK realD),
    rightMap_scale_left d (rightMap B Z b N g) R b g b,
    matScale_congr (.eqRefl d) action]

/-- The actions on B W of A and its adjoint are adjoint for K on the
represented columns. Consequently A commutes with B D B*. -/
theorem commute
    (hw : Γ ⊢[PRAAx] same (rightMap W R N g b) (rightMap D (adjoint B b N) N N b) N b)
    (hr : Γ ⊢[PRAAx] same (rightMap K (rightMap W R N g b) N N b)
      (matScale d (adjoint B b N) N b) N b)
    (hk : Γ ⊢[PRAAx] same (rightMap (adjoint W N g) (rightMap K Z N N g) g N g)
      (rightMap (adjoint Z' N g) (rightMap K W N N g) g N g) g g)
    (hz : Γ ⊢[PRAAx] same (rightMap A (rightMap B W b N g) b b g) (rightMap B Z b N g) b g)
    (hz' : Γ ⊢[PRAAx] same (rightMap (adjoint A b b) (rightMap B W b N g) b b g)
      (rightMap B Z' b N g) b g)
    (hK : Γ ⊢[PRAAx] same (adjoint K N N) K N N)
    (hD : Γ ⊢[PRAAx] same (adjoint D N N) D N N)
    (realD : Γ ⊢[PRAAx] point d ≐ d) (nz : Γ ⊢[PRAAx] neg (d ≐ qzero)) :
    Γ ⊢[PRAAx] same (rightMap A (rowGram B D b N) b b b)
      (rightMap (rowGram B D b N) A b b b) b b := by
  let G := rowGram B D b N
  let T := adjoint A b b
  have turn := cross_adjoint (g := b) R R
    (chain (cross_adjoint (g := g) W Z' hK) (flip hk))
  have back : Γ ⊢[PRAAx] same (adjoint (rightMap T G b b b) b b) (rightMap G A b b b) b b :=
    ipra_chain chain [reverse_product T G b b b,
      post (adjoint T b b) b (rowGram_self B hD), absorb G A b b b]
  refine cancel_scale (canonical_congr realD.eqSymm (point_canonical _)) nz
    (rightMap_canonical _ _ _ _ _) (rightMap_canonical _ _ _ _ _) ?_
  exact ipra_chain chain with flip [← sandwich_action hw hr hz hK realD, ← turn,
    star (sandwich_action hw hr hz' hK realD), adjoint_scale d (rightMap T G b b b) b b,
    matScale_congr realD back]

#print axioms cancel_scale
#print axioms cross_adjoint
#print axioms rowGram_self
#print axioms reproduce
#print axioms sandwich_action
#print axioms commute

end LeanProofs.IPRA.Analysis.GaussianReproducingKernel
