import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGridInverse

/-! # The two rational matrices of a cyclotomic point

The coefficient table and its adjoint give the cleared matrix and
its cleared inverse, with the same factor at every prime. The product
identity thus holds before a working modulus is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 55000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open CyclotomicPowerColumn (baseTransport subst_baseTransport)
open CyclotomicPowerMatrix (pairedConjugation subst_pairedConjugation)
open RationalDoubleCoset (traceBasis subst_traceBasis isometricPoint subst_isometricPoint isometric_at)
open RationalKrylovMatrix (krylov subst_krylov)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalQuadratic (actionTiles actionTileRow subst_actionTile action_of_tiles action_grid_congr
  pointBasisInput subst_pointBasisInput basisScale basisMatrix subst_basisMatrix basis_matrix_blk
  outerChange subst_outerChange companion subst_companion changed_matrix_product)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram inRegAlg subst_inRegAlg
  blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F order size : PTm 2} {w : PTm 1}
  {E a C Q P T X D U t x p : PTm n}

def pairedBasis (E a C Q P T X : PTm n) :=
  let m := phi P
  let J := krylov T X m
  le one P ⋏ traceBasis E a C (two*m) ⋏
    inRegAlg E a (two*m) (matKron T (identityMat two) m m two two) ⋏
    inRegAlg E a (two*m) (blockMetric (companion Q) m two) ⋏
    baseTransport P T X ⋏
    matEq (outerChange (ratInv J m) C J m) (pairedConjugation P) (m*two) (m*two)

ipra_subst pairedBasis [subst_traceBasis,subst_inRegAlg,subst_matKron,subst_identityMat,phi,
  subst_blockMetric,subst_companion,subst_baseTransport,subst_matEq,subst_outerChange,subst_ratInv,
  subst_krylov,subst_pairedConjugation]

theorem basis_grid (V : PTm n) (g : Γ ⊢[PRAAx] pairedBasis E a C Q P T X)
    (f : Γ ⊢[PRAAx] isometricPoint F E a (basisTraceGram E C (two*phi P)) U (two*phi P) D t)
    (sel : Γ ⊢[PRAAx] inst1 w x ≐ pointBasisInput (krylov T X (phi P)) U (phi P) D t)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp : Γ ⊢[PRAAx] prime p) :
    let m := phi P
    let J := krylov T X m
    let R := pointReader F w
    Γ ⊢[PRAAx] inverseGrid R (adjoint R order size) Q P U V x p (basisScale F J U m D t)
      (basisMatrix F J U m D t p) (inverseMatrix F J U m D t p) := by
  dsimp only
  refine .andI (action_of_tiles ?_) (.andI (action_of_tiles ?_) ?_)
  · unfold actionTiles actionTileRow
    ipra_enter [hi,hj] with [g,f,sel,hp] using [subst_pairedBasis,subst_isometricPoint,subst_basisTraceGram,
      subst_inst1,subst_pointBasisInput,subst_krylov,subst_prime,subst_actionTile,subst_basisMatrix,
      frameArgs,subst_pairT,phi,ZT.subst_neg,ZT.subst_ofNat,liftZ]
    ipra_scope [i,j] sh Δ shifting [V]
    unfold pairedBasis at g
    ipra_rcases g as ⟨hP,b,reg,q,tr,_⟩
    have grid := basis_target V' hP b.andE₂.andE₁.andE₁ reg q tr f sel hp hi hj
    exact action_grid_congr grid (matEq_symm (basis_matrix_blk _ _ _ _ _ _ hi hj))
  · unfold actionTiles actionTileRow
    ipra_enter [hi,hj] with [g,f,sel,ho,hu,hp] using [subst_pairedBasis,subst_isometricPoint,
      subst_basisTraceGram,subst_inst1,subst_inst2,subst_pointBasisInput,subst_krylov,subst_prime,
      subst_actionTile,subst_inverseMatrix,frameArgs,subst_pairT,phi,ZT.subst_neg,ZT.subst_ofNat,liftZ]
    unfold pairedBasis at g
    ipra_rcases g as ⟨hP,b,reg,q,tr,star⟩
    exact basis_adjoint _ hP b reg q tr star f sel ho hu hp hi hj
  · unfold pairedBasis at g
    ipra_rcases g as ⟨_,b,_,_,tr,_⟩
    have iso := isometric_at hp b.andE₂.andE₁.andE₁ f
    exact changed_matrix_product U _ tr.andE₁ (ratInv_mul_right _ _ iso.andE₁.andE₂)

#print axioms subst_pairedBasis
#print axioms basis_grid

end LeanProofs.IPRA.Analysis.CyclotomicFrame
