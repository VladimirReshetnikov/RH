import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksMinors

/-! Compute the two image tables by rational multiplication.
The uncharged operator is shared by all primes. Only the last
dilation uses the local cost. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalHorner (qzero)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open SpreadCodedPAdicIntegrality (matIntegral_matId matDivisible_of_same)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianRationalSquareInverse (left_identity right_identity)
open GaussianRationalTransposeRank (full)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open TerminalLatticePolynomial (inversePair exactTraces annihilator adjusted subst_adjusted)
open RationalRowSpanGaussianEmbedding (matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeSpan (coords tests subst_tests)
open TerminalLatticeApprox (dilate_integral)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open RationalMatrixProductDeterminant (product subst_product)
open TerminalLatticePolynomial (factors subst_factors)
open TerminalIndexSplit (dilate subst_dilate)
open SpreadCodedMatrixAlgebra (matScale_congr rightMap_scale_left)
open TerminalLatticeKrylov (lifted_dilation)
open TerminalIndexedMatrix (lift_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charged_image (c A B W D G V s m u : PTm n)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s) :
    Γ ⊢[PRAAx] same (rightMap (adjusted c (lift A s) D G V s m u) (lift B s) s s s)
      (lift (dilate c (product W B s) s) s) s s :=
  chain (rightMap_scale_left _ _ _ _ _ _)
    (chain (matScale_congr (.eqRefl _) (chain (post _ _ z) (flip (lift_product W B s))))
      (flip (lifted_dilation _ _ _)))

def comparisons (p c A W s B : PTm n) :=
  nonzero (determinant B s) ⋏ tests p B (product A B s) s ⋏
    tests p B (dilate c (product W B s) s) s

def replacements (p c A W s : PTm n) :=
  Fm.ex (comparisons (Syn.shift p) (Syn.shift c) (Syn.shift A) (Syn.shift W) (Syn.shift s) (var 0))

ipra_subst comparisons
ipra_subst replacements [Syn.subst_shift,Syn.shift_subst]

theorem offer_basis (p c A W s B : PTm n) (h : Γ ⊢[PRAAx] comparisons p c A W s B) :
    Γ ⊢[PRAAx] replacements p c A W s := by
  refine .exI B ?_
  simpa only [subst_comparisons,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h

theorem rational_basis (p c A W D G V s m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (z : Γ ⊢[PRAAx] same (factors (lift A s) D G V s m u) (lift W s) s s)
    (t : Γ ⊢[PRAAx] replacements p c A W s) :
    Γ ⊢[PRAAx] basis p c D G V m u (lift A s) s := by
  refine of_lattice _ _ _ _ _ _ _ _ _ hp hs ?_
  ipra_obtain h := t with [hp,z] using [Fermat.subst_prime,subst_same,subst_factors,subst_lift,subst_lattice]
  unfold comparisons at h
  ipra_rcases h as ⟨e,x,y⟩
  exact by_minors _ _ _ _ _ _ _ _ _ _ _ _ hp e (flip (lift_product _ _ _))
    (charged_image _ _ _ _ _ _ _ _ _ _ z) x y

#print axioms charged_image
#print axioms offer_basis
#print axioms rational_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
