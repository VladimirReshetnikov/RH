import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRawEntries

/-! Each raw signed discrepancy is the Kronecker delta error of a single Gram entry with a permuted first coordinate. This calculation applies to every tested source permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadPacketAction (sourceOperator)
open SpreadRestriction (select select_at)
open SpreadOrthogonalProjector (adjoint gram product_canonical)
open SpreadMatrixTrace (post read chain)
open SpreadTranslatedTable (translate)
open SpreadProjectedOrbit (amplitudes amplitude_at principal packet covariance equivariant)
open SpreadGramError (sub_congr)
open SpreadPacketProjection (rawDifference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem amplitude_cell (S : PTm 3) (index v : PTm 2) (M d y g i j : PTm n)
    (a : Γ ⊢[PRAAx] covariance S index (sourceOperator v) M d y (pairT d y) g)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (hv : Γ ⊢[PRAAx] lt (inst2 v i (pairT g y)) d) :
    Γ ⊢[PRAAx] cell (inst2 (amplitudes S index) g (packet M d y)) i j ≐
      cell (gram (translate S M d zero y) M d) (inst2 v i (pairT g y)) j := by
  let Y := translate S M d zero y
  ipra_rw [amplitude_at] using [subst_cell]
  have p := post (gram Y M d) d (source_matrix v d g y (Γ := Γ))
  have e := chain (equivariant _ _ _ _ _ a.andE₂) p
  exact (read e hi hj).eqTrans ((select_at v d d _ (gram Y M d) d i j hi hj hv).eqTrans
    (recode_eq _ (product_canonical (adjoint Y M d) Y d M d _ _ hv hj)))

def error (S : PTm 3) (M d y k i j : PTm n) :=
  qsub (qmul (naturalPoint k) (delta i j)) (cell (gram (translate S M d zero y) M d) i j)

theorem error_at (S : PTm 3) (index v : PTm 2) (M d y k g t : PTm n)
    (a : Γ ⊢[PRAAx] covariance S index (sourceOperator v) M d y (pairT d y) g)
    (hi : Γ ⊢[PRAAx] lt (rem t d) d) (hj : Γ ⊢[PRAAx] lt (quo t d) d)
    (hv : Γ ⊢[PRAAx] lt (inst2 v (rem t d) (pairT g y)) d) :
    Γ ⊢[PRAAx] rawDifference (amplitudes S index) (principal (sourceOperator v)) d k
      (packet M d y) (pairT d (pairT d y)) g t ≐
        error S M d y k (inst2 v (rem t d) (pairT g y)) (quo t d) :=
  sub_congr (qmul_congr (.eqRefl _) (principal_cell v d g y _ _ hi hj))
    (amplitude_cell S index v M d y g _ _ a hi hj hv)

#print axioms amplitude_cell
#print axioms error_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
