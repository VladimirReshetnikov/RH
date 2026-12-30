import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianIncreasingDisplacement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarRectangularDeterminant
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics

/-! # Diagonal rotation of a rectangular table

Column j of A receives the weight z^(δ+j). After selecting columns
in increasing order, the weight of the minor is the product of the
initial weight and a power with exponent equal to its displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalRowIncreasing (increasingRows)
open TerminalRowMultiplicity (digitRows digit_rows_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalPowerAlgebra (power_add power_composition)
open GaussianRationalPowerProduct (data factorBody factor_at actual_power_product)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarRectangularDeterminant (selectedColumns selected_columns_lookup)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantColumnScaling (determinant_scale_columns)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P b N s i j : PTm n}

private def rotatedCell : PTm 3 :=
  qmul (power (fstT (var 2)) (fstT (sndT (var 2)) + var 1))
    (cell (sndT (sndT (var 2))) (var 0) (var 1))

def rotate (A b N δ z : PTm n) := table rotatedCell N b (pairT z (pairT δ A))
ipra_subst rotate

theorem rotate_at (A δ z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] cell (rotate A b N δ z) i j ≐ qmul (power z (δ+j)) (cell A i j) := by
  refine (table_lookup rotatedCell N b (pairT z (pairT δ A)) i j hi hj).eqTrans ?_
  ipra_eval! [rotatedCell,subst_qmul,subst_power,subst_cell]

theorem selected_factor (δ z : PTm n) (b s : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (factorBody indices) j (data (power z δ) z (digitRows b N s)) ≐
      power z (δ + digit b s j) := by
  refine (factor_at indices _ _ _ _).eqTrans ((power_add _ _ _).eqSymm.eqTrans ?_)
  refine congrAp2 powerF (congrAdd (.eqRefl _) ?_) (.eqRefl _)
  simpa [indices, inst2] using digit_rows_at b s hj

private theorem selected_cell (A s δ z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (selectedColumns (rotate A b N δ z) b N s) i j ≐
      qmul (inst2 (factorBody indices) j (data (power z δ) z (digitRows b N s)))
        (cell (selectedColumns A b N s) i j) :=
  (selected_columns_lookup _ _ _ _ _ _ hi hj).eqTrans
    ((rotate_at A δ z hi (dg_lt (Common.pos_of_one_le hb) j s)).eqTrans
      (qmul_congr (selected_factor δ z b s hj).eqSymm
        (selected_columns_lookup A b N s i j hi hj).eqSymm))

def initialWeight (δ N : PTm n) := δ*N + baseline N
ipra_subst initialWeight

theorem factor_product (δ z : PTm n) (inc : Γ ⊢[PRAAx] increasingRows P N) :
    Γ ⊢[PRAAx] qprod (factorBody indices) N (data (power z δ) z P) ≐
      qmul (power z (initialWeight δ N)) (power z (displacement P N)) :=
  (actual_power_product indices _ _ _ _).eqTrans
    ((qmul_congr (power_composition z δ N)
      ((congrAp2 powerF (sum_indices inc) (.eqRefl _)).eqTrans (power_add _ _ _))).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (power_add _ _ _).eqSymm (.eqRefl _))))

theorem selected_rotation (A δ z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (inc : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns (rotate A b N δ z) b N s) N ≐
      qmul (qmul (power z (initialWeight δ N)) (power z (displacement (digitRows b N s) N)))
        (scalarDet (selectedColumns A b N s) N) := by
  refine (determinant_scale_columns (factorBody indices) (selectedColumns A b N s)
    (selectedColumns (rotate A b N δ z) b N s) N (data (power z δ) z (digitRows b N s))
    ?_).eqTrans (qmul_congr (factor_product δ z inc) (.eqRefl _))
  ipra_enter [hi,hj] with [hb] using [data]
  ipra_scope [r,k] sh Δ shifting [A,s,δ,z]
  exact selected_cell A' s' δ' z' hb hi hj

#print axioms rotate_at
#print axioms selected_factor
#print axioms factor_product
#print axioms selected_rotation

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
