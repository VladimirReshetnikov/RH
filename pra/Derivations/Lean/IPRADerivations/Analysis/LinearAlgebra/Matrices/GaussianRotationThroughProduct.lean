import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPositiveMatrixRotation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularTrace
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Factoring the rotation through a matrix product

A left phase on X becomes a column rotation of the preceding
matrix U. The remaining column rotation acts on the result.
The factorization is valid at every Gaussian rational z. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (same row)
open GaussianMinorProjection (rotate rotate_at subst_rotate)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (sum_scale_of scalar_body_at subst_scalarData)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalPowerAlgebra (power_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b i A B C : PTm n}

private theorem move_power (u x a b z : PTm n) :
    Γ ⊢[PRAAx] qmul u (qmul (power z (succ (a+b))) x) ≐
      qmul (power z (zero+b)) (qmul (qmul (power z (one+a)) u) x) := by
  have e : Γ ⊢[PRAAx] succ (a+b) ≐ (one+a)+(zero+b) := by ipra_ring
  have p := (congrAp2 powerF e (.eqRefl z)).eqTrans (power_add _ _ _)
  refine (qmul_congr (.eqRefl _) (qmul_congr p (.eqRefl _))).eqTrans ?_
  ipra_gauss_eq

theorem move_entry (U X z : PTm n) (hi : Γ ⊢[PRAAx] lt i C) (ha : Γ ⊢[PRAAx] lt a A)
    (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] qmul (cell U i a) (cell (twist X A B z) a b) ≐
      qmul (power z (zero+b)) (qmul (cell (rotate U A C one z) i a) (cell X a b)) := by
  refine (qmul_congr (.eqRefl _) (twist_at X z ha hb)).eqTrans ((move_power _ _ _ _ _).eqTrans ?_)
  exact qmul_congr (.eqRefl _) (qmul_congr (rotate_at U one z hi ha).eqSymm (.eqRefl _))

theorem factor_twist (U X C A B z : PTm n) :
    Γ ⊢[PRAAx] same (rightMap U (twist X A B z) C A B)
      (rotate (rightMap (rotate U A C one z) X C A B) B C zero z) C B := by
  unfold same row
  ipra_enter [hi,hb]
  refine (right_map_cell _ _ _ _ _ _ _ hi hb).eqTrans (Prf.eqTrans ?_ (rotate_at _ _ _ hi hb).eqSymm)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hb).eqSymm)
  refine sum_scale_of ?_
  ipra_enter [ha] with [hi,hb]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((move_entry _ _ _ hi ha hb).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms move_entry
#print axioms factor_twist

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
