import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksRepeat

/-! The block construction preserves the identity, scaling and
addition on coded square matrices. The two digits of each index
determine a row or column of the repeated identity. -/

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
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at matId_canonical same_refl rightMap_id_left)
open SpreadCodedPAdicIntegrality (matIntegral_matId qDivisible_qmul matDivisible_congr_exp)
open GaussianRationalHorner (qmul qadd qzero subst_qmul)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qmul_congr qmul_zero_left
  qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadNeighborKronecker (kron subst_kron outer inner)
open SpreadNeighborTraceReduction (tensor_product)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matAdd_congr
  matScale matScale_at subst_matScale matScale_congr)
open GaussianRationalCoefficientScaling (qmul_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem delta_digits (r i j : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] qmul (delta (quo i r) (quo j r)) (delta (rem i r) (rem j r)) ≐ delta i j := by
  ipra_rcases eq_or_ne i j as e | e with [hr]
  · have a := congrAp2 quoF e (.eqRefl r)
    have b := congrAp2 remF e (.eqRefl r)
    exact (qmul_congr (delta_equal _ _ a) (delta_equal _ _ b)).eqTrans
      ((qmul_one_right _ qone_canonical).eqTrans (delta_equal _ _ e).eqSymm)
  · refine Prf.eqTrans ?_ (delta_unequal _ _ e).eqSymm
    ipra_rcases eq_or_ne (quo i r) (quo j r) as a | a with [hr,e]
    · have b : (quo i r ≐ quo j r) :: neg (i ≐ j) :: Γ ⊢[PRAAx] neg (rem i r ≐ rem j r) := by
        refine .impI (.impE e.wk ?_)
        have p := Common.pos_of_one_le hr
        exact (div_mod_at p.wk).andE₁.eqTrans ((congrAdd (congrMul (.eqRefl r) a.wk) Prf.hyp0).eqTrans
          (div_mod_at p.wk).andE₁.eqSymm)
      exact (qmul_congr (.eqRefl _) (delta_unequal _ _ b)).eqTrans (qmul_zero_right _)
    · exact (qmul_congr (delta_unequal _ _ a) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem repeat_unit (r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (matId r) r) (matId (r*r)) (r*r) (r*r) := by
  unfold same row
  ipra_enter [hi,hj] with [hr] using [subst_repeatMatrix,subst_matId]
  ipra_scope [i,j] sh Δ
  refine (at_index _ _ _ _ hr hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (matId_at _ _ _ (inner i hr) (inner j hr))).eqTrans ?_)
  exact (delta_digits _ _ _ hr).eqTrans (matId_at _ _ _ hi hj).eqSymm

theorem repeat_scale (c A r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (matScale c A r r) r)
      (matScale c (repeatMatrix A r) (r*r) (r*r)) (r*r) (r*r) := by
  unfold same row
  ipra_enter [hi,hj] with [hr] using [subst_repeatMatrix,subst_matScale]
  ipra_scope [i,j] sh Δ
  refine (at_index _ _ _ _ hr hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ (inner i hr) (inner j hr))).eqTrans ?_)
  exact (commute_nested _ _ _).eqTrans ((qmul_congr (.eqRefl _) (at_index _ _ _ _ hr hi hj).eqSymm).eqTrans
    (matScale_at _ _ _ _ _ _ hi hj).eqSymm)

theorem repeat_add (A B r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (matAdd A B r r) r)
      (matAdd (repeatMatrix A r) (repeatMatrix B r) (r*r) (r*r)) (r*r) (r*r) := by
  unfold same row
  ipra_enter [hi,hj] with [hr] using [subst_repeatMatrix,subst_matAdd]
  ipra_scope [i,j] sh Δ
  refine (at_index _ _ _ _ hr hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ (inner i hr) (inner j hr))).eqTrans ?_)
  exact (qmul_add _ _ _).eqTrans ((qadd_congr (at_index _ _ _ _ hr hi hj).eqSymm
    (at_index _ _ _ _ hr hi hj).eqSymm).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)

#print axioms delta_digits
#print axioms repeat_unit
#print axioms repeat_scale
#print axioms repeat_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
