import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalDistributivity
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! # Additive relations among columns of a Gaussian rational right map -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalDistributivity (qmul_add)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_add_of)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If column l of T is the sum of columns j and k, the same holds in A T. -/
theorem right_map_column_add (A T M N K i j k l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K)
    (hk : Γ ⊢[PRAAx] lt k K) (hl : Γ ⊢[PRAAx] lt l K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qadd (cell (Syn.shift T) (var 0) (Syn.shift j)) (cell (Syn.shift T) (var 0) (Syn.shift k)) ≐
        cell (Syn.shift T) (var 0) (Syn.shift l))) :
    Γ ⊢[PRAAx] qadd (cell (rightMap A T M N K) i j) (cell (rightMap A T M N K) i k) ≐
      cell (rightMap A T M N K) i l := by
  refine Prf.eqSymm ((right_map_cell A T M N K i l hi hl).eqTrans (Prf.eqTrans ?_
    (qadd_congr (right_map_cell A T M N K i j hi hj).eqSymm
      (right_map_cell A T M N K i k hi hk).eqSymm)))
  refine sum_add_of ?_
  ipra_enter [_ht] using [subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) h.allImpOpen.eqSymm).eqTrans
    ((qmul_add _ _ _).eqTrans
      (qadd_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm)))

#print axioms right_map_column_add

end LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank
