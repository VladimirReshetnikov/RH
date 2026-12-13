import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortDiagonal

/-! Sum squared entry bounds over just one copy of the filling rows. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr point_bound)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open SpreadOrthogonalProjector (gram adjoint adjoint_at subst_adjoint)
open SpreadNeighborRepeatedColumns (copies subst_copies pairing)
open TerminalSourceShortNorm (stackedRows subst_stackedRows)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def colBound (Z b l H : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  bounded (cell (Syn.shift Z) (var 0) (Syn.shift l)) (Syn.shift H) one)
ipra_subst colBound [LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',subst_bounded,subst_cell]

theorem diagonal_bound (Z b s l H : PTm n) (hl : Γ ⊢[PRAAx] lt l s) (h : Γ ⊢[PRAAx] colBound Z b l H) :
    Γ ⊢[PRAAx] bounded (cell (gram Z b s) l l) (b*(H*H)) one := by
  refine bound_congr (right_map_cell (adjoint Z b s) Z s b s l l hl hl).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_bound (H*H) one [hi] with [hl] using [subst_scalarData,subst_adjoint]
  ipra_scope i sh Δ shifting [Z,b,s,l,H]
  have a : Δ ⊢[PRAAx] bounded (cell Z' i l') H' one := h.allOpen.wk.impE hi
  have c := bound_congr (adjoint_at Z' b' s' i l' hi hl).eqSymm (.eqRefl _) (.eqRefl _)
    (point_bound _ _ _ (le_refl one) a)
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one c a)

#print axioms diagonal_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
