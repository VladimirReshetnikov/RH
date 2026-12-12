import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeLinearity

/-! Fix one output row. Its orbit values at the unit matrix can be
tabulated with input columns down the rows and exponents across the
columns. Right multiplication by B then becomes multiplication by
the transpose of B on the left of this single table. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk subst_walk)
open TerminalIndexedMatrix (lift mul subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def across (A Q m i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift Q) (var 0) (Syn.shift j))

ipra_subst across [subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem transpose_dot (A B Q m i j k : PTm n)
    (h : Γ ⊢[PRAAx] across A Q m i j) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (mul A B m) i k ≐ cell (mul (transpose B m m) Q m) k j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hk).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hk hj).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hl] with [hk]
  have e := h.allOpen.wk.impE hl
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (transpose_lookup _ _ _ _ _ hk hl).eqSymm e).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm))

def rowBody : PTm 3 :=
  let x := var 2
  let m := fstT (sndT x)
  cell (walk (fstT x) (unit m) m (var 1)) (sndT (sndT x)) (var 0)

def row (X m i : PTm n) := table rowBody m m (pairT X (pairT m i))

ipra_subst row

theorem row_read (X m i k j : PTm n) (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (row X m i) k j ≐ cell (walk X (unit m) m j) i k := by
  refine (table_lookup rowBody m m _ k j hk hj).eqTrans ?_
  ipra_eval [rowBody]

theorem across_row (X m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] across (lift (walk X (unit m) m j) m) (lift (row X m i) m) m i j := by
  unfold across
  ipra_enter [hk] with [hi,hj] using [subst_walk,subst_lift,subst_row,subst_unit]
  exact (matrix_lookup _ _ _ _ _ hi hk).eqTrans ((embed_congr (row_read _ _ _ _ _ hk hj).eqSymm).eqTrans
    (matrix_lookup _ _ _ _ _ hk hj).eqSymm)

#print axioms transpose_dot
#print axioms across_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
