import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeReciprocal

/-! Remove a factor X from the constant-normalized relation.
The remaining rational vector is a preimage of the unit, even if the
power table has deficient rank. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (lift same sameRow mul compose refl trans symm assoc get subst_lift subst_mul subst_same)
open TerminalLatticeMap (cells)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedColumn (first equal compose_at restrict join)

def lowerBody : PTm 3 :=
  let m := sndT (var 2)
  cell (walk (fstT (var 2)) (unit m) m (pred (monus m (var 1)))) (var 0) zero

def lowerTable (X m : PTm n) := table lowerBody m m (pairT X m)
ipra_subst lowerTable

theorem lower_cell (X m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (lowerTable X m) i j ≐ cell (walk X (unit m) m (pred (monus m j))) i zero := by
  refine (table_lookup lowerBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [lowerBody]

theorem lower_column (X m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (lowerTable X m) m) (orbit X m (pred (monus m j))) m j zero := by
  unfold equal
  ipra_enter [hi] with [hj] using [subst_lowerTable,subst_orbit]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (lower_cell _ _ _ _ hi hj)).eqTrans
    (matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqSymm)

theorem factor_table (X m : PTm n) :
    Γ ⊢[PRAAx] same (mul (lift X m) (lift (lowerTable X m) m) m)
      (lift (reverseTable X m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_lowerTable,subst_reverseTable,subst_lift,subst_mul]
  ipra_scope [i,j] sh Δ shifting [X,m]
  have hm := le_trans (Common.one_le_succ _) hi
  have a := compose_at (lift X' m') (lower_column X' m' j hj) hi hj hm
  have b := next (Γ := Δ) X' (unit m') m' (pred (monus m' j))
  ipra_rw [(Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ hj)).eqSymm] at b
    using [subst_same,subst_lift,subst_walk]
  exact (a.eqTrans (get b hi hm)).eqTrans (TerminalIndexedColumn.get (reverse_column X' m' j hj) hi).eqSymm

def preimage (X C m : PTm n) :=
  RationalMatrixProductDeterminant.product (lowerTable X m) (rows C m) m

theorem preimage_first (X C m : PTm n) (e : Γ ⊢[PRAAx] constantRelation X C m) :
    Γ ⊢[PRAAx] first (mul (lift X m) (lift (preimage X C m) m) m) (lift (unit m) m) m := by
  have a := compose (refl (lift X m) m) (TerminalIndexedMatrix.lift_product (Γ := Γ) (lowerTable X m) (rows C m) m)
  have b := symm (assoc (Γ := Γ) (lift X m) (lift (lowerTable X m) m) (lift (rows C m) m) m)
  have c := compose (factor_table (Γ := Γ) X m) (refl (lift (rows C m) m) m)
  have u := trans (trans a b) c
  have t : Γ ⊢[PRAAx] first (mul (lift (reverseTable X m) m) (lift (rows C m) m) m) (lift (unit m) m) m := by
    unfold first equal
    ipra_enter [hi] with [e] using [subst_constantRelation,subst_lift,subst_unit,subst_mul,subst_reverseTable,subst_rows]
    exact (TerminalIndexedColumn.at_first e hi).eqSymm
  exact join (restrict u) t

#print axioms factor_table
#print axioms preimage_first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
