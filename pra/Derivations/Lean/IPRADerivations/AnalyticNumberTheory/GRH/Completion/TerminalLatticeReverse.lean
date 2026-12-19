import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeRewind

/-! A relation 1 = ∑ⱼ Cⱼ X^(m−j) on the unit vector of the
original determinant yields the monic relation on its inverse. -/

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

def reverseBody : PTm 3 :=
  let m := sndT (var 2)
  cell (walk (fstT (var 2)) (unit m) m (monus m (var 1))) (var 0) zero

def reverseTable (X m : PTm n) := table reverseBody m m (pairT X m)
ipra_subst reverseTable

theorem reverse_cell (X m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (reverseTable X m) i j ≐ cell (walk X (unit m) m (monus m j)) i zero := by
  refine (table_lookup reverseBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [reverseBody]

theorem reverse_column (X m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (reverseTable X m) m) (orbit X m (monus m j)) m j zero := by
  unfold equal
  ipra_enter [hi] with [hj] using [subst_reverseTable,subst_orbit]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (reverse_cell _ _ _ _ hi hj)).eqTrans
    (matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqSymm)

theorem reverse_product (X U m : PTm n) (h : Γ ⊢[PRAAx] undo X U m) :
    Γ ⊢[PRAAx] same (mul (orbit U m m) (lift (reverseTable X m) m) m)
      (lift (fiber U (unit m) m zero) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h] using [subst_reverseTable,subst_orbit,subst_fiber,subst_unit,subst_undo]
  ipra_scope [i,j] sh Δ shifting [X,U,m]
  have hm := le_trans (Common.one_le_succ _) hi
  have a := compose_at (orbit U' m' m') (reverse_column X' m' j hj) hi hj hm
  have b := rewind X' U' m' j (monus m' j) h
  unfold reduced at b
  ipra_rw [(eq_add_of_le (le_of_lt hj)).eqSymm] at b using [subst_same,subst_mul,subst_orbit]
  have c := TerminalIndexedColumn.get (fiber_column U' (unit m') m' zero j hm hj) hi
  exact a.eqTrans ((get b hi hm).eqTrans c.eqSymm)

def constantRelation (X C m : PTm n) :=
  first (lift (unit m) m) (mul (lift (reverseTable X m) m) (lift (rows C m) m) m) m

def annihilates (U C m : PTm n) :=
  first (orbit U m m) (mul (lift (fiber U (unit m) m zero) m) (lift (rows C m) m) m) m

ipra_subst constantRelation [TerminalIndexedColumn.subst_first,subst_lift,subst_unit,subst_mul,subst_reverseTable,subst_rows]
ipra_subst annihilates [TerminalIndexedColumn.subst_first,subst_orbit,subst_mul,subst_lift,subst_fiber,subst_unit,subst_rows]

theorem reverse_relation (X U C m : PTm n) (h : Γ ⊢[PRAAx] undo X U m)
    (e : Γ ⊢[PRAAx] constantRelation X C m) :
    Γ ⊢[PRAAx] annihilates U C m := by
  have a := symm (TerminalLatticeNeutral.right (Γ := Γ) (walk U (unit m) m m) m)
  have b := TerminalIndexedColumn.compose (orbit U m m) e
  have c := symm (assoc (Γ := Γ) (orbit U m m) (lift (reverseTable X m) m) (lift (rows C m) m) m)
  have d := compose (reverse_product X U m h) (refl (lift (rows C m) m) m)
  have cd := trans c d
  exact join (join (restrict a) b) (restrict cd)

#print axioms reverse_product
#print axioms reverse_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
