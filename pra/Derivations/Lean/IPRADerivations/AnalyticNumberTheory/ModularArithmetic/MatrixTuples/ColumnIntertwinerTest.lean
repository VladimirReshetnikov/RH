import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnConjugate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIncidenceNorm
import IPRADerivations.Foundations.SignedDelta

/-! # Testing the actual intertwining equation on packed prefixes

The row variable indexes the ordinary group enumeration. A column
indexes the packed bases. The test uses the first d j columns only. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open SpreadSplit.ChainList (transform)
open LeanProofs.IPRA.Foundations.SignedIncidence (sum_delta_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d j r S a b : PTm n}

/-- The final parameter is available for weights and heights. -/
def inputs (p N d S y : PTm n) := pairT (pairT p N) (pairT d (pairT S y))

def test : PTm 2 :=
  let a := fstT (var 1)
  let j := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let p := fstT (fstT x)
  let N := sndT (fstT x)
  let d := fstT (sndT x)
  let S := fstT (sndT (sndT x))
  intertwines p N (groupWord p N one a) S (d*j) (var 0)

def testInput (p N d j S y : PTm n) :=
  testData p N (d*j) (pairT j (inputs p N d S y))

ipra_subst inputs
ipra_subst testInput [subst_inputs,subst_testData]

theorem test_at (p N d j S y a t : PTm n) :
    Γ ⊢[PRAAx] inst2 test t (pairT a (pairT j (inputs p N d S y))) ≐
      intertwines p N (groupWord p N one a) S (d*j) t := by
  unfold inputs
  ipra_eval [test,subst_intertwines,subst_groupWord]

theorem test_column (p N d j S y a b : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (incident test)) a (pairT b (testInput p N d j S y)) ≐
      intertwines p N (groupWord p N one a) S (d*j) (basisPrefix p N (d*j) b) :=
  (incident_column _ _ _ _ _ _ _).eqTrans (test_at _ _ _ _ _ _ _ _)

theorem test_at_basis (y : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le (d*j) N) (hb : Γ ⊢[PRAAx] lt b (survivors p N one))
    (hs : Γ ⊢[PRAAx] stable p N S (d*j)) (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] inst2 (colB (incident test)) a (pairT b (testInput p N d j S y)) ≐
      eqb (initial p N (transform p N one (basis p N b) (groupWord p N one a)) (d*j))
        (initial p N S (d*j)) :=
  (test_column _ _ _ _ _ _ _ _).eqTrans (intertwines_basis hf hi hb (word_belongs _ _ _ _ hf ha) hs)

/-- For j = r, there is one incident group element per basis, so
the signed column sum is exactly its weight. -/
theorem full_column (f : ZB) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] field p (d*r)) (hb : Γ ⊢[PRAAx] lt b (survivors p (d*r) one))
    (hs : Γ ⊢[PRAAx] belongs p (d*r) one S) :
    Γ ⊢[PRAAx] ZT.eq (Foundations.SignedIncidence.column f (incident test)
      (survivors p (d*r) one) b x (testInput p (d*r) d r S y))
      (f.val (conjugateRank p (d*r) (basis p (d*r) b) S) x) := by
  have h := (conjugate_rank_spec hf (basis_belongs hf hb) hs).andE₁
  refine sum_delta_weight f h ?_
  ipra_enter [ha] with [hf,hb,hs] using [subst_conjugateRank,subst_field,subst_belongs,
    subst_survivors,subst_basis,subst_testInput]
  exact (test_column _ _ _ _ _ _ _ _).eqTrans (intertwines_full hf hb hs ha)

#print axioms test_at_basis
#print axioms full_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
