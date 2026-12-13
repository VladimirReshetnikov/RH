import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDoubleLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxColumns
import IPRADerivations.Foundations.FiniteSetExponential

/-! Enumerate square matrices on the centered integral grid in row-major order.
Each integer point has a canonical digit in the interval from zero to 2R. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open SpreadCodedKroneckerDeterminant (integerCells integerRow isIntCell isIntCell_congr
  subst_integerCells subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same read subst_same)
open SpreadNeighborBox (edge base subst_base subst_edge)
open SourceCoefficientReductionSignedScalar (signed signed_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta fst_lt snd_lt)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N R A B i j u v : PTm n}

def gridBody : PTm 3 :=
  edge (fstT (var 2)) (sndT (sndT (var 2))) (var 0*fstT (sndT (var 2)) + var 1)

def grid (R N u : PTm n) := table gridBody N N (pairT R (pairT N u))

def capacity (R N : PTm n) := pw (base R) (N*N)

ipra_subst grid [subst_table]
ipra_subst capacity [subst_base]

theorem grid_at (R u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (grid R N u) i j ≐ edge R u (i*N+j) := by
  refine (table_lookup gridBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [gridBody,subst_edge]

theorem grid_integer (R N u : PTm n) :
    Γ ⊢[PRAAx] integerCells (grid R N u) N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_grid,subst_isIntCell,subst_cell]
  exact isIntCell_congr (grid_at _ _ hi hj).eqSymm (isIntCell_signed _ _)

theorem grid_unique (hn : Γ ⊢[PRAAx] le one N)
    (hu : Γ ⊢[PRAAx] lt u (capacity R N)) (hv : Γ ⊢[PRAAx] lt v (capacity R N))
    (h : Γ ⊢[PRAAx] same (grid R N u) (grid R N v) N N) : Γ ⊢[PRAAx] u ≐ v := by
  have hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N*N)) ⟶
      digit (Syn.shift (base R)) (Syn.shift u) (var 0) ≐
        digit (Syn.shift (base R)) (Syn.shift v) (var 0)) := by
    ipra_enter [ht] with [hn,h] using [subst_base,subst_same,subst_grid,subst_digit]
    have d := Common.pos_of_one_le hn
    have hi := fst_lt d ht
    have hj := snd_lt d (var 0)
    have e := (grid_at _ _ hi hj).eqSymm.eqTrans
      ((read h hi hj).eqTrans (grid_at _ _ hi hj))
    ipra_rw [pair_eta d (var 0)] using [subst_digit]
    exact SpreadNeighborSignedSquare.injective ((SpreadNeighborBox.restore _ _).eqSymm.eqTrans
      ((GaussianRationalSyntheticDivision.qadd_congr e (.eqRefl _)).eqTrans
        (SpreadNeighborBox.restore _ _)))
  exact SourceCoefficientReductionRadix.eq_of_digits _ _ _ _ (Common.one_le_succ _) hu hv
    (hs.allOpen.wk.impE Prf.hyp0)

def indexOf (R x : PTm n) :=
  let a := numeratorOf (fstT x)
  monus (a.pos+R) a.neg

ipra_subst indexOf [numeratorOf]

private theorem center (a b R : PTm n) (h : Γ ⊢[PRAAx] le (monus a b + monus b a) R) :
    Γ ⊢[PRAAx] lt (monus (a+R) b) (base R) ⋏ signed (monus (a+R) b) R ≐ signed a b := by
  have x := le_trans (le_add_right (monus a b) (monus b a)) h
  have y := le_trans (le_add_left (monus b a) (monus a b)) h
  have t : Γ ⊢[PRAAx] le b (a+R) := by ipra_le! with [y,Common.le_add_monus (Γ := Γ) b a]
  have z := eq_add_of_le t
  refine .andI ?_ (signed_congr ?_)
  · unfold base
    ipra_le! with [x,z,Common.le_add_monus (Γ := Γ) a b]
  exact (add_comm _ _).eqTrans z.eqSymm

theorem center_cell {x : PTm n} (a : Γ ⊢[PRAAx] isIntCell x)
    (h : Γ ⊢[PRAAx] le (zabs (numeratorOf (fstT x))) R) :
    Γ ⊢[PRAAx] lt (indexOf R x) (base R) ⋏ signed (indexOf R x) R ≐ x := by
  have e := center _ _ _ h
  exact .andI e.andE₁ (e.andE₂.eqTrans (eq_signed_of_isIntCell a).eqSymm)

#print axioms grid_at
#print axioms grid_integer
#print axioms grid_unique
#print axioms center_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
