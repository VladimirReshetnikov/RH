import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRankTests

/-! Materialize r copies of one rank-one trace matrix. Division
by its size selects the summand, and the remainder selects the
coordinate inside that summand. The mixed entries of every
principal prefix vanish across the last summand. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborPadding (block subst_mixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N i j k : PTm n}

def tile (C m i j : PTm n) :=
  sel (eqb (quo i m) (quo j m)) (cell C (rem i m) (rem j m)) qzero

def body : PTm 2 :=
  let z := sndT (var 1)
  tile (fstT z) (sndT z) (fstT (var 1)) (var 0)

def tiles (C m N : PTm n) := table body N (pairT C m)

ipra_subst tile [sel,subst_cell,subst_qzero]
ipra_subst tiles [subst_table]

theorem read (C m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (tiles C m N) i j ≐ tile C m i j := by
  refine (at_cell body _ hi hj).eqTrans ?_
  ipra_eval [body,subst_tile]

theorem mixed (C : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (m*k)) (hj : Γ ⊢[PRAAx] le (m*k) j)
    (u : Γ ⊢[PRAAx] lt i N) (v : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] SpreadNeighborPadding.mixed (tiles C m N) i j := by
  have d := Common.pos_of_one_le hm
  have e := Common.ne_of_lt (lt_of_lt_of_le
    (Division.quo_lt_of_lt_mul d hi) (Division.le_quo_of_mul_le d hj))
  exact .andI ((read C m u v).eqTrans (sel_zero (eqb_of_ne e)))
    ((read C m v u).eqTrans (sel_zero (eqb_of_ne (Order.ne_symm e))))

theorem prefix_block (C : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le (m*succ k) N) :
    Γ ⊢[PRAAx] block (tiles C m N) (tiles C m N) (m*k) (m*succ k) := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] using [subst_tiles,subst_cell]
    exact .eqRefl _
  · ipra_enter [hi,hj,e] with [hm,h] using [subst_tiles,subst_mixed]
    exact mixed _ hm hi e (le_trans hi (le_trans (mul_le_mul_left _ (le_succ_self _)) h))
      (le_trans hj h)

theorem diagonal (C : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le (m*succ k) N)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (tiles C m N) (m*k+i) (m*k+j) ≐ cell C i j := by
  have d := Common.pos_of_one_le hm
  have a := div_mod_unique_at (q := k) d (.eqRefl _) hi
  have b := div_mod_unique_at (q := k) d (.eqRefl _) hj
  have e := le_congr (mul_succ m k) (.eqRefl _) h
  exact (read C m (by ipra_le sl hi + sl e) (by ipra_le sl hj + sl e)).eqTrans
    ((sel_one (eqb_of_eq (a.andE₁.eqTrans b.andE₁.eqSymm))).eqTrans
      (cell_congr (.eqRefl _) a.andE₂ b.andE₂))

#print axioms prefix_block
#print axioms diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedTrace
