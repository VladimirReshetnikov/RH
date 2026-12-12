import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdentity

/-! Block-diagonal matrices on a finite range. A padded matrix
keeps its full leading square, and is the identity in all remaining
rows and columns. In particular it preserves integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborIdentity (integral_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixed (X i j : PTm n) := (cell X i j ≐ qzero) ⋏ (cell X j i ≐ qzero)

def line (X M N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶
    mixed (Syn.shift X) (Syn.shift i) (var 0))

def block (X A M N : PTm n) :=
  same X A M M ⋏ Fm.all (lt (var 0) (Syn.shift M) ⟶
    line (Syn.shift X) (Syn.shift M) (Syn.shift N) (var 0))

ipra_subst mixed [subst_cell,subst_qzero]
ipra_subst line [Syn.subst_shift,Syn.shift_subst,subst_mixed]
ipra_subst block [Syn.subst_shift,Syn.shift_subst,subst_same,subst_line]

variable {X A M N i j : PTm n}

theorem mixed_at (h : Γ ⊢[PRAAx] block X A M N) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] mixed X i j := by
  have a : Γ ⊢[PRAAx] line X M N i := by ipra_elim h.andE₂ at i with [hi] using [subst_line]
  ipra_elim a at j with [hj,e] using [subst_mixed]

theorem flag_off (e : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] eqb (monus (succ j) M) zero ≐ zero :=
  eqb_of_ne (.impI (lt_irrefl j _ (le_trans Prf.hyp0 e.wk)))

theorem outer_row (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] le M i) :
    Γ ⊢[PRAAx] cell (pad X M N) i j ≐ delta i j :=
  (read X M hi hj).eqTrans (sel_zero ((congrMul (flag_off e) (.eqRefl _)).eqTrans (zero_mul _)))

theorem outer_column (X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] cell (pad X M N) i j ≐ delta i j :=
  (read X M hi hj).eqTrans (sel_zero ((congrMul (.eqRefl _) (flag_off e)).eqTrans (mul_zero _)))

theorem pad_block (X : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] block (pad X M N) X M N := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] with [h] using [subst_pad,subst_cell]
    exact inside _ h hi hj
  · ipra_enter [hi,hj,e] with [h] using [subst_pad,subst_mixed]
    have a := le_trans hi h
    have b := Common.ne_of_lt (lt_of_lt_of_le hi e)
    exact .andI ((outer_column _ a hj e).eqTrans (delta_unequal _ _ b))
      ((outer_row _ hj a e).eqTrans (delta_unequal _ _ (Order.ne_symm b)))

private theorem delta_entry {q : PTm n} (e : Γ ⊢[PRAAx] q ≐ delta i j) :
    Γ ⊢[PRAAx] integer q :=
  integral_entry ((recode_congr e).eqTrans (recode_eq _ (delta_canonical _ _)))

theorem pad_integral (h : Γ ⊢[PRAAx] le M N) (g : Γ ⊢[PRAAx] integral X M) :
    Γ ⊢[PRAAx] integral (pad X M N) N := by
  ipra_enter [hi,hj] with [h,g] using [subst_pad,subst_integer,subst_integral,subst_cell]
  ipra_rcases lt_or_le (var 1) (Syn.shift (Syn.shift M)) as a | b with [h,g,hi,hj]
  · ipra_rcases lt_or_le (var 0) (Syn.shift (Syn.shift M)) as c | d with [h,g,a,hi,hj]
    · ipra_rw [inside _ h a c] using [subst_integer]
      exact SpreadNeighborResidueMatrix.entry g a c
    · exact delta_entry (outer_column _ hi hj d)
  · exact delta_entry (outer_row _ hi hj b)

#print axioms pad_block
#print axioms pad_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
