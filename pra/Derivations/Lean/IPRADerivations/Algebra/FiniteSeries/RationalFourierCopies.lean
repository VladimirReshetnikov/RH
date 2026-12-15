import IPRADerivations.Algebra.FiniteSeries.FourierEntries
import IPRADerivations.Algebra.FiniteSeries.CoordinateCopies
import IPRADerivations.Foundations.DivisionBounds
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde

/-! # Disjoint copies of a Fourier matrix over the rational cyclic algebra

Indices in a common copy use the rational Fourier vector. The other
entries are zero. All indices, including the copy count, are iPRA terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalCopyCell (m K a w i j : PTm n) :=
  select (eqb (rem j w) (rem i w)) (rationalZero m)
    (rationalFourierEntry m K a (quo i w) (quo j w))
ipra_subst rationalCopyCell [subst_select,subst_eqb,rem,quo,subst_rationalZero,subst_rationalFourierEntry]

private def copyBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  rationalCopyCell (fstT x) (sndT x) (fstT y) (sndT y) (var 0) (var 1)

def rationalFourierCopies (m t K a w : PTm n) :=
  table copyBody (w*m) (t*w) (pairT (pairT m K) (pairT a w))
ipra_subst rationalFourierCopies [subst_table]

theorem rational_copies_at (m t K a w i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (w*m)) (hj : Γ ⊢[PRAAx] lt j (t*w)) :
    Γ ⊢[PRAAx] entry (entry (rationalFourierCopies m t K a w) i) j ≐ rationalCopyCell m K a w i j := by
  refine (table_lookup copyBody _ _ (pairT (pairT m K) (pairT a w)) i j hi hj).eqTrans ?_
  ipra_eval [copyBody,subst_rationalCopyCell]

theorem copy_matrix_entry [Coefficients] (q F t m w M i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (w*m)) (hj : Γ ⊢[PRAAx] lt j (t*w)) :
    Γ ⊢[PRAAx] entry (entry (copyMatrix q F t m w M) i) j ≐
      select (eqb (rem j w) (rem i w)) (coeffZero q F) (entry (entry M (quo i w)) (quo j w)) := by
  have hw := Order.lt_of_mul_lt_mul_right
    (lt_congr (zero_mul m).eqSymm (.eqRefl _) (lt_of_le_of_lt (zero_le i) hi))
  have pos := Common.pos_of_one_le hw
  have dec := div_mod_at (x := i) pos
  have row := (entry_congr (.eqRefl (copyMatrix q F t m w M)) dec.andE₁).eqTrans
    (copy_matrix_row _ _ _ _ _ _ _ _ (Division.quo_lt_of_lt_mul pos hi) dec.andE₂)
  exact (entry_congr row (.eqRefl j)).eqTrans (copy_row_at _ _ _ _ _ _ _ hj)

#print axioms rational_copies_at
#print axioms copy_matrix_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
