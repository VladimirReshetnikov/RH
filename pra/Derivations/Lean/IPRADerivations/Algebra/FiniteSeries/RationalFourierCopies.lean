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
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_one select_zero)
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds rem_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)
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

/-- A root whose first m powers are the coordinate basis gives the rational
Fourier entries in any representation with the usual scalar action. -/
theorem cleared_power_basis_entry [Coefficients] (p k m R S t Z K a h u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) m R S Z m ≐ coeffUnit (pw p k) m R S)
    (basis : ∀ j : PTm n, (Γ ⊢[PRAAx] lt j m) →
      (Γ ⊢[PRAAx] coeffPower (pw p k) m R S Z j ≐ digitRows (pw p k) m (pw (pw p k) j)))
    (scale : ∀ A : PTm n, coeffScale (pw p k) m a A = scalarVector (pw p k) m a A)
    (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    Γ ⊢[PRAAx] clearedTable p k one m (rationalFourierEntry m K a h u)
      (entry (entry (fourierTable (pw p k) m R S t m Z K a) h) u) := by
  have e := (fourier_entry_power _ _ _ _ _ _ _ _ _ _ _ hq hm hr root hh hu).eqTrans
    (scalar_right_congr _ _ a (basis (fourierExponent m K h u) (rem_lt _ _ hm)))
  rw [scale] at e
  ipra_rw [e] using [subst_clearedTable]
  exact cleared_fourier_entry _ _ _ _ _ _ _ hp hq

/-- Clearing the entries of a Fourier matrix once suffices for any number of
disjoint copies, including all zero entries between copies. -/
theorem cleared_fourier_copies [Coefficients] (p k m t K a w M i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (empty : coeffZero (pw p k) m = digitRows (pw p k) m zero)
    (cell : ∀ h u : PTm n, (Γ ⊢[PRAAx] lt h m) → (Γ ⊢[PRAAx] lt u t) →
      (Γ ⊢[PRAAx] clearedTable p k one m (rationalFourierEntry m K a h u) (entry (entry M h) u)))
    (hi : Γ ⊢[PRAAx] lt i (w*m)) (hj : Γ ⊢[PRAAx] lt j (t*w)) :
    Γ ⊢[PRAAx] clearedTable p k one m
      (entry (entry (rationalFourierCopies m t K a w) i) j)
      (entry (entry (copyMatrix (pw p k) m t m w M) i) j) := by
  let q := pw p k
  have hh := (rectangle_bounds m w i (lt_congr (.eqRefl _) (mul_comm _ _) hi)).andE₁
  have hu := (rectangle_bounds t w j hj).andE₁
  have hcell := cell _ _ hh hu
  ipra_rw [rational_copies_at m t K a w i j hi hj,copy_matrix_entry q m t m w M i j hi hj]
    using [subst_clearedTable]
  unfold rationalCopyCell
  rw [empty]
  ipra_cases (eq_or_ne (rem j w) (rem i w)) as [same,other] with [hp,hcell]
  · ipra_rw [select_one _ _ _ (eqb_of_eq same),select_one _ _ _ (eqb_of_eq same)]
      using [subst_clearedTable]
    exact hcell
  · ipra_rw [select_zero _ _ _ (eqb_of_ne other),select_zero _ _ _ (eqb_of_ne other)]
      using [subst_clearedTable]
    exact cleared_zero p k one q m hp

#print axioms cleared_power_basis_entry
#print axioms cleared_fourier_copies
#print axioms rational_copies_at
#print axioms copy_matrix_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
