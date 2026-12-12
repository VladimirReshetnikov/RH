import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedOrbit

/-! The sole recurrence test compares p^v A^m with a linear
combination of the first m cleared powers, where A = p^(a-b) G^S.
All coefficient comparisons use the literal rational product. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRelation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot)
open GaussianScalarDiagonalDeterminant (diagonal)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed embed_equal)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows)
open TerminalIndexedAction (power)
open TerminalIndexedColumn (first get compose_at at_first)
open TerminalIndexedCompanion (unit companion identity next_column last_column)
open TerminalIndexedIteration (clears stable)
open TerminalIndexedMatrix (lift mul same sameRow lift_product)
open TerminalIndexedOrbit (vector basis column)
open TerminalIndexedRatio (clock)
open TerminalIndexedOrbit (at_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (p F G m S a b v C i : PTm n) :=
  rationalEq (cell (vector p F G m S a b v m) (slot m i) zero)
    (cell (product (basis p F G m S a b v) (rows C m) m) i zero)

ipra_subst point

def relation (p F G m S a b v C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ point (Syn.shift p) (Syn.shift F) (Syn.shift G)
    (Syn.shift m) (Syn.shift S) (Syn.shift a) (Syn.shift b) (Syn.shift v) (Syn.shift C) (var 0))

ipra_subst relation [Syn.subst_shift,Syn.shift_subst]

def term (p F G m S a b v j : PTm n) := power F G m (clock p a b v j) (j*S)
def factor (p F G m S a b : PTm n) := power F G m (ratio p a b) S
ipra_subst term
ipra_subst factor

theorem image (p F G m S a b v i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (factor p F G m S a b) (lift (basis p F G m S a b v) m) m) i j ≐
      cell (term p F G m S a b v (succ j)) i zero := by
  have hm := le_trans (Common.one_le_succ i) hi
  have step := TerminalIndexedPowers.add F G m (ratio p a b) (clock p a b v j)
    (clock p a b v (succ j)) S (j*S) hm len hf (TerminalIndexedRatio.step p a b v j hp)
  unfold TerminalIndexedPowers.split at step
  have e : Γ ⊢[PRAAx] S+j*S ≐ succ j*S := by ipra_ring
  ipra_rw [e] at step
  exact (compose_at (factor p F G m S a b) (column p F G m S a b v j hj) hi hj hm).eqTrans
    (TerminalIndexedMatrix.get step hi hm)

theorem at_last (p F G m S a b v C i : PTm n)
    (h : Γ ⊢[PRAAx] relation p F G m S a b v C) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (term p F G m S a b v m) i zero ≐
      cell (mul (lift (basis p F G m S a b v) m) (lift (rows C m) m) m) i zero := by
  let B := basis p F G m S a b v
  have hm := le_trans (Common.one_le_succ i) hi
  ipra_specialize h at i as eq with [hi] using [relation]
  unfold point at eq
  have cell := (at_row F (vector p F G m S a b v m) m i hi).eqTrans (embed_equal _ _ eq)
  exact cell.eqTrans ((matrix_lookup (product B (rows C m) m) m m i zero hi hm).eqSymm.eqTrans
    (TerminalIndexedMatrix.get (lift_product B (rows C m) m) hi hm))

private theorem right (p F G m S a b v C i j : PTm n)
    (h : Γ ⊢[PRAAx] relation p F G m S a b v C)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift (basis p F G m S a b v) m) (lift (companion C m) m) m) i j ≐
      cell (term p F G m S a b v (succ j)) i zero := by
  let B := basis p F G m S a b v
  ipra_cases (lt_or_le (succ j) m) as [inside,last] with [h,hi,hj]
  · have next := compose_at (lift B m) (next_column C m j hj inside) hi hj inside
    exact next.eqTrans ((identity B m i (succ j) hi inside).eqTrans
      (get (column p F G m S a b v (succ j) inside) hi))
  · have e := le_antisymm hj last
    have hm := le_trans (Common.one_le_succ i) hi
    have final := compose_at (lift B m) (last_column C m j hj e) hi hj hm
    ipra_rw [e]
    exact final.eqTrans (at_last _ _ _ _ _ _ _ _ _ _ h hi).eqSymm

theorem action (p F G m S a b v C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] relation p F G m S a b v C) :
    Γ ⊢[PRAAx] stable p F G m S a b (basis p F G m S a b v) (companion C m) := by
  unfold stable same sameRow
  ipra_enter [hi,hj] with [hp,len,hf,h] using [Fermat.subst_prime,subst_length,subst_rowShape]
  ipra_scope [i,j] sh Δ shifting [p,F,G,m,S,a,b,v,C]
  exact (image p' F' G' m' S' a' b' v' i j hp len hf hi hj).eqTrans
    (right p' F' G' m' S' a' b' v' C' i j h hi hj).eqSymm

private theorem at_zero (p F G m S a b v i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (diagonal (embed (ratio p v zero)) m m) i zero ≐
      cell (mul (lift (basis p F G m S a b v) m) (lift (unit m) m) m) i zero := by
  have hm := le_trans (Common.one_le_succ i) hi
  have e := get (column p F G m S a b v zero hm) hi
  ipra_rw [TerminalIndexedRatio.start p a b v,zero_mul S] at e
  have z := TerminalIndexedMatrix.get (TerminalIndexedAction.start F G m (ratio p v zero) hm) hi hm
  exact (e.eqTrans z).eqSymm.eqTrans (identity _ _ _ _ hi hm).eqSymm

theorem initial (p F G m S a b v : PTm n) :
    Γ ⊢[PRAAx] clears p m v (basis p F G m S a b v) (unit m) := by
  unfold clears first TerminalIndexedColumn.equal
  ipra_enter [hi]
  exact at_zero _ _ _ _ _ _ _ _ _ hi

#print axioms action
#print axioms initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedRelation
