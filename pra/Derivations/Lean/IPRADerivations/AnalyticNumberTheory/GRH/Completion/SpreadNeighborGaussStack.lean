import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussGoodChannels

/-! A simultaneous completion for split coefficient rings. Stack
all f trace components of the initial m rows, then fill the other
columns freely. Unlike a frequency-weighted determinant, this
matrix depends on neither the conductor nor the frequency. It
requires m·f ≤ d. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborPartMatrix (subst_table at_cell)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

def cellAt (T : PTm 2) (C : PTm 3) (m f z k a : PTm n) :=
  sel (eqb (monus (f*m) a) zero) (signed (inst3 C k a z) zero)
    (cell (trace T (quo a m) z) (rem a m) k)

def body (T : PTm 2) (C : PTm 3) : PTm 2 :=
  let u := sndT (var 1)
  cellAt T C (fstT (fstT u)) (sndT (fstT u)) (sndT u) (fstT (var 1)) (var 0)

def stack (T : PTm 2) (C : PTm 3) (d m f z : PTm n) :=
  SpreadNeighborPartMatrix.table (body T C) d (pairT (pairT m f) z)

ipra_subst cellAt [sel,subst_cell,subst_signed,subst_trace]
ipra_subst stack [subst_table]

theorem read_cell (T : PTm 2) (C : PTm 3) (d m f z k a : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (ha : Γ ⊢[PRAAx] lt a d) :
    Γ ⊢[PRAAx] cell (stack T C d m f z) k a ≐ cellAt T C m f z k a := by
  refine (at_cell (body T C) _ hk ha).eqTrans ?_
  ipra_eval [body,subst_cellAt]

theorem stacked (T : PTm 2) (C : PTm 3) (d m f z k ℓ j : PTm n)
    (room : Γ ⊢[PRAAx] le (f*m) d) (hk : Γ ⊢[PRAAx] lt k d)
    (hl : Γ ⊢[PRAAx] lt ℓ f) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (stack T C d m f z) k (ℓ*m+j) ≐ cell (trace T ℓ z) j k := by
  have u := Order.mul_add_lt_mul hl hj
  have a := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj))
    (congrAdd (mul_comm ℓ m) (.eqRefl j)) hj
  refine (read_cell _ _ _ _ _ _ _ _ hk (le_trans u room)).eqTrans ?_
  unfold cellAt
  have miss : Γ ⊢[PRAAx] neg (monus (f*m) (ℓ*m+j) ≐ zero) := .impI (le_lt_absurd _ Prf.hyp0 u.wk)
  ipra_rw [sel_zero (eqb_of_ne miss),a.andE₁,a.andE₂] using [subst_trace,subst_cell]

theorem scalar (T : PTm 2) (C : PTm 3) (d m f z k a : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] lt k d)
    (ha : Γ ⊢[PRAAx] lt a d) (r : Γ ⊢[PRAAx] le m d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      integral (trace T (var 0) (Syn.shift z)) (Syn.shift d))) :
    Γ ⊢[PRAAx] integer (cell (stack T C d m f z) k a) := by
  ipra_rw [read_cell T C d m f z k a hk ha] using [subst_integer]
  unfold cellAt
  ipra_rcases lt_or_le a (f*m) as u | v with [hm,hk,r,h]
  · have miss : lt a (f*m) :: Γ ⊢[PRAAx] neg (monus (f*m) a ≐ zero) := .impI (le_lt_absurd _ Prf.hyp0 u.wk)
    ipra_rw [sel_zero (eqb_of_ne miss)] using [subst_integer]
    have p := Common.pos_of_one_le hm
    have l := Division.quo_lt_of_lt_mul p (lt_congr (.eqRefl _) (mul_comm _ _) u)
    have g : lt a (f*m) :: Γ ⊢[PRAAx] integral (trace T (quo a m) z) d := by
      ipra_elim h at (quo a m) with [l] using [subst_integral,subst_trace]
    exact SpreadNeighborResidueMatrix.entry g (le_trans (div_mod_at p).andE₂ r) hk
  · ipra_rw [sel_one (eqb_of_eq v)] using [subst_integer]
    exact SpreadNeighborDiscriminantScalar.integer_signed _ _

def inputs (T : PTm 2) (d f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ integral (trace T (var 0) (Syn.shift z)) (Syn.shift d))

ipra_subst inputs [subst_integral,subst_trace,Syn.subst_shift,Syn.shift_subst]

theorem integral_stack (T : PTm 2) (C : PTm 3) (d m f z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (r : Γ ⊢[PRAAx] le m d) (h : Γ ⊢[PRAAx] inputs T d f z) :
    Γ ⊢[PRAAx] integral (stack T C d m f z) d := by
  ipra_enter [hk,ha] with [hm,r,h] using [subst_integer,subst_cell,subst_stack,subst_inputs]
  exact scalar _ _ _ _ _ _ _ _ hm hk ha r h

#print axioms integral_stack

end Stack

end Cofactor

#print axioms Cofactor.Stack.stacked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
