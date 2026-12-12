import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussUnitDensity

/-! A trace-coordinate criterion in the order
(coefficient, lattice vector). In the regular representation
with coefficient basis starting at 1, multiplying the first
basis element by basis element a has coefficient ℓ equal to
[ℓ = a]. Pairing two lattice vectors in the same summand
adds the factor [j = k]. Only this strip of entries is used. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one coprime_dvd_left)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
open Rank.Doubled (selfAdjoint)
open Rank.Cofactor.Stack (stack subst_stack cellAt read_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)

open SourceCoefficientReductionSignedScalar (signed_congr_parts)
open GaussianRationalFiberVandermonde (subst_delta)
open Rank.Cofactor.Stack (address)

def dualRow (T : PTm 2) (m f z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f*Syn.shift m) ⟶
    cell (trace T (quo (Syn.shift i) (Syn.shift m)) (Syn.shift z))
        (rem (Syn.shift i) (Syn.shift m)) (var 0) ≐
      signed (eqb (quo (Syn.shift i) (Syn.shift m)) (quo (var 0) (Syn.shift m))*
        eqb (rem (Syn.shift i) (Syn.shift m)) (rem (var 0) (Syn.shift m))) zero)

def dualCoordinates (T : PTm 2) (m f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f*Syn.shift m) ⟶
    dualRow T (Syn.shift m) (Syn.shift f) (Syn.shift z) (var 0))

ipra_subst dualRow [Syn.subst_shift,Syn.shift_subst,subst_trace,subst_cell,subst_signed]
ipra_subst dualCoordinates [Syn.subst_shift,Syn.shift_subst,subst_dualRow]

theorem coordinate (i m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] i ≐ quo i m*m+rem i m :=
  (div_mod_at (Common.pos_of_one_le hm)).andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))

theorem coordinates (i j m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] eqb i j ≐ eqb (quo i m) (quo j m)*eqb (rem i m) (rem j m) := by
  have p := Common.pos_of_one_le hm
  refine Prf.eqTrans ?_ (address (quo i m) (quo j m) m (rem i m) (rem j m)
    (div_mod_at p).andE₂ (div_mod_at p).andE₂)
  exact Common.congrEqb (coordinate _ _ hm) (coordinate _ _ hm)

theorem unit_entry (i j m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] signed (eqb (quo i m) (quo j m)*eqb (rem i m) (rem j m)) zero ≐
      GaussianRationalFiberVandermonde.delta i j := by
  refine (signed_congr_parts (coordinates i j m hm).eqSymm (.eqRefl _)).eqTrans ?_
  have e := axis (Γ := Γ) j i zero
  change Γ ⊢[PRAAx] signed (Syn.subst ![j,i,zero] axes) zero ≐ _ at e
  simpa only [axes,subst_eqb,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using e

theorem pivot_row (T : PTm 2) (m f z i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (f*m)) (u : Γ ⊢[PRAAx] dualRow T m f z i) :
    Γ ⊢[PRAAx] pivotRow T m z i := by
  unfold pivotRow
  ipra_enter [hj] with [hi,hm] using [subst_delta,subst_trace,subst_cell]
  exact (u.allOpen.wk.impE (le_trans hj hi)).eqTrans (unit_entry _ _ _ hm)

theorem pivots_of_dual (T : PTm 2) (m f z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] dualCoordinates T m f z) :
    Γ ⊢[PRAAx] pivots T m f z := by
  unfold pivots
  ipra_enter [hi] with [hm] using [subst_pivotRow]
  exact pivot_row T _ _ _ _ hm hi (h.allOpen.wk.impE hi)

theorem density_of_dual (B : Data) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one (inst1 B.F y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y)
    (u : Γ ⊢[PRAAx] dualCoordinates B.T (probeWidth B y) (inst1 B.F y) y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      let T := total (model (primitiveData B)).debit f (inst1 B.K y) y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*T)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  have hm : Γ ⊢[PRAAx] le one (probeWidth B y) := by unfold probeWidth Rank.width; ipra_le!
  exact density_of_pivots B A Q _ _ _ _ _ _ _ _ hd hf room src s h
    (pivots_of_dual _ _ _ _ hm u) comparison

#print axioms density_of_dual
#print axioms pivots_of_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
