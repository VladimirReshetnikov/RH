import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalScale
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedUnits
import IPRADerivations.Foundations.SequenceDefaults

/-! # The global multiplier of a zero-one table

Even when a dimension is zero the pivot program decodes a cell.
The total decoder returns zero on empty sequences and otherwise
repeats the last entry, so every possible pivot is still zero or one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr entry_past_end
  empty_sequence entry_zero length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_length table_row_length table_row subst_table)
open Primes (prime)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalPrimeValuation
open RationalPrimeValuationOrder (value_one)
open RationalSignedInteger (normalize_one)
open ValuationMul (val_congr val_one)
open private exponents from IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalScale

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k i j p x : PTm n}

def binaryEntry (a : PTm n) := a ≐ scalarZero ⋎ a ≐ scalarOne

def binaryRow (A k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ binaryEntry (cell (Syn.shift A) (Syn.shift i) (var 0)))

def binaryMatrix (A m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ binaryRow (Syn.shift A) (Syn.shift k) (var 0))

ipra_subst binaryEntry [subst_scalarZero,subst_scalarOne]
ipra_subst binaryRow [subst_cell,subst_binaryEntry,Syn.subst_shift,Syn.shift_subst]
ipra_subst binaryMatrix [subst_binaryRow,Syn.subst_shift,Syn.shift_subst]

theorem binary_at (h : Γ ⊢[PRAAx] binaryMatrix A m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] binaryEntry (cell A i j) := by
  have row : Γ ⊢[PRAAx] binaryRow A k i := by
    ipra_elim h at i with [hi] using [binaryMatrix,subst_binaryRow]
  ipra_elim row at j with [hj] using [binaryRow,subst_cell,subst_binaryEntry]

theorem scalarZero_code : Γ ⊢[PRAAx] (scalarZero : PTm n) ≐ zero := by
  refine (normalize_one (ZT.ofNat zero)).eqTrans ?_
  unfold RationalIntegerNormalization.integerCode RationalIntegerNormalization.positivePart
    RationalIntegerNormalization.negativePart ZT.ofNat
  ipra_rw [monus_zero _]
  unfold pairT
  ipra_ring

private theorem binary_default (h : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] binaryEntry x :=
  .orI₁ (h.eqTrans scalarZero_code.eqSymm)

private theorem binary_at_row {f : PTm 3} (j : PTm n)
    (h : Γ ⊢[PRAAx] binaryMatrix (table f m k x) m k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] binaryEntry (cell (table f m k x) i j) := by
  ipra_cases lt_or_le j k as [early,late] with [h,hi]
  · exact binary_at h hi early
  ipra_cases zero_or_succ k as [z,pos] with [h,hi,late]
  · apply binary_default
    refine (entry_congr (table_row _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
    ipra_rw [z] using [GaussianRationalFiberVandermonde.subst_row,subst_entry]
    exact (entry_congr (empty_sequence _ _) (.eqRefl _)).eqTrans (entry_zero _)
  · have len := table_row_length f m k x i hi
    have eq := (entry_past_end (le_congr len.eqSymm (.eqRefl _) late)).eqTrans
      (entry_congr (.eqRefl _) (congrPred len))
    unfold cell
    ipra_rw [eq] using [subst_binaryEntry]
    exact binary_at h hi (Common.pred_lt pos)

theorem binary_table_at {f : PTm 3} (i j : PTm n)
    (h : Γ ⊢[PRAAx] binaryMatrix (table f m k x) m k) :
    Γ ⊢[PRAAx] binaryEntry (cell (table f m k x) i j) := by
  ipra_cases lt_or_le i m as [early,late] with [h]
  · exact binary_at_row j h early
  ipra_cases zero_or_succ m as [z,pos] with [h,late]
  · apply binary_default
    ipra_rw [z] using [subst_cell,subst_table]
    exact (entry_congr ((entry_congr (empty_sequence _ _) (.eqRefl _)).eqTrans
      (entry_zero i)) (.eqRefl _)).eqTrans (entry_zero j)
  · have len := table_length (Γ := le m i :: Γ) f m k x
    have eq := (entry_past_end (le_congr len.wk.eqSymm (.eqRefl _) late)).eqTrans
      (entry_congr (.eqRefl _) (congrPred len.wk))
    unfold cell
    ipra_rw [eq] using [subst_binaryEntry,subst_entry]
    exact binary_at_row j h (Common.pred_lt pos)

theorem binary_denominator (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] binaryEntry x) :
    Γ ⊢[PRAAx] ZT.eq (denominatorExponent p x) (ZT.ofNat zero) := by
  ipra_cases h as [z,o] with [hp]
  · ipra_rw [z] using [ZT.eq,subst_denominatorExponent]
    have den := (val_congr p (normalize_unit_denominator (ZT.ofNat zero))).eqTrans
      (val_one hp.andE₁)
    have num := RationalDivision.zabs_eq_zero_of_rationalEq_zero
      (Γ := (x ≐ scalarZero) :: Γ) (RationalDivision.rationalEq_refl _)
    exact congrAdd den (mul_eq_zero_of_left ((congrMonus (.eqRefl one)
      (congrMonus (.eqRefl one) num)).eqTrans Signum.sg_zero)).eqSymm
  · ipra_rw [o] using [ZT.eq,subst_denominatorExponent]
    have e := value_one _ hp
    apply ZT.derive
    rw [← ZT.toZ_eq (denominator_exact p e.andE₁),ZT.toZ_neg,ZT.toZ_eq e.andE₂]
    simp only [ZT.toZ,ZT.ofNat,Q.mk_zero,map_zero,sub_self,neg_zero]

theorem globalScale_binary {f : PTm 3}
    (h : Γ ⊢[PRAAx] binaryMatrix (table f m k x) m k) :
    Γ ⊢[PRAAx] globalScale (table f m k x) m k ≐ scalarOne := by
  apply prescribed_one exponents
  ipra_enter [hp] with [h] using [subst_binaryMatrix,subst_table]
  ipra_scope p sh Δ
  apply ZT.derive
  have g := globalScale_value (table f (sh m) (sh k) (sh x)) (sh m) (sh k) hp
  exact (ZT.toZ_eq g).trans (ZT.toZ_eq (binary_denominator hp (binary_table_at _ _ h)))

open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_diag identityMat_off)

theorem binary_identity (m : PTm n) :
    Γ ⊢[PRAAx] binaryMatrix (identityMat m) m m := by
  unfold binaryMatrix binaryRow
  ipra_enter [hi,hj] using [subst_binaryEntry,subst_identityMat,subst_cell]
  ipra_scope [i,j] sh Δ
  ipra_cases eq_or_ne i j as [e,ne] with [hi,hj]
  · exact .orI₂ (identityMat_diag _ _ _ hi hj e)
  · exact .orI₁ (identityMat_off _ _ _ hi hj ne)

theorem globalScale_identity (m : PTm n) :
    Γ ⊢[PRAAx] globalScale (identityMat m) m m ≐ scalarOne :=
  globalScale_binary (binary_identity m)

#print axioms globalScale_binary
#print axioms globalScale_identity

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
