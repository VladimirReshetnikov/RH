import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixClearingBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSampling

/-! # Signed numerator columns with one common denominator

Accept any supplied common scale. When none is available, clear
the transpose so that each original column is stored as one
signed vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalColumnDenominator

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalFiberVandermonde (table_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (scalar_congr)
open RationalSupMetric (coordinate subst_coordinate normalizedList subst_normalizedList
  commonDenominator subst_commonDenominator commonDenominator_one_le)
open RationalMatrixClearingBounds (cleared_representation)
open RationalArithmetic (represents subst_represents recode_guard)
open RationalArgmin (rationalEq)
open RationalSignedCommonDenominator (represented_normalize)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode)
open RationalIntegerNormalization (normalize)
open private represents_of_rationalEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (Y m j x D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ represents
    (cell (Syn.shift Y) (var 0) (Syn.shift j)) (coordinate (Syn.shift x) (var 0)) (Syn.shift D))

def columns (Y m k P D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ column (Syn.shift Y) (Syn.shift m)
    (var 0) (entry (Syn.shift P) (var 0)) (Syn.shift D))

def scale (Y m k : PTm n) := commonDenominator (transpose Y m k) m
def numerators (Y m k : PTm n) := normalizedList (transpose Y m k) m

ipra_subst column [Syn.shift_subst,Syn.subst_shift]
ipra_subst columns [Syn.shift_subst,Syn.subst_shift]
ipra_subst scale
ipra_subst numerators

theorem at_column {Y m k P D j : PTm n} (h : Γ ⊢[PRAAx] columns Y m k P D)
    (hj : Γ ⊢[PRAAx] lt j k) : Γ ⊢[PRAAx] column Y m j (entry P j) D := by
  ipra_elim h at j with [hj] using [columns,subst_column,subst_entry]

theorem at_row {Y m j x D i : PTm n} (h : Γ ⊢[PRAAx] column Y m j x D)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] represents (cell Y i j) (coordinate x i) D := by
  ipra_elim h at i with [hi] using [column,subst_represents,subst_cell,subst_coordinate]

theorem normalized {q D : PTm n} {u : ZT n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] represents q u D) : Γ ⊢[PRAAx] rationalEq (normalize u D) q :=
  rationalEq_trans (rationalEq_of_eq (represented_normalize _ _ u hd (recode_guard q)
    (represents_of_rationalEq (rationalEq_recode q) h)).eqSymm) (rationalEq_recode q)

theorem cleared (Y m k : PTm n) : Γ ⊢[PRAAx] le one (scale Y m k) ⋏
    columns Y m k (numerators Y m k) (scale Y m k) := by
  refine .andI (commonDenominator_one_le _ _) ?_
  unfold columns column
  ipra_enter [hj,hi] using [subst_scale,subst_numerators,subst_represents,subst_entry,subst_cell,
    subst_coordinate]
  ipra_scope [j,i] sh Δ shifting [Y,m,k]
  have size : Δ ⊢[PRAAx] length (transpose Y' m' k') ≐ k' := table_length _ _ _ _
  exact scalar_congr (transpose_lookup Y' m' k' j i hj hi) (.eqRefl _) (.eqRefl _)
    (cleared_representation _ _ _ _ (lt_congr (.eqRefl _) size.eqSymm hj) hi)

#print axioms cleared

theorem zero_numerator {q D : PTm n} {u : ZT n}
    (eq : Γ ⊢[PRAAx] rationalEq q RationalGaussianEmbedding.scalarZero)
    (h : Γ ⊢[PRAAx] represents q u D) : Γ ⊢[PRAAx] ZT.eq u (ZT.natLit 0) := by
  have z := represents_of_rationalEq eq
    (RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
  apply DiophantineNumberTheory.MinkowskiCenters.integer_cancel (RationalSupMetric.denominatorOf q)
    _ _ (RationalArgmin.denominator_positive q)
  apply ZT.derive
  have a := ZT.toZ_eq h
  have b := ZT.toZ_eq z
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_natLit,Q.mk_zero,Q.mk_one,map_zero,map_one,
    Nat.cast_zero] at a b ⊢
  linear_combination a - Groth.ι (IPRA.Q.mk Γ D) * b

#print axioms zero_numerator

end LeanProofs.IPRA.Analysis.RationalColumnDenominator
