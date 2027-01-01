import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels
import IPRADerivations.Core.OffsetOrder

/-! # Paired row and column labels for grouped matrices

Pair the row in the stack of blocks of stride R with the local column.
Blocks need not occupy their whole stride. Quotient and remainder recover
the block and local row from the first component. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMatrixFiniteSums (scalarFields)
open SpreadMassFibers (covers)
open TerminalFillingDiagramFactors (decoded_column_of_shape)
open TerminalFillingDiagramRows (decodedFilling decoded_filling_at subst_decodedFilling same_shape_at)
open TerminalFillingProductAction (dimension subst_dimension height sameColumnShape fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M R y k i j p : PTm n} {g : PTm 2}

private def pairedCell : PTm 3 := pairT (var 2 + var 0) (var 1)

private def pairedTable (g : PTm 2) : PTm 2 :=
  let m := dimension (entry (fstT (var 1)) (var 0))
  let z := sndT (var 1)
  table pairedCell m m (inst2 g (var 0) (sndT z) * fstT z)

def paired (g : PTm 2) (D d R y : PTm n) :=
  let labels := sequence (pairedTable g) d (pairT D (pairT R y))
  records D labels zero (columns D d) (columns D d) d

def pairedBound (M R : PTm n) := pairT (M*R) R

private def pairedRead : PTm 2 :=
  let a := fstT (var 0)
  let r := sndT (var 1)
  cell (entry (fstT (var 1)) (quo a r)) (rem a r) (sndT (var 0))

def pairedValues (W M R : PTm n) := sequence pairedRead (pairedBound M R) (pairT W R)

ipra_subst [paired,pairedBound,pairedValues]

theorem paired_shape (g : PTm 2) (D d R y : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (paired g D d R y) D d :=
  shape _ _ _ _ _ _

theorem paired_valid (g : PTm 2) (R y : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] fillingValid (paired g D d R y) d :=
  valid _ _ _ _ _ (columns_valid D d hd) (columns_valid D d hd)

theorem paired_count (g : PTm 2) (D d R y : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount (paired g D d R y) d ≐ retainedFillingCount D d :=
  count _ _ _ _ _ _

theorem paired_dimension (g : PTm 2) (R y : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry (paired g D d R y) k) ≐ dimension (entry D k) :=
  (same_shape_at _ _ _ _ (paired_shape g D d R y) hk).andE₁

theorem paired_height (g : PTm 2) (R y : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] height (entry (paired g D d R y) k) ≐ height (entry D k) :=
  (same_shape_at _ _ _ _ (paired_shape g D d R y) hk).andE₂

theorem paired_assigned (R : PTm n) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] assignedDimensions g (paired g D d R y) E d y := by
  unfold assignedDimensions
  ipra_enter [hk] with [h] using [subst_assignedDimensions,subst_dimension,subst_entry,
    subst_paired,subst_inst2]
  exact (paired_dimension g _ _ hk).eqTrans (assigned_dimension_at h hk)

theorem paired_columns (g : PTm 2) (D d R y : PTm n) :
    Γ ⊢[PRAAx] columns (paired g D d R y) d ≐ columns D d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] using [subst_columns,subst_paired,subst_entry]
  ipra_scope k sh Δ shifting [D,d,R,y]
  exact (columns_at _ _ _ hk).eqTrans (field_at D'
    (sequence (pairedTable g) d' (pairT D' (pairT R' y'))) zero (columns D' d') (columns D' d') 3 hk)

theorem paired_decoded (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount (paired g D d R y) d)) :
    Γ ⊢[PRAAx] decodedFilling (paired g D d R y) d i ≐ decodedFilling D d i := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [hi] using [subst_decodedFilling,subst_paired,subst_entry,subst_retainedFillingCount]
  exact (decoded_filling_at _ _ _ _ hk).eqTrans
    (decoded_column_of_shape _ _ _ _ _ (paired_shape g _ _ _ _) hi hk)

theorem paired_at (g : PTm 2) (R y : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (scalarFields (fstT (entry (paired g D d R y) k)) 0) i j ≐
      pairT (inst2 g k y * R + i) j := by
  let labels := sequence (pairedTable g) d (pairT D (pairT R y))
  let m := dimension (entry D k)
  have a : Γ ⊢[PRAAx] scalarFields (fstT (entry (paired g D d R y) k)) 0 ≐ entry labels k :=
    field_at D labels zero (columns D d) (columns D d) 0 hk
  have b : Γ ⊢[PRAAx] entry labels k ≐ table pairedCell m m (inst2 g k y * R) := by
    ipra_seq hk [pairedTable,subst_table,subst_dimension,subst_entry,subst_inst2]
  ipra_rw [a.eqTrans b] using [subst_cell]
  ipra_table hi hj [pairedCell]

theorem paired_index_lt (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] lt (pairT (p*R+i) j) (pairedBound M R) := by
  have a := Order.mul_add_lt_mul hp hi
  have s := le_trans (add_le_add_right j (le_of_lt a)) (add_le_add_left (M*R) (le_of_lt hj))
  exact lt_of_le_of_lt (add_le_add_right _ (Common.mul_le_mul s s)) (Order.add_lt_add_left _ a)

theorem paired_lt (c : Γ ⊢[PRAAx] covers g d M y) (hm : Γ ⊢[PRAAx] dimensions D d R)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] lt (cell (scalarFields (fstT (entry (paired g D d R y) k)) 0) i j) (pairedBound M R) := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have m := dimension_le hm hk
  exact lt_congr (paired_at g R y hk hi hj).eqSymm (.eqRefl _)
    (paired_index_lt hp (lt_of_lt_of_le hi m) (lt_of_lt_of_le hj m))

theorem pairedValues_at (W : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] entry (pairedValues W M R) (pairT (p*R+i) j) ≐ cell (entry W p) i j := by
  have qr := BlockSum.qr_block (i := p) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi)) hi
  have read : Γ ⊢[PRAAx] entry (pairedValues W M R) (pairT (p*R+i) j) ≐
      cell (entry W (quo (p*R+i) R)) (rem (p*R+i) R) j := by
    ipra_seq (paired_index_lt hp hi hj) [pairedRead,subst_cell,subst_entry,rem,quo,subst_ap2]
  ipra_rw [read,qr.andE₁,qr.andE₂] using [subst_cell,subst_entry]

theorem paired_evaluation_at (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (hm : Γ ⊢[PRAAx] dimensions D d R) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (entry (matrices (paired g D d R y) (pairedValues W M R) d) k) i j ≐
      cell (entry W (inst2 g k y)) i j := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have m := dimension_le hm hk
  have a := paired_dimension (D := D) g R y hk
  refine (label_at _ _ _ _ _ _ hk (lt_congr (.eqRefl _) a.eqSymm hi)
    (lt_congr (.eqRefl _) a.eqSymm hj)).eqTrans ?_
  exact (entry_congr (.eqRefl _) (paired_at g R y hk hi hj)).eqTrans
    (pairedValues_at W hp (lt_of_lt_of_le hi m) (lt_of_lt_of_le hj m))

#print axioms subst_paired
#print axioms subst_pairedBound
#print axioms subst_pairedValues
#print axioms paired_shape
#print axioms paired_valid
#print axioms paired_count
#print axioms paired_dimension
#print axioms paired_height
#print axioms paired_assigned
#print axioms paired_columns
#print axioms paired_decoded
#print axioms paired_at
#print axioms paired_index_lt
#print axioms paired_lt
#print axioms pairedValues_at
#print axioms paired_evaluation_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
