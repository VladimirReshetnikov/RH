import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianCornerMinors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Foundations.GeneratedModels.DigitSeparation
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.StackedRowBlockIndexing

/-! # Reading bits from minors of a lower block unitriangular matrix

Each pair of rows in the lower left block records a bit and its
complement. Replacing row a by one of the pair tests the bit at
position o + B*a + b. The other leading minors stay equal to one. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianBinaryCorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_lt subst_digit)
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (block_row_div_mod block_row_index_lt)
open GaussianCornerMinors (corner fixedRow)
open GaussianInitialSelectors (initialRows replacedRows)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table delta subst_delta delta_canonical)
open GaussianScalarDeterminant (scalarDet)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open TerminalFillingMinorAction (minorTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h m a b B : PTm n}

def bit (w o B a b : PTm n) := digit two w (o+(B*a+b))

def testRow (w o B h a b : PTm n) := h+(two*b+bit w o B a b)

private def data (w o B r a : PTm n) := delta (rem r two) (bit w o B a (quo r two))

private def value (w o B h i j : PTm n) :=
  below i h (delta i j) (below j h (data w o B (monus i h) j) (delta i j))

private def body : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  value (fstT u) (sndT u) (fstT v) (sndT v) (var 0) (var 1)

def matrix (w o B h m : PTm n) := table body m m (pairT (pairT w o) (pairT B h))

ipra_subst bit [subst_digit]
ipra_subst testRow [subst_bit]
ipra_subst data [subst_delta,subst_bit,rem,quo,subst_ap2]
ipra_subst value [subst_below,subst_delta,subst_data]
ipra_subst matrix [subst_table]

private theorem matrix_at (w o B h : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix w o B h m) i j ≐ value w o B h i j := by
  ipra_table hi hj [body,subst_value]

theorem testRow_lt (w o : PTm n) (hb : Γ ⊢[PRAAx] lt b B)
    (room : Γ ⊢[PRAAx] le (h+two*B) m) :
    Γ ⊢[PRAAx] lt (testRow w o B h a b) m := by
  have step : Γ ⊢[PRAAx] lt (two*b+bit w o B a b) (two*B) :=
    block_row_index_lt _ _ _ _ hb (digit_lt _ _ Common.one_le_two)
  unfold testRow
  exact lt_of_lt_of_le (by ipra_le sl step) room

theorem matrix_corner (w o B h m : PTm n) : Γ ⊢[PRAAx] corner (matrix w o B h m) m h := by
  unfold corner fixedRow
  ipra_enter [hi,hj,outside] using [subst_matrix,subst_cell,subst_recode,subst_delta]
  ipra_scope [i,j] sh Δ shifting [w,o,B,h]
  refine (recode_congr ((matrix_at w' o' B' h' hi hj).eqTrans ?_)).eqTrans (recode_eq _ (delta_canonical _ _))
  unfold value
  ipra_cases lt_or_le i h' as [top,bot] with [outside]
  · exact of_lt _ _ top
  · refine (of_le _ _ bot).eqTrans ?_
    ipra_cases outside as [impossible,right] with [bot]
    · exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le impossible bot))
    · exact of_le _ _ right

theorem test_at (u w o : PTm n) (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b B)
    (room : Γ ⊢[PRAAx] le (h+two*B) m) :
    Γ ⊢[PRAAx] cell (matrix w o B h m) (testRow u o B h a b) a ≐
      delta (bit u o B a b) (bit w o B a b) := by
  have fit := le_trans (le_add_right h (two*B)) room
  refine (matrix_at w o B h (testRow_lt u o hb room) (lt_of_lt_of_le ha fit)).eqTrans ?_
  unfold value testRow
  refine (of_le _ _ (le_add_right _ _)).eqTrans ((of_lt _ _ ha).eqTrans ?_)
  have d := block_row_div_mod (Γ := Γ) two b (bit u o B a b) Common.one_le_two (digit_lt _ _ Common.one_le_two)
  unfold data
  ipra_rw [add_monus' (two*b+bit u o B a b) h,d.andE₁,d.andE₂] using [subst_delta,subst_bit,quo,rem,subst_ap2]

theorem test_minor (u w o : PTm n) (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b B)
    (room : Γ ⊢[PRAAx] le (h+two*B) m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (matrix w o B h m)
      (replacedRows h a (testRow u o B h a b)) (initialRows h) m h) h ≐
      delta (bit u o B a b) (bit w o B a b) := by
  have fit := le_trans (le_add_right h (two*B)) room
  exact (GaussianCornerMinors.replacement (matrix_corner _ _ _ _ _) fit ha (testRow_lt u o hb room)).eqTrans
    ((recode_congr (test_at u w o ha hb room)).eqTrans (recode_eq _ (delta_canonical _ _)))

#print axioms subst_bit
#print axioms subst_testRow
#print axioms subst_matrix
#print axioms testRow_lt
#print axioms matrix_corner
#print axioms test_at
#print axioms test_minor

end LeanProofs.IPRA.Analysis.GaussianBinaryCorner
