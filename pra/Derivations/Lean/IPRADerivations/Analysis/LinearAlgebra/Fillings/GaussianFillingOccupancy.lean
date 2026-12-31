import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDecodedDelta
import IPRADerivations.Combinatorics.OccupancyMajorization

/-! # Row multiplicities of a decoded filling

At each column one may count just an initial segment of its entries.
In particular, setting the height to zero outside a given class of
columns gives the factorial comparison for that class alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.GaussianFillingOccupancy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (admissible binaryColumn initial factorial_le)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count subst_count count_eq_cnt
  support_sum indicator_count)
open LeanProofs.IPRA.Pigeonhole (noRep count_le_one inst2_E subst_noRep)
open TerminalFillingDiagramRows (decodedFilling decoded_increasing decoded_valid
  diagram_row_at subst_decodedFilling)
open TerminalFillingMinorAction (selectionIn selection_in_at subst_selectionIn)
open TerminalFillingProductAction (dimension height fillingValid retainedFillingCount)
open TerminalRowIncreasing (increasingRows increasing_at subst_increasingRows)
open TerminalRowRanks (selectedRowB)
open private selected_row_at from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowRanks

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D d N P m b j i x : PTm n} {h : PTm 2}

/-- The frequency of row i in the indicated prefix of column j. -/
def incidence (h : PTm 2) : PTm 3 :=
  count selectedRowB (inst2 h (var 1) (fstT (var 2))) (entry (sndT (var 2)) (var 1)) (var 0)

theorem incidence_at (h : PTm 2) (i j x P : PTm n) :
    Γ ⊢[PRAAx] inst3 (incidence h) i j (pairT x P) ≐
      count selectedRowB (inst2 h j x) (entry P j) i := by
  ipra_eval! [incidence,subst_count,subst_inst2,subst_entry]

theorem distinct_prefix (ordered : Γ ⊢[PRAAx] increasingRows P m) (cut : Γ ⊢[PRAAx] le b m) :
    Γ ⊢[PRAAx] noRep selectedRowB b P := by
  unfold noRep
  ipra_enter [hj] with [ordered,cut]
  rw [inst2_E,selected_row_at]
  apply MultiSums.sum2_zero_of_bounded
  ipra_enter [hi] with [ordered,cut,hj]
  rw [Permutation.inst3_mB,selected_row_at]
  exact eqb_of_ne (Common.ne_of_lt (increasing_at _ _ ordered hi (lt_of_lt_of_le hj cut)))

theorem column_count
    (distinct : Γ ⊢[PRAAx] noRep selectedRowB (inst2 h j x) (entry P j))
    (range : Γ ⊢[PRAAx] selectionIn (entry P j) m b)
    (cut : Γ ⊢[PRAAx] le (inst2 h j x) m) (size : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] inst2 (pB (incidence h)) j (pairT N (pairT x P)) ≐ inst2 h j x := by
  refine (pB_at _ _ _ _).eqTrans (support_sum selectedRowB _ _ _ _ _ ?_ distinct ?_)
  · ipra_enter [ht] with [range,cut,size]
    rw [selected_row_at]
    exact lt_of_lt_of_le (selection_in_at range (lt_of_lt_of_le ht cut)) size
  · ipra_enter [_hi] with [distinct]
    exact (Fubini.col_pt _ _ _ _).eqTrans ((incidence_at _ _ _ _ _).eqTrans
      (indicator_count _ distinct).eqSymm)

theorem column_binary (N : PTm n)
    (distinct : Γ ⊢[PRAAx] noRep selectedRowB (inst2 h j x) (entry P j)) :
    Γ ⊢[PRAAx] binaryColumn (incidence h) N (pairT x P) j := by
  unfold binaryColumn
  ipra_enter [_hi] with [distinct]
  exact le_congr ((incidence_at _ _ _ _ _).eqTrans (count_eq_cnt _ _ _ _)).eqSymm
    (.eqRefl _) (count_le_one distinct)

def fits (D d N : PTm n) (h : PTm 2) (x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift d) ⟶
    le (inst2 h (var 0) (Syn.shift x)) (height (entry (Syn.shift D) (var 0))) ⋏
    le (dimension (entry (Syn.shift D) (var 0))) (Syn.shift N))

ipra_subst fits

theorem decoded_columns (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (hj : Γ ⊢[PRAAx] lt j d) :
    let P := decodedFilling D d i
    Γ ⊢[PRAAx] binaryColumn (incidence h) N (pairT x P) j ⋏
      inst2 (pB (incidence h)) j (pairT N (pairT x P)) ≐ inst2 h j x := by
  have shape : Γ ⊢[PRAAx] le (inst2 h j x) (height (entry D j)) ⋏ le (dimension (entry D j)) N := by
    ipra_elim schedule at j with [hj] using [fits]
  have fresh := distinct_prefix (decoded_increasing D d i j hi hj) shape.andE₁
  have range := diagram_row_at D _ _ j (decoded_valid D d i hd) hj
  exact .andI (column_binary N fresh) (column_count fresh range shape.andE₁ shape.andE₂)

theorem decoded_admissible (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x) :
    Γ ⊢[PRAAx] admissible (incidence h) h N d (pairT x (decodedFilling D d i)) x := by
  unfold admissible
  ipra_enter [hj] with [hd,hi,schedule]
  have col := decoded_columns hd hi schedule hj
  exact .andI col.andE₁ (le_congr col.andE₂.eqSymm (.eqRefl _) (le_refl _))

theorem decoded_total (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (incidence h))) N (pairT d (pairT x (decodedFilling D d i))) ≐
      ap2 (sumF h) d x := by
  refine (fubini _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] with [hd,hi,schedule]
  exact (decoded_columns hd hi schedule hj).andE₂

theorem decoded_factorial_le (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x) :
    Γ ⊢[PRAAx] le
      (ap2 (prodF (factorials (oB (incidence h)))) N (pairT d (pairT x (decodedFilling D d i))))
      (ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)) :=
  factorial_le (decoded_admissible hd hi schedule)

#print axioms incidence_at
#print axioms distinct_prefix
#print axioms column_count
#print axioms column_binary
#print axioms subst_fits
#print axioms decoded_columns
#print axioms decoded_admissible
#print axioms decoded_total
#print axioms decoded_factorial_le

end LeanProofs.IPRA.Analysis.GaussianFillingOccupancy
