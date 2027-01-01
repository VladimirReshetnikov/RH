import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAlignment
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSpecialization
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.SequenceEntries

/-! # Removing the first rows of a filling diagram

At depth zero we retain the original diagram, including its labels.
Positive depths rebuild each selector from the initial rows of its
remaining column. Both height and dimension saturate at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open GaussianFillingAction (columns subst_columns columns_at initialFilling subst_initialFilling
  initialFilling_at assignedDimensions subst_assignedDimensions assigned_dimension_at)
open GaussianInitialSelectors (initialRows subst_initialRows)
open GaussianRationalMatrixFiniteSums (scalarData)
open SpreadMassFibers (covers subst_covers)
open GaussianFillingBlocks (column subst_column column_shape column_valid)
open GaussianFillingExtension (fits subst_fits fits_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension fillingValid
  subst_fillingValid subst_columnValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d k j : PTm n}

private def trimBody : PTm 2 :=
  let c := entry (fstT (var 1)) (var 0)
  let j := sndT (var 1)
  column (monus (dimension c) j) (monus (height c) j)

def trim (D d j : PTm n) := below j one D (sequence trimBody d (pairT D j))

ipra_subst trim

theorem trim_zero (D d : PTm n) : Γ ⊢[PRAAx] trim D d zero ≐ D :=
  of_lt _ _ (le_refl one)

theorem trim_at (D : PTm n) (hj : Γ ⊢[PRAAx] le one j) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (trim D d j) k ≐
      column (monus (dimension (entry D k)) j) (monus (height (entry D k)) j) := by
  refine (entry_congr (of_le _ _ hj) (.eqRefl _)).eqTrans ?_
  ipra_seq hk [trimBody,subst_column,subst_dimension,subst_height,subst_entry]

theorem trim_height (D j : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] height (entry (trim D d j) k) ≐ monus (height (entry D k)) j := by
  ipra_cases (lt_or_le j one) as [z,hj] with [hk]
  · ipra_rw [Order.eq_zero_of_lt_one z,trim_zero D d,monus_zero] using [subst_trim,subst_entry,subst_height]
  · exact ((congrSnd (trim_at D hj hk)).eqTrans (column_shape _ _)).sndE

theorem trim_dimension (D j : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry (trim D d j) k) ≐ monus (dimension (entry D k)) j := by
  ipra_cases (lt_or_le j one) as [z,hj] with [hk]
  · ipra_rw [Order.eq_zero_of_lt_one z,trim_zero D d,monus_zero] using [subst_trim,subst_entry,subst_dimension]
  · exact ((congrSnd (trim_at D hj hk)).eqTrans (column_shape _ _)).fstE

theorem trim_mono (j : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (monus a j) (monus b j) :=
  Order.monus_le_of_le_add (le_trans h (Common.le_add_monus b j))

theorem trim_fits (j : PTm n) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] fits (trim D d j) d := by
  unfold fits
  ipra_enter [hk] with [fit] using [subst_fits,subst_trim,subst_entry,subst_height,subst_dimension]
  ipra_scope k sh Δ shifting [D,j]
  exact le_congr (trim_height D' j' hk).eqSymm (trim_dimension D' j' hk).eqSymm
    (trim_mono j' (fits_at fit hk))

theorem trim_valid (j : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] fillingValid (trim D d j) d := by
  ipra_cases (lt_or_le j one) as [z,hj] with [hd,fit]
  · ipra_rw [Order.eq_zero_of_lt_one z,trim_zero D d] using [subst_trim,subst_fillingValid]
    exact hd
  · unfold fillingValid
    ipra_enter [hk] with [fit,hj] using [subst_fits,subst_trim,subst_entry,subst_columnValid]
    ipra_scope k sh Δ shifting [D,j]
    ipra_rw [trim_at D' hj hk] using [subst_columnValid]
    exact column_valid (trim_mono j' (fits_at fit hk))

theorem trim_initial (j : PTm n) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    Γ ⊢[PRAAx] columns (trim D d j) d ≐ initialFilling (trim D d j) d := by
  ipra_cases (lt_or_le j one) as [z,hj] with [init]
  · ipra_rw [Order.eq_zero_of_lt_one z,trim_zero D d] using [subst_trim,subst_columns,subst_initialFilling]
    exact init
  · refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
    ipra_enter [hk] with [hj] using [subst_trim,subst_columns,subst_initialFilling]
    ipra_scope k sh Δ shifting [D,j]
    refine (columns_at _ _ _ hk).eqTrans (Prf.eqTrans ?_ (initialFilling_at _ hk).eqSymm)
    ipra_rw [trim_height D' j' hk] using [subst_initialRows]
    let h := monus (height (entry D' k)) j'
    let m := monus (dimension (entry D' k)) j'
    have data := (congrFst (trim_at D' hj hk)).eqTrans
      (fst_pair (scalarData zero zero (initialRows h) (initialRows h)) (pairT m h))
    exact data.sndE.sndE.sndE

theorem trim_assigned {g : PTm 2} {F M y : PTm n} (j : PTm n)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    Γ ⊢[PRAAx] assignedDimensions g (trim D d j) (trim F M j) d y := by
  unfold assignedDimensions
  ipra_enter [hk] with [c,h] using [subst_trim,subst_covers,subst_assignedDimensions,
    subst_dimension,subst_entry,subst_inst2]
  ipra_scope k sh Δ shifting [D,j,F]
  refine (trim_dimension D' j' hk).eqTrans ((congrMonus (assigned_dimension_at h hk)
    (.eqRefl _)).eqTrans (trim_dimension F' j' ?_).eqSymm)
  ipra_elim c at k with [hk] using [covers,subst_inst2]

#print axioms subst_trim
#print axioms trim_zero
#print axioms trim_at
#print axioms trim_height
#print axioms trim_dimension
#print axioms trim_mono
#print axioms trim_fits
#print axioms trim_valid
#print axioms trim_initial
#print axioms trim_assigned

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
