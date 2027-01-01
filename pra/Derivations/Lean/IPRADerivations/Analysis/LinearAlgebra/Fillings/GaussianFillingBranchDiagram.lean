import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAlignment
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch
import IPRADerivations.Core.PredecessorBounds

/-! # Branching a diagram by a mask of removed boxes

Reduce each dimension by one. A full column loses its final box.
For a shorter column a zero mask keeps its height, while a positive
mask removes the final box if there is one. The lower diagram uses
initial selectors and retains the original column order. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianFillingBlocks (column subst_column column_shape column_valid diagram subst_diagram dimension_at)
open GaussianFillingExtension (fits subst_fits fits_at)
open SpreadCodedMatrixAlgebra (matId)
open SpreadOrthogonalProjector (gram)
open TerminalFillingProductAction (height subst_height dimension subst_dimension fillingValid
  subst_columnValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d k h m b : PTm n}

def positiveDimensions (D d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ le one (dimension (entry (Syn.shift D) (var 0))))

ipra_subst positiveDimensions

theorem positive_at (pos : Γ ⊢[PRAAx] positiveDimensions D d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] le one (dimension (entry D k)) := by
  ipra_elim pos at k with [hk] using [positiveDimensions,subst_dimension,subst_entry]

theorem positive_diagram (f : PTm 2) (M W N z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] positiveDimensions (diagram f M W N m z) (M*W) := by
  unfold positiveDimensions
  ipra_enter [hk] with [hm] using [subst_diagram,subst_dimension,subst_entry]
  exact le_congr (.eqRefl _) (dimension_at f _ _ _ hk).eqSymm hm

def lowerHeight (h m b : PTm n) := below b one (below h m h (pred h)) (pred h)

ipra_subst lowerHeight

theorem lowerHeight_keep (short : Γ ⊢[PRAAx] lt h m) (off : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] lowerHeight h m b ≐ h :=
  (of_lt _ _ (lt_congr off.eqSymm (.eqRefl _) (le_refl one))).eqTrans (of_lt _ _ short)

theorem lowerHeight_drop (h m : PTm n) (on : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lowerHeight h m b ≐ pred h :=
  of_le _ _ on

theorem lowerHeight_full (b : PTm n) (full : Γ ⊢[PRAAx] le m h) :
    Γ ⊢[PRAAx] lowerHeight h m b ≐ pred h := by
  ipra_cases (lt_or_le b one) as [off,on] with [full]
  · exact (of_lt _ _ off).eqTrans (of_le _ _ full)
  · exact lowerHeight_drop h m on

theorem lowerHeight_cases (h m b : PTm n) :
    Γ ⊢[PRAAx] (lt h m ⋏ (lowerHeight h m b ≐ h)) ⋎ (lowerHeight h m b ≐ pred h) := by
  ipra_cases (lt_or_le h m) as [short,full]
  · ipra_cases (lt_or_le b one) as [off,on] with [short]
    · exact .orI₁ (.andI short ((of_lt _ _ off).eqTrans (of_lt _ _ short)))
    · exact .orI₂ (lowerHeight_drop h m on)
  · exact .orI₂ (lowerHeight_full b full)

theorem lowerHeight_bounds (h m b : PTm n) :
    Γ ⊢[PRAAx] le (lowerHeight h m b) h ⋏ le h (succ (lowerHeight h m b)) := by
  ipra_cases (lowerHeight_cases h m b) as [keep,drop]
  · ipra_rw [keep.andE₂]
    exact .andI (le_refl _) (le_succ_self _)
  · ipra_rw [drop]
    exact .andI (Common.predecessor_le _) (Common.le_succ_pred _)

theorem lowerHeight_fits (b : PTm n) (fit : Γ ⊢[PRAAx] le h m) (pos : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (lowerHeight h m b) (pred m) := by
  ipra_cases (lowerHeight_cases h m b) as [keep,drop] with [fit,pos]
  · exact le_congr keep.andE₂.eqSymm (.eqRefl _) (Common.le_pred_of_lt keep.andE₁)
  · exact le_congr drop.eqSymm (.eqRefl _) (Common.le_pred_of_lt (Common.pred_lt_of_le pos fit))

private def lowerBody : PTm 2 :=
  let c := entry (fstT (var 1)) (var 0)
  let b := entry (sndT (var 1)) (var 0)
  column (pred (dimension c)) (lowerHeight (height c) (dimension c) b)

def lower (D mask d : PTm n) := sequence lowerBody d (pairT D mask)

ipra_subst lower

theorem lower_at (D mask : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let h := height (entry D k)
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] entry (lower D mask d) k ≐ column (pred m) (lowerHeight h m (entry mask k)) := by
  dsimp only
  ipra_seq hk [lowerBody,subst_column,subst_lowerHeight,subst_height,subst_dimension,subst_entry]

theorem lower_dimension (D mask : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry (lower D mask d) k) ≐ pred (dimension (entry D k)) :=
  ((congrSnd (lower_at D mask hk)).eqTrans (column_shape _ _)).fstE

theorem lower_height (D mask : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] height (entry (lower D mask d) k) ≐
      lowerHeight (height (entry D k)) (dimension (entry D k)) (entry mask k) :=
  ((congrSnd (lower_at D mask hk)).eqTrans (column_shape _ _)).sndE

theorem lower_valid (mask : PTm n) (fit : Γ ⊢[PRAAx] fits D d)
    (pos : Γ ⊢[PRAAx] positiveDimensions D d) :
    Γ ⊢[PRAAx] fillingValid (lower D mask d) d := by
  unfold fillingValid
  ipra_enter [hk] with [fit,pos] using [subst_fits,subst_positiveDimensions,subst_lower,
    subst_columnValid,subst_entry]
  ipra_scope k sh Δ shifting [D,mask]
  ipra_rw [lower_at D' mask' hk] using [subst_columnValid]
  exact column_valid (lowerHeight_fits _ (fits_at fit hk) (positive_at pos hk))

theorem lower_fits (mask : PTm n) (fit : Γ ⊢[PRAAx] fits D d)
    (pos : Γ ⊢[PRAAx] positiveDimensions D d) :
    Γ ⊢[PRAAx] fits (lower D mask d) d := by
  unfold fits
  ipra_enter [hk] with [fit,pos] using [subst_fits,subst_positiveDimensions,subst_lower,subst_entry,
    subst_height,subst_dimension]
  ipra_scope k sh Δ shifting [D,mask]
  exact le_congr (lower_height D' mask' hk).eqSymm (lower_dimension D' mask' hk).eqSymm
    (lowerHeight_fits _ (fits_at fit hk) (positive_at pos hk))

theorem lower_branches (mask : PTm n) (pos : Γ ⊢[PRAAx] positiveDimensions D d) :
    Γ ⊢[PRAAx] branches (lower D mask d) D d := by
  unfold branches
  ipra_enter [hk] with [pos] using [subst_positiveDimensions,subst_lower,subst_entry,subst_branchColumn]
  ipra_scope k sh Δ shifting [D,mask]
  have e := (lower_height D' mask' hk).eqSymm
  have h := lowerHeight_bounds (Γ := Δ) (height (entry D' k)) (dimension (entry D' k)) (entry mask' k)
  have room := Common.pred_lt (Common.pos_of_one_le (positive_at pos hk))
  exact .andI (le_congr e (.eqRefl _) h.andE₁)
    (.andI (le_congr (.eqRefl _) (congrSucc e) h.andE₂)
      (lt_congr (lower_dimension D' mask' hk).eqSymm (.eqRefl _) room))

theorem lower_gram (mask : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (fit : Γ ⊢[PRAAx] fits D d) (pos : Γ ⊢[PRAAx] positiveDimensions D d) :
    let A := lower D mask d
    Γ ⊢[PRAAx] gram (embedding A D d) (retainedFillingCount D d) (retainedFillingCount A d) ≐
      matId (retainedFillingCount A d) :=
  embedding_gram (lower_valid mask fit pos) hd (lower_branches mask pos)

#print axioms subst_positiveDimensions
#print axioms positive_at
#print axioms positive_diagram
#print axioms subst_lowerHeight
#print axioms lowerHeight_keep
#print axioms lowerHeight_drop
#print axioms lowerHeight_full
#print axioms lowerHeight_cases
#print axioms lowerHeight_bounds
#print axioms lowerHeight_fits
#print axioms subst_lower
#print axioms lower_at
#print axioms lower_dimension
#print axioms lower_height
#print axioms lower_valid
#print axioms lower_fits
#print axioms lower_branches
#print axioms lower_gram

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
