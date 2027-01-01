import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnEnergyBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramMixedHadamard
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds
import IPRADerivations.Core.SpecializeTactic

/-! # Gram bounds on auxiliary columns

Only columns with r ≤ j < n need an entry bound. The other columns
may have a separate, sharper squared norm estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.GaussianColumnEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard
  (auxiliaryColumns subst_auxiliaryColumns)
open GaussianMatrixEnergy (columnRadius subst_columnRadius)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalSignedInteger (natCode subst_natCode natCode_order)

variable {k : ℕ} {Γ : List (Fm PTm k)} {w : PTm 2}
  {A m n r x L M H E i j : PTm k}

theorem auxiliary_mono (h : Γ ⊢[PRAAx] auxiliaryColumns w A m n r x L)
    (cap : Γ ⊢[PRAAx] rationalLE L M) :
    Γ ⊢[PRAAx] auxiliaryColumns w A m n r x M := by
  unfold auxiliaryColumns
  ipra_enter [hj,hr] with [h,cap] using [subst_auxiliaryColumns,subst_rationalLE]
  ipra_specialize h at (var 0) as bound with [hj,hr] using [auxiliaryColumns]
  exact transitive bound cap

def auxiliaryRadius (A m n r H : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ le (Syn.shift r) (var 0) ⟶
    columnRadius (Syn.shift A) (Syn.shift m) (var 0) (Syn.shift H) one)

ipra_subst auxiliaryRadius [Syn.shift_subst,Syn.subst_shift,subst_columnRadius]

theorem auxiliaryRadius_at (rows : Γ ⊢[PRAAx] auxiliaryRadius A m n r H)
    (hj : Γ ⊢[PRAAx] lt j n) (hr : Γ ⊢[PRAAx] le r j) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (cell A i j) H one := by
  ipra_specialize rows at j as col with [hj,hr] using [auxiliaryRadius,subst_columnRadius]
  ipra_elim col at i with [hi] using [columnRadius,subst_cell,subst_bounded]

theorem auxiliary_of_radius (rows : Γ ⊢[PRAAx] auxiliaryRadius A m n r H)
    (room : Γ ⊢[PRAAx] le (m*(H*H)) E) :
    Γ ⊢[PRAAx] auxiliaryColumns one A m n r zero (natCode E) := by
  refine auxiliary_mono ?_ (natCode_order _ _ room)
  unfold auxiliaryColumns
  ipra_enter [hj,hr] using [subst_natCode]
  refine natural _ _ _ _ ?_
  simpa only [columnRadius,Syn.shift,PTm.subst_succ,PTm.subst_zero] using
    (rows.allOpen.wk.wk.impE hj).impE hr

#print axioms auxiliary_mono
#print axioms subst_auxiliaryRadius
#print axioms auxiliaryRadius_at
#print axioms auxiliary_of_radius

end LeanProofs.IPRA.Analysis.GaussianColumnEnergy
