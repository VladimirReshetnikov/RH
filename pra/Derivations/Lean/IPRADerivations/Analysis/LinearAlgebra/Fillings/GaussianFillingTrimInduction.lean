import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRotationDenominator
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimCommon
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimRoom

/-! # Restoring the common rows of a branching seed

Start with a denominator at depth p. The induction counts the restored
rows, so after i steps the diagrams have depth p − i. The multiplier
is fixed throughout the induction. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction
open SpreadMassFibers (covers subst_covers)
open TerminalFillingProductAction (fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D C F d M y a p j i : PTm n} {g : PTm 2}

theorem restore_row (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches D C d) (r : Γ ⊢[PRAAx] room D C d)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p) (slack : Γ ⊢[PRAAx] spareRow D d)
    (drop : Γ ⊢[PRAAx] shortDrop D C d p) (hj : Γ ⊢[PRAAx] lt j p)
    (h : Γ ⊢[PRAAx] clearsSeed g (trim D d (succ j)) (trim C d (succ j))
      (trim F M (succ j)) d M y a) :
    Γ ⊢[PRAAx] clearsSeed g (trim D d j) (trim C d j) (trim F M j) d M y a := by
  have fit := spare_fits slack
  have pair := trim_step hj cap slack
  have next := dimensions_mono hj cap
  have now := dimensions_mono (le_of_lt hj) cap
  exact transfer_denominator (trim_valid _ hd fit) (trim_valid _ hd fit) pair.andE₁ pair.andE₂
    (trim_branches _ b next) (trim_room _ r next) (trim_branches _ b now) (trim_room _ r now)
    (trim_common drop hj) (trim_initial _ init) (trim_initial _ init) c
    (trim_assigned _ c u) (trim_assigned _ c u) h

private theorem restore_prefix (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches D C d) (r : Γ ⊢[PRAAx] room D C d)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p) (slack : Γ ⊢[PRAAx] spareRow D d)
    (drop : Γ ⊢[PRAAx] shortDrop D C d p)
    (h : Γ ⊢[PRAAx] clearsSeed g (trim D d p) (trim C d p) (trim F M p) d M y a)
    (bound : Γ ⊢[PRAAx] le i p) :
    Γ ⊢[PRAAx] clearsSeed g (trim D d (monus p i)) (trim C d (monus p i))
      (trim F M (monus p i)) d M y a := by
  ipra_binduct_upto i using [subst_clearsSeed,subst_trim]
  · ipra_rw [monus_zero] using [subst_clearsSeed,subst_trim]
    exact h
  · ipra_step [ih,hi] with [bound,hd,b,r,init,c,u,cap,slack,drop] using
      [subst_clearsSeed,subst_trim,subst_fillingValid,subst_branches,subst_room,subst_columns,
       subst_initialFilling,subst_covers,subst_assignedDimensions,subst_dimensionsAtLeast,
       subst_spareRow,subst_shortDrop]
    have lt := lt_of_lt_of_le hi bound
    ipra_rw [Common.monus_succ_of_lt lt] at ih using [subst_clearsSeed,subst_trim]
    exact restore_row hd b r init c u cap slack drop (Common.monus_succ_lt _ _ lt) ih

theorem restore_rows (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches D C d) (r : Γ ⊢[PRAAx] room D C d)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p) (slack : Γ ⊢[PRAAx] spareRow D d)
    (drop : Γ ⊢[PRAAx] shortDrop D C d p)
    (h : Γ ⊢[PRAAx] clearsSeed g (trim D d p) (trim C d p) (trim F M p) d M y a) :
    Γ ⊢[PRAAx] clearsSeed g D C F d M y a := by
  have full := restore_prefix hd b r init c u cap slack drop h (le_refl p)
  ipra_rw [monus_self,trim_zero D d,trim_zero C d,trim_zero F M] at full using
    [subst_clearsSeed,subst_trim]
  exact full

#print axioms restore_row
#print axioms restore_rows

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
