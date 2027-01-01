import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerCurve
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRelabel
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSelectedRange
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelValues

/-! # Evaluating a relabelled flag on a power curve

On the original diagram assign the power indexed by the image of
each variable. This gives exactly the sample on the new diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianKroneckerPowers (relabelValues subst_relabelValues relabelValues_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadMatrixTrace (same)
open TerminalFillingDiagramRows (same_shape_at)
open TerminalFillingProductAction (dimension subst_dimension sameColumnShape subst_sameColumnShape
  fillingValid retainedFillingCount)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector power_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M N d ρ k i j : PTm n}

theorem label_power_at (t z : PTm n) (hs : Γ ⊢[PRAAx] sameColumnShape D E d)
    (l : Γ ⊢[PRAAx] labelMap ρ D E d)
    (x : Γ ⊢[PRAAx] labelBounds D d M) (y : Γ ⊢[PRAAx] labelBounds E d N)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (entry (matrices D (powerVector t z M) d) k) i j ≐
      cell (entry (matrices E (relabelValues ρ t z N) d) k) i j := by
  have m := (same_shape_at _ _ _ _ hs hk).andE₁
  have a := lt_congr (.eqRefl _) m hi
  have b := lt_congr (.eqRefl _) m hj
  refine ipra_chain [label_at _ _ _ _ _ _ hk hi hj,
    power_vector_at t z M _ (labelBounds_at x hk hi hj),?_,
    ← relabelValues_at ρ t z (labelBounds_at y hk a b),← label_at _ _ _ _ _ _ hk a b]
  ipra_rw [labelMap_at l hk hi hj] using [subst_power,pw,subst_ap2]

theorem label_samples (t z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hs : Γ ⊢[PRAAx] sameColumnShape D E d) (hc : Γ ⊢[PRAAx] columns D d ≐ columns E d)
    (l : Γ ⊢[PRAAx] labelMap ρ D E d)
    (x : Γ ⊢[PRAAx] labelBounds D d M) (y : Γ ⊢[PRAAx] labelBounds E d N) :
    Γ ⊢[PRAAx] same (samples D (powerVector t z M) d)
      (samples E (relabelValues ρ t z N) d) (retainedFillingCount D d) one := by
  refine shape_vector hd hs hc ?_
  unfold sameValues scalarCellsEqual scalarRowEqual
  ipra_enter [hk,hi,hj] with [hs,l,x,y] using [subst_sameColumnShape,subst_labelMap,subst_labelBounds,
    subst_matrices,subst_powerVector,subst_relabelValues,subst_dimension,subst_entry,subst_cell,
    subst_valueEqual]
  exact equal_values_of_recode_equal _ _ (recode_congr (label_power_at _ _ hs l x y hk hi hj))

#print axioms label_power_at
#print axioms label_samples

end LeanProofs.IPRA.Analysis.GaussianFillingAction
