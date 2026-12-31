import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCap
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergyDistance

/-! # Approximating the Gram matrix of the retained filling operator

A bound on the original total energies controls both the rotated Gram
entries and their diagonal approximations. Thus the numerator of the
entrywise error bound is independent of the precision. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entryDistances subst_entryBounds
  subst_entryDistances)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianJacobi (gram_bounded representative_total_le)
open GaussianMatrixEnergy (total subst_total)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianScalarListedDiagonal (diagonal subst_diagonal)
open MetricTactics (bounded_qzero)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalSignedInteger (natCode subst_natCode)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D A d Q T m r N J i j : PTm n}

theorem totalCap_representatives (hq : Γ ⊢[PRAAx] le one Q) (cap : Γ ⊢[PRAAx] totalCap D A d J) :
    Γ ⊢[PRAAx] totalCap D (representatives D A d Q) d J := by
  unfold totalCap
  ipra_enter [hk] with [hq,cap] using [subst_totalCap,subst_representatives]
  ipra_scope k sh Δ shifting [D,A,Q]
  ipra_rw [representatives_at D' A' Q' hk] using [subst_rationalLE,subst_total]
  exact representative_total_le hq (totalCap_at cap hk)

theorem energy_bounded (hr : Γ ⊢[PRAAx] le r N)
    (h : Γ ⊢[PRAAx] rationalLE (total T m r) (natCode J))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] bounded (cell (diagonal (energyList T m r N) r) i j) J one := by
  ipra_cases eq_or_ne i j as [e,ne] with [hr,h,hi,hj]
  · ipra_rw [e.eqSymm,energy_diagonal_at T m hr hi] using [subst_bounded,subst_cell]
    exact gram_bounded h hi hi
  · ipra_rw [energy_off_diagonal T m N hi hj ne] using [subst_bounded]
    exact bounded_radius_mono_same (le_refl _) (zero_le _) bounded_qzero

theorem entriesBounded_grams (cap : Γ ⊢[PRAAx] totalCap D A d J) :
    Γ ⊢[PRAAx] entriesBounded D (grams D A d) d J := by
  unfold entriesBounded
  ipra_enter [hk] with [cap] using [subst_totalCap,subst_grams]
  ipra_scope k sh Δ shifting [D,A]
  ipra_rw [grams_at D' A' hk] using [subst_entryBounds]
  have h := totalCap_at cap hk
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [h] using [subst_rationalLE,subst_total,subst_natCode,subst_dimension,
    subst_entry,subst_gram,subst_cell]
  exact gram_bounded h hi hj

theorem entriesBounded_energies (hn : Γ ⊢[PRAAx] dimensions D d N)
    (cap : Γ ⊢[PRAAx] totalCap D A d J) :
    Γ ⊢[PRAAx] entriesBounded D (diagonals D (energyLists D A d N) d) d J := by
  unfold entriesBounded
  ipra_enter [hk] with [hn,cap] using [subst_totalCap,subst_dimensions,subst_diagonals,subst_energyLists]
  ipra_scope k sh Δ shifting [D,A,d,N]
  ipra_rw [diagonals_at D' (energyLists D' A' d' N') hk,energyLists_at D' A' N' hk]
    using [subst_entryBounds,subst_diagonal]
  have h := totalCap_at cap hk
  have hr := dimension_le hn hk
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hr,h] using [subst_rationalLE,subst_total,subst_natCode,subst_dimension,
    subst_entry,subst_diagonal,subst_energyList,subst_cell]
  exact energy_bounded hr h hi hj

theorem operator_gram_approximation (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hj : Γ ⊢[PRAAx] le one J)
    (hq : Γ ⊢[PRAAx] le one Q) (cap : Γ ⊢[PRAAx] totalCap D A d J) :
    let b := retainedFillingCount D d
    let U := representatives D A d Q
    Γ ⊢[PRAAx] entryDistances (gram (operator D U d) b b)
      (operator D (diagonals D (energyLists D U d N) d) d) b (variation N J d two) Q := by
  have h := totalCap_representatives hq cap
  have e := operator_entry_distances hd hn hj hq (entriesBounded_grams h)
    (entriesBounded_energies hn h) (representatives_close A hq hn)
  ipra_rw [operator_gram (representatives D A d Q) hd] at e using [subst_entryDistances]
  exact e

#print axioms totalCap_representatives
#print axioms energy_bounded
#print axioms entriesBounded_grams
#print axioms entriesBounded_energies
#print axioms operator_gram_approximation

end LeanProofs.IPRA.Analysis.GaussianFillingAction
