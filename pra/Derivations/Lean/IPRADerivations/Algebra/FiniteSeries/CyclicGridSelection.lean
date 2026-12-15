import IPRADerivations.Algebra.FiniteSeries.CyclicSelection
import IPRADerivations.Algebra.FiniteSeries.CyclicGrid
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! # Read a Fourier grid of arbitrary period by a single cyclic multiplication -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open MonicCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_grid_selection (f : PTm 2) (q F R S Z d L t m K a w y u B i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) q ≐ one) (sel : Γ ⊢[PRAAx] cyclicSelector q F R S Z m B)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (fourierGrid f q F R S Z d L t m K a w y) i ≐
      coeffScale q F (cyclicRead q m (entry (cyclicGrid f q d L t m K a w y) i) B)
        (coeffUnit q F R S) := by
  refine (jet_product_entry_normalized _ _ _ _ _ _ _ _ _ hq hF hR hi).eqSymm.eqTrans ?_
  refine cyclic_selection q F R S Z m u _ B _ hq hF hR hm hz inv sel ?_
  have root := hz.andE₁
  ipra_enter [_hh,cop] with [hq,hF,hR,hm,hL,root,hi] using
    [subst_wordLength,subst_entry,subst_cyclicGrid,subst_tripleData,subst_formData,subst_fourierTable,
     subst_copyMatrix,subst_scalarPowerSeries,subst_coeffPower,subst_coeffUnit,subst_gcd,pw]
  have unit := (PowerResidue.res_spec (b := one) hm cop).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le hm) hm).andE₂
  refine (jet_map_at _ _ _ _ _ hi).eqSymm.eqTrans ?_
  exact entry_congr (cyclic_grid_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm unit root hL)
    (.eqRefl _)

#print axioms cyclic_grid_selection

end LeanProofs.IPRA.Algebra.FiniteSeries
