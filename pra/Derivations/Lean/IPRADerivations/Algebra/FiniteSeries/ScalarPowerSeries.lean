import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.Algebra.FiniteSeries.Convolution
import IPRADerivations.Foundations.SequenceEntries

/-! # Tables with coefficients aᵢ Xⁱ

Compute each scalar by a program before scaling the corresponding
power of X. In a modular algebra the scalar programs need agree
only modulo q on the indices used. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarPowerBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  coeffScale (fstT a) (sndT a) (inst2 f (var 0) (sndT c))
    (coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (var 0))

def scalarPowerSeries (f : PTm 2) (q F R S X N z : PTm n) :=
  sequence (scalarPowerBody f) N (productData q F R S X z)
omit [Coefficients] in
ipra_subst scalarPowerSeries [subst_sequence,subst_productData]

theorem scalar_power_at (f : PTm 2) (q F R S X N z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (scalarPowerSeries f q F R S X N z) i ≐
      coeffScale q F (inst2 f i z) (coeffPower q F R S X i) := by
  refine (sequence_decode (scalarPowerBody f) hi).eqTrans ?_
  ipra_eval [scalarPowerBody,productData,subst_coeffScale,subst_coeffPower,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT X z)
  ipra_rw [congrInst2 f (.eqRefl i) data.sndE] using [subst_coeffScale]

theorem scalar_power_series_congr [ModularCoefficients] (f g : PTm 2) (q F R S X N z w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift z)) (Syn.shift q) ≐
      rem (inst2 g (var 0) (Syn.shift w)) (Syn.shift q))) :
    Γ ⊢[PRAAx] scalarPowerSeries f q F R S X N z ≐ scalarPowerSeries g q F R S X N w := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_scalarPowerSeries]
  refine (scalar_power_at _ _ _ _ _ _ _ _ _ hi).eqTrans
    (Prf.eqTrans ?_ (scalar_power_at _ _ _ _ _ _ _ _ _ hi).eqSymm)
  exact coeff_scale_residue _ _ _ _ _ hq (rows.allOpen.wk.impE hi)

#print axioms scalar_power_at
#print axioms scalar_power_series_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
