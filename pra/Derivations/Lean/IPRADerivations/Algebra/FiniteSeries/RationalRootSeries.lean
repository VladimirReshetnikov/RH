import IPRADerivations.Algebra.FiniteSeries.RootPowerBlocks
import IPRADerivations.Algebra.FiniteSeries.ScalarPowerSeries
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarClearing

/-! # Rational series evaluated at a scaled root

An entry in degree d is the residue of p^d times the rational input,
multiplied by X^d. If X^D = pU, each complete block of D powers
transfers one additional p to the scalar before reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalarResidue subst_scalarResidue scalar_shift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledRationalBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let k := sndT (fstT (var 1))
  let y := entry (sndT (var 1)) (var 0)
  scalarResidue p k (multiply (natCode (pw p (var 0))) y)

variable [Coefficients]

def scaledRationalAt (p k F R S X m y : PTm n) :=
  let q := pw p k
  let r := scalarResidue p k (multiply (natCode (pw p m)) y)
  coeffScale q F r (coeffPower q F R S X m)
omit [Coefficients] in
ipra_subst scaledRationalAt [pw,subst_scalarResidue,subst_multiply,subst_natCode,subst_coeffScale,
  subst_coeffPower]

def scaledRationalSeries (p k F R S X d Y : PTm n) :=
  scalarPowerSeries scaledRationalBody (pw p k) F R S X (succ d) (pairT (pairT p k) Y)
omit [Coefficients] in
ipra_subst scaledRationalSeries [subst_scalarPowerSeries,pw]

theorem scaled_rational_at (p k F R S X d Y m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (scaledRationalSeries p k F R S X d Y) m ≐
      scaledRationalAt p k F R S X m (entry Y m) := by
  refine (scalar_power_at scaledRationalBody _ _ _ _ _ _ _ _ (Common.lt_succ_of_le hm)).eqTrans ?_
  have e : Γ ⊢[PRAAx] inst2 scaledRationalBody m (pairT (pairT p k) Y) ≐
      scalarResidue p k (multiply (natCode (pw p m)) (entry Y m)) := by
    ipra_eval [scaledRationalBody,subst_scalarResidue,subst_multiply,subst_natCode,pw,subst_entry]
  ipra_rw [e] using [subst_coeffScale]

def blockCoefficient (p k F R S X U d t r y : PTm n) :=
  let q := pw p k
  let c := scalarResidue p k (multiply (natCode (pw p (d+t))) y)
  coeffScale q F c (parameterPart q F R S X U t r)

theorem scaled_rational_split [ModularCoefficients] (p k F R S D X U d t r y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (split : Γ ⊢[PRAAx] d ≐ D*t+r)
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p d)) y)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+t))) y) ⋏
      scaledRationalAt p k F R S X d y ≐ blockCoefficient p k F R S X U d t r y := by
  have pos := le_trans Common.one_le_two hq
  have c := scalar_shift p k d (d+t) t y hp (add_comm d t) hi
  refine .andI c.andE₁ ?_
  refine (scalar_right_congr _ _ _ (coeff_power_split _ _ _ _ _ _ _ _ _ _ _ hq hF hR split root)).eqTrans ?_
  exact (scale_mul _ _ _ _ _ pos).eqTrans (coeff_scale_residue _ _ _ _ _ pos c.andE₂)

#print axioms scaled_rational_at
#print axioms scaled_rational_split

end LeanProofs.IPRA.Algebra.FiniteSeries
