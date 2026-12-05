import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalOrdinate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrincipalCanonicalCostBound
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalCofinalFloor

/-! Pay both the prescribed central strip and the absolute Euler tail
at its right edge from the original principal report parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPhysicalBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (positive_product)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalOrdinateBand (width rate)
open CountedDiskPrincipalPhysicalOrdinate (stripDenominator)
open PrincipalReportCostBound (Fits raise base product sum digit dyadic)
open PrincipalCanonicalCostBound (commonBase)
open PrincipalRightUniformDerivative (valueCap)
open PrincipalPrescribedOrdinateCenter (denominator numerator)
open PrincipalTaylorPrescribedBudget (prescribedStage majorantBits)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalEulerCofinalTransfer (scale)
open PrincipalEulerHeadFloor (denominatorLinear)
open RetainedReportRadiusBudget (binary_length_ge_of_unit)
open RetainedAxisReportPrecision (size size_lower anchor_bounds)
open OneSidedReportScaleTerms (reportJT reportLT)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

private theorem rates (q J : PTm n) :
    Γ ⊢[PRAAx] le (rate q J) (num 16*q*(one+valueCap q J)) := le_of_eq_add (d := zero)
      (by dsimp only [rate]; ipra_ring)

/-- Canonical reported cutoffs pay the cofinal comparison at abscissa
one uniformly over the enlarged ordinate rectangle. -/
theorem center_payment (q y N H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    let R := rate q J
    (Γ ⊢[PRAAx] le H (J+num 8)) →
    (Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*denominator q J (H+num 4) R)
      (unit (prescribedStage q J (reportLT N)))) := by
  intro J R hh
  exact PrincipalCanonicalCostBound.principal_prescribed q y N (H+num 4) R (numerator q J R) hq
    (by ipra_le sl hh) (rates q J) (le_refl _)

private theorem strip_size (q y H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    (Γ ⊢[PRAAx] le H (J+num 8)) →
    Fits Γ (commonBase q J) (stripDenominator q J H) 460 70 := by
  intro J hh
  let U := size q J
  let V := commonBase q J
  let R := rate q J
  let F := valueCap q J
  have links := anchor_bounds q J hq
  have ha := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have uV : Γ ⊢[PRAAx] le U V := by
    dsimp only [V,commonBase,U]
    ipra_le 31*sl (zero_le (size q J))
  have aV := le_trans links.andE₁ uV
  have vpos := le_trans ha aV
  have qV : Γ ⊢[PRAAx] le q V := le_trans (le_succ_self q) (le_trans
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (succ q) ha))
    (le_trans links.andE₂ (by change _ ⊢[PRAAx] le (two*U) (num 32*U); ipra_le 30*sl (zero_le U))))
  have f := PrincipalReportCostBound.variation q J V vpos qV aV
  have s : Fits Γ V (succ F) 32 6 := le_congr (by ipra_ring : Γ ⊢[PRAAx] one+F ≐ succ F)
    (.eqRefl _) (sum vpos (digit V 1 0 (by decide)) f)
  have r := product (product (digit (Γ := Γ) V 16 4 (by decide)) (base qV)) s
  have large : Γ ⊢[PRAAx] le (H+num 4) (J+num 12) := by ipra_le sl hh
  have e := PrincipalCanonicalCostBound.principal_shift_bound q J (H+num 4) R (numerator q J R) hq large (rates q J) (le_refl _)
  exact raise vpos (by decide) (by decide)
    (sum vpos (product (product (digit V 8 3 (by decide)) e) s) r)

/-- The original mesh exponent also pays the absolute Dirichlet tail at
the very same horizontal radius. Squaring the strip bound uses at most
140 powers of the report majorant; its mesh exponent supplies 178. -/
theorem cofinal_rate_covers (q y N H : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    (Γ ⊢[PRAAx] le H (J+num 8)) →
    (Γ ⊢[PRAAx] le (stripDenominator q J H) (CountedDiskPrincipalCofinalFloor.rate q J L)) := by
  intro J L hh
  let U := size q J
  let V := commonBase q J
  let v := binaryLength U
  let g := binaryLength (num 128*L)
  let D := stripDenominator q J H
  let k := num 810+num 70*v
  have w := strip_size q y H hq hh
  have scaled : Γ ⊢[PRAAx] le V (unit (num 5+v)) :=
    le_congr (.eqRefl _) ((congrMul (pw_numeral 2 5).eqSymm (.eqRefl _)).eqTrans (pw_add two _ _).eqSymm)
      (mul_le_mul_left (num 32) (binary_length_correct U).andE₁)
  have step : Γ ⊢[PRAAx] unit (num 460)*pw (unit (num 5+v)) (num 70) ≐ unit k :=
    ((congrMul (.eqRefl _) (pw_pow two _ _)).eqTrans (pw_add two _ _).eqSymm).eqTrans
      (congrAp2 powF (by dsimp only [k]; ipra_ring) (.eqRefl _))
  have exp := le_congr (.eqRefl _) step (mul_le_mul_left (unit (num 460)) (pw_le_pw (num 70) scaled))
  have hv : Γ ⊢[PRAAx] le (num 61) v := binary_length_ge_of_unit U _ (size_lower q y)
  have pay : Γ ⊢[PRAAx] le (num 10+two*k) (num 178*v) := by dsimp only [k]; ipra_le 38*sl hv+688*sl (zero_le one)
  have hL := report_length_paid N hN
  have hg : Γ ⊢[PRAAx] le (num 10) g := binary_length_ge_of_unit _ _
    (le_congr ((by ipra_ring : Γ ⊢[PRAAx] num 128*num 8 ≐ num 1024).eqTrans (pw_numeral 2 10).eqSymm)
      (.eqRefl _) (mul_le_mul_left (num 128) hL))
  have mesh : Γ ⊢[PRAAx] le (num 178*v) (meshExponent q J L) := by
    change Γ ⊢[PRAAx] le (num 178*v) (v*(num 13+num 11*(g+num 5)))
    ipra_le 11*𝔞 v*sl hg
  have room := le_trans pay mesh
  have ten := le_trans (le_add_right _ _) room
  have quotient := Division.le_quo_of_mul_le (.eqRefl two) (le_of_add_le_add_right
    (le_congr (add_comm _ _) ((eq_add_of_le ten).eqTrans (add_comm _ _)) room))
  exact le_trans w (le_trans exp (unit_monotone quotient))

/-- The absolute Euler estimate is paid already at the moving strip's
inverse radius by monotonicity of its quadratic sampling cost. -/
theorem cofinal_payment (q y N H : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    (Γ ⊢[PRAAx] le H (J+num 8)) →
    (Γ ⊢[PRAAx] le (scale (stripDenominator q J H)) (unit (meshExponent q J L))) := by
  intro J L hh
  have lo := cofinal_rate_covers q y N H hq hN hh
  have sq := Common.mul_le_mul lo lo
  refine le_trans ?_ (CountedDiskPrincipalCofinalFloor.rate_paid q J L hq)
  unfold scale denominatorLinear GaussianDyadicPrefixBounds.capLinear
  ipra_le 256*sl lo+512*sl sq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPhysicalBudget
