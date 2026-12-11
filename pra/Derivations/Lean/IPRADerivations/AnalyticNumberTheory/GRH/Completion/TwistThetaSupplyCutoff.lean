import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthAnnulus
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! A finite Euler supply can be proved at its own cutoff and then
transferred to the upper boundary of the detector annuli. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSupplyCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum)
open RationalNonnegativeFiniteSums (sum_nonnegative)
open RationalReciprocalPowerTail (add_zero_right)
open TwistChoiceSelection (candidateBody)
open TwistThetaExcludedMass (reciprocalBody row_fraction)
open TwistThetaExcludedMassDyadic (cutoff)
open TwistThetaReciprocalChoice (reciprocalMass)
open TwistThetaWidthAnnulus (primeCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reciprocal_row (marks : PTm 2) (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] nonnegative (inst2 (reciprocalBody marks) i x) := by
  exact rationalLE_congr (.eqRefl _) (row_fraction marks i x hi).eqSymm
    (fraction_order zero one (inst2 marks i x) i (le_refl one) hi
      (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)))

/-- Extending the inclusive cutoff only adds nonnegative reciprocal
terms at positive addresses. -/
theorem reciprocal_mass_mono (marks : PTm 2) (D E x : PTm n) (hDE : Γ ⊢[PRAAx] le D E) :
    Γ ⊢[PRAAx] rationalLE (reciprocalMass marks D x) (reciprocalMass marks E x) := by
  let f := reciprocalBody marks
  let L := succ D
  let U := succ E
  let M := monus U L
  let r := sum (offB f) M (pairT L x)
  have boundary := eq_add_of_le (Order.succ_le_succ hDE)
  have read : Γ ⊢[PRAAx] reciprocalMass marks E x ≐ add (reciprocalMass marks D x) r :=
    (RationalSumSegments.sum_congr f boundary (.eqRefl x)).eqTrans (RationalSumSegments.split f L M x)
  have positive : Γ ⊢[PRAAx] nonnegative r := by
    apply sum_nonnegative
    unfold nonnegativeRows
    ipra_enter [_hi] using [L, subst_pairT]
    let L' := Syn.shift L
    let i : PTm (n+1) := var 0
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] le one (L'+i) :=
      le_trans (Common.one_le_succ (Syn.shift D)) (le_add_right L' i)
    exact rationalLE_congr (.eqRefl _) (inst2_offB_pair f i L' (Syn.shift x)).eqSymm
      (reciprocal_row marks (L'+i) (Syn.shift x) h)
  let head := reciprocalMass marks D x
  exact rationalLE_congr (add_zero_right head (RationalFiniteSum.sum_well_formed _ _ _)) read.eqSymm
    (add_monotone head head (fraction zero one) r (reflexive head) positive)

/-- A detector that runs through H geometric annuli covers every Euler
cutoff below (2^H). -/
theorem power_le_cutoff (q k W H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (pw two H) (cutoff (primeCutoff q k W) (two*k) H) := by
  let B := primeCutoff q k W
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hq, hW] using [B, primeCutoff]
  have he := Common.one_le_mul two k Common.one_le_two hk
  have exponent : Γ ⊢[PRAAx] le H (two*k*H) :=
    le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H he)
  have extend : Γ ⊢[PRAAx] le (pw two (two*k*H)) (B*pw two (two*k*H)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hB)
  exact le_trans (pw_le_pw_exp Common.one_le_two exponent) extend

/-- The strict Euler reciprocal supply conclusion is preserved at the
matching detector cutoff. The fixed candidate class and cap are reused. -/
theorem supply_at_detector_cutoff (q k W H Z x cap : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) (hW : Γ ⊢[PRAAx] le one W)
    (hZ : Γ ⊢[PRAAx] le Z (pw two H))
    (supply : Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody Z x) cap)) :
    Γ ⊢[PRAAx] neg (rationalLE
      (reciprocalMass candidateBody (cutoff (primeCutoff q k W) (two*k) H) x) cap) := by
  have inclusion := reciprocal_mass_mono candidateBody Z (cutoff (primeCutoff q k W) (two*k) H) x
    (le_trans hZ (power_le_cutoff q k W H hq hk hW))
  ipra_enter [tooSmall] with [supply, inclusion]
  exact supply.impE (transitive inclusion tooSmall)

#print axioms reciprocal_mass_mono
#print axioms supply_at_detector_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSupplyCutoff
