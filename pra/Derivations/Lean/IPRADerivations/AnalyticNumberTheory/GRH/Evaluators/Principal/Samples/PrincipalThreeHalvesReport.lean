import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.ThreeHalvesEulerCutoff

/-! Every principal mesh query with real part at least 3/2 clears its
original raw report threshold. The Euler reciprocal is read on the exact
stored prefix length and clocks, and the pole correction is paid at that
same stage. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalThreeHalvesReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator precision)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell suffixPrecision majorantBits majorant_caps)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open GaussianRootSchedule (binaryLength)
open PrincipalTaylorOuterRows (samplingClock)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalLowerBounds (lower)
open PrincipalDyadicPoleCorrection (scheduledHead)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterRealWeightAgreement (rawClock comparisonBit)
open ThreeHalvesEulerCutoff (X cutoff_value covers_rectangle principal_precision root_budget tail_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mesh_bits (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 526) (meshExponent q J L) := by
  let y := binaryLength (num 128*L)
  have v : Γ ⊢[PRAAx] le (num 68) (num 13+num 11*(y+num 5)) := by ipra_le 11*sl (zero_le y)
  have b := (majorant_caps q J hq).andE₁
  exact le_trans (le_of_eq_add (d := num 698) (by ipra_ring))
    (AnalyticNumberTheory.PhiLower.le_mul_mono b v)

private theorem sampling_bits (q J k B P b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le P (samplingClock q J k B P b) := by
  let m := meshPrecisionAtRadius P B (anchor J)
  let o := observationClockAtRadius P B (anchor J) (termCountFor q J k)
  have h₁ : Γ ⊢[PRAAx] le P m := le_add_right _ _
  have h₂ : Γ ⊢[PRAAx] le m o := le_add_right _ _
  have h₃ : Γ ⊢[PRAAx] le o (o*b) := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left o hb)
  have h₄ : Γ ⊢[PRAAx] le (comparisonBit o b) (rawClock o b) := le_add_right _ _
  exact le_trans h₁ (le_trans h₂ (le_trans h₃ (le_trans (le_succ_self _) h₄)))

theorem head_lower (q J L a b tp tn : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le (num 3*b) (two*a)) :
    Γ ⊢[PRAAx] lower (scheduledHead q J L a b tp tn) one (num 1024) := by
  let E := meshExponent q J L
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let t := activeShell q J s k
  let N := shortCutoff q t
  let P := inputPrecision s N
  let B := binaryLength q+two*t
  let K := samplingClock q J k B P b
  have E526 := mesh_bits q J L hq
  have sc : Γ ⊢[PRAAx] le E s := le_trans (le_succ_self E)
    (le_trans (le_add_right _ _) (le_add_right _ _))
  have pc : Γ ⊢[PRAAx] le (num 526) P := le_trans E526 (le_trans sc (le_add_right _ _))
  have p7 : Γ ⊢[PRAAx] le (num 7) P := le_trans (le_of_eq_add (d := num 519) (by ipra_ring)) pc
  have K268 : Γ ⊢[PRAAx] le (num 268) K :=
    le_trans (le_of_eq_add (d := num 258) (by ipra_ring)) (le_trans pc (sampling_bits q J k B P b hb))
  have cover : Γ ⊢[PRAAx] le (num 526) (suffixPrecision q J s k) := le_trans E526 (le_trans sc (le_add_right _ _))
  have large : Γ ⊢[PRAAx] le (num 256) (two*t) := by
    change Γ ⊢[PRAAx] le (num 256) (two*(num 5*suffixPrecision q J s k))
    have cover256 : Γ ⊢[PRAAx] le (num 256) (suffixPrecision q J s k) :=
      le_trans (le_of_eq_add (d := num 270) (by ipra_ring)) cover
    ipra_le sl cover256+9*sl (zero_le (suffixPrecision q J s k))
  have stage : Γ ⊢[PRAAx] le ThreeHalvesEulerCutoff.X N := le_trans (le_congr cutoff_value.eqSymm (.eqRefl _) (unit_monotone large))
    (le_congr (one_mul (unit (two*t))) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq))
  exact PrincipalEulerRawHeadTransfer.three_halves N q K P a b tp tn b (num 128) hq hb hb half p7 tail_budget
    (le_trans principal_precision pc) covers_rectangle stage (le_trans root_budget (unit_monotone K268))

/-- The exact scheduled raw report floor, unconditionally throughout Re(s)≥3/2. -/
theorem scheduled_floor (q J L a b tp tn : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le (num 3*b) (two*a)) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) := by
  have e : Γ ⊢[PRAAx] le (num 13) (meshExponent q J L) :=
    le_trans (le_of_eq_add (d := num 513) (by ipra_ring)) (mesh_bits q J L hq)
  have v : Γ ⊢[PRAAx] unit (num 13) ≐ (num 8*num 1024 : PTm n) :=
    (pw_numeral 2 13).eqTrans (by ipra_ring)
  exact PrincipalDyadicPoleCorrection.scheduled_floor q J L a b tp tn (num 1024) hq hb half
    (Common.one_le_succ _) (le_congr v (.eqRefl _) (unit_monotone e)) (head_lower q J L a b tp tn hq hb half)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalThreeHalvesReport
