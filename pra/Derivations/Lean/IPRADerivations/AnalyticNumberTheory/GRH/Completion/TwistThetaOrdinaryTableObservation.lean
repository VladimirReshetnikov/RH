import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTableMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalTwistOrdinal
import IPRADerivations.Core.BinderTactics

/-! At modulus one the original tested table reads the primitive
Legendre value with unit correction. Transfer the finite observation
at the exact stage and radius used by the local net test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryTableObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderPrincipalTwistOrdinal (ordinary_twist_index)
open PrimeRemainderTwistOrdinal (table)
open RetainedTaylorEvaluationName (scheduled scheduled_at subst_scheduled later_observation
  nameF data sample_at name_canonical source)
open TwistChoiceCount (gammaExponent)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaTableMargin (tableErrorDen literal_table_margin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact finite tested table is within one dyadic unit of the
literal Legendre Taylor observation. -/
theorem ordinary_table_error (d o J ks r z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (query : Γ ⊢[PRAAx] source d (indexOfRaw d (legendreRaw d)) J z)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ ks)) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 nameF r (data d (indexOfRaw d (legendreRaw d)) J z))
      (evaluate (FarRightSums.ownTable (one*d) (entry (table one d) o) J ks) z) one (unit r) := by
  let b := indexOfRaw d (legendreRaw d)
  let e := entry (table one d) o
  have ordinal := ordinary_twist_index d o hp hodd ho
  have chart : Γ ⊢[PRAAx] scheduled (one*d) e J (succ ks) z ≐ scheduled d b J (succ ks) z := by
    ipra_congr (scheduled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [one_mul d, ordinal, .eqRefl J, .eqRefl (succ ks), .eqRefl z] using [subst_scheduled]
  have read := (scheduled_at (Γ := Γ) (one*d) e J (succ ks) z).eqSymm.eqTrans chart
  have near := distance_congr read.eqSymm (sample_at r d b J z).eqSymm (.eqRefl _) (.eqRefl _)
    (later_observation r (succ ks) d b J z query stage)
  exact distance_symmetric _ _ _ _ (unit_positive r) near

def primitiveObservation (d J W h z : PTm n) : PTm n :=
  ap2 nameF (binaryLength (tableErrorDen one W h)) (data d (indexOfRaw d (legendreRaw d)) J z)

/-- The ordinary local detector margin now needs only the primitive
gamma and mollifier estimates at the exact displayed observation. -/
theorem ordinary_row_margin (d o J ks W h z g m : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (query : Γ ⊢[PRAAx] source d (indexOfRaw d (legendreRaw d)) J z)
    (stage : Γ ⊢[PRAAx] le
      (RetainedTaylorEvaluationName.clock (binaryLength (tableErrorDen one W h))) (succ ks))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((one*W)*(one*W)))
    (gamma : Γ ⊢[PRAAx] lower g one (pw two (gammaExponent h)))
    (mollifier : Γ ⊢[PRAAx] bounded m ((one*W)*(one*W)+num 3) one)
    (product : Γ ⊢[PRAAx] distanceBounded (qmul g (qmul (primitiveObservation d J W h z) m))
      (qmul g g) (num 25) ((one*W)*(one*W))) :
    Γ ⊢[PRAAx] lower
      (evaluate (FarRightSums.ownTable (one*d) (entry (table one d) o) J ks) z)
      (num 4) (marginAtWidth one W h) := by
  let D := tableErrorDen one W h
  let r := binaryLength D
  let b := indexOfRaw d (legendreRaw d)
  let L := ap2 nameF r (data d b J z)
  let T := evaluate (FarRightSums.ownTable (one*d) (entry (table one d) o) J ks) z
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos using [D, tableErrorDen]
  have clock := (binary_length_correct (Γ := Γ) D).andE₁
  have fit : Γ ⊢[PRAAx] le (one*D) (one*unit r) := mul_le_mul_left one clock
  have near : Γ ⊢[PRAAx] distanceBounded L T one D :=
    distance_radius_mono _ _ _ _ one D (unit_positive r) hD fit
      (ordinary_table_error d o J ks r z hp hodd ho query stage)
  have factorDen := unit_positive (Γ := Γ) (two*one)
  have factor : Γ ⊢[PRAAx] lower (qone : PTm n) one (pw two (two*one)) :=
    LargeValueStep.lower_weaken qone one (unit (two*one)) (one+one) two
      factorDen Common.one_le_two (by ipra_le 2*sl factorDen) LargeValueStep.one_lower
  have tableError := distance_congr (GaussianReciprocalHorner.qmul_one_right L
    (name_canonical r d b J z)).eqSymm (.eqRefl T) (.eqRefl _) (.eqRefl _) near
  exact literal_table_margin g L m qone T one W h threshold gamma mollifier product factor tableError

#print axioms ordinary_table_error
#print axioms ordinary_row_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryTableObservation
