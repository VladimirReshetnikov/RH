import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterHalfTurnReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaClassReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussQuadraticFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPrimitiveData
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.TwistPrimeResidues

/-! The finite native twist at minus one converges to the sign of the
original theta parity bit. The same raw exponent digit determines the
historical theta mode and the certified half-turn observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeParitySign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (minus_one_law rb_of_sign_one)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelCharacterSamples renaming sample → observedCharacter, subst_sample → subst_observedCharacter
open ChangedLevelExponentPacketValidity (sourceDigit_read)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterHalfTurnReadback (halfTurnClock half_turn_near_negative_one)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (minusOne subst_minusOne negative_as_minusOne)
open GaussianRationalMetric (distanceBounded qnegative_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qone qmul_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count block rawAt)
open MetricTactics (distance_refl)
open NonprincipalExponentCoefficient (valueRow subst_valueRow)
open RawExponentTableProgram (rawDigit totientT)
open RetainedCharacterColumn (sample_at_identity_residue)
open RetainedCharacterColumnSeparation (sample_unit_root)
open RetainedCharacterUnitExponent (exponent exponent_residue exponent_one exponent_lt)
open RetainedPrimitivePacket (conductor primitiveOrdinal)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaClassReflection (minus_one_add minus_one_unit minus_one_remainder_factor
  retained_minus_one_exponent native_parity_digit)
open TwistThetaGaussQuadraticFrequency (signed_negative_one)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)
open TwistThetaResidueClasses (nativeTwist)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistPrimeResidues (half_at_class half_odd_at_class)
open JacobiCharacter (prime_parts congr_argument)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original bit is one when the untwisted value at minus one is one. -/
def parityBit (q o : PTm n) : PTm n :=
  eqb (rawDigit (rawAt q o) (totientT q) (monus q one)) one

theorem selected_parity (Q target : PTm n) :
    parityBit (conductor Q target) (primitiveOrdinal Q target) = thetaParity Q target := rfl

/-- The Gaussian sign of the mode, positive for the even mode and
negative for the odd mode. -/
def paritySign (j : PTm n) : PTm n := sel j minusOne qone
ipra_subst paritySign [subst_minusOne, GaussianRationalSyntheticDivision.subst_qone]

private theorem observed_residue (q o c a b : PTm n)
    (same : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] observedCharacter q o c a ≐ observedCharacter q o c b := by
  let T := entry (block q) o
  change Γ ⊢[PRAAx] valueRow (sndT T) (fstT T) c (rem a q) ≐ valueRow (sndT T) (fstT T) c (rem b q)
  ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl _, .eqRefl _, .eqRefl _, same] using [subst_valueRow]

private theorem observed_minus_one_root (q o c : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let a := monus q one
    Γ ⊢[PRAAx] observedCharacter q o c a ≐ rootSample c (totientT q) (exponent q o a) := by
  intro a
  let H := totientT q
  have he := Common.one_le_of_pos (phi_pos hq)
  ipra_rcases lt_or_eq_of_le (Common.one_le_of_pos hq) as large | small with [hq, ho, he]
  · have read := sample_unit_root q o c a large (minus_one_unit q hq) ho
    have digit := sourceDigit_read q o (rem a q) ho (rem_lt' hq a)
    unfold exponent RetainedCharacterUnitExponent.digit
    refine read.eqTrans ?_
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl c, .eqRefl (totientT q), congrMonus digit (.eqRefl one)] using [subst_rootSample]
  · let Δ := (one ≐ q) :: Γ
    have modOne : Δ ⊢[PRAAx] rem a q ≐ zero := (congrAp2 remF (.eqRefl a) small.eqSymm).eqTrans (rem_one a)
    have modId := (congrAp2 remF (.eqRefl one) small.eqSymm).eqTrans (rem_one one)
    have residues := modOne.eqTrans modId.eqSymm
    have e := (exponent_residue q o a one residues).eqTrans (exponent_one q o ho)
    have root : Δ ⊢[PRAAx] rootSample c H (exponent q o a) ≐ rootSample c H zero := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl c, .eqRefl H, e] using [subst_rootSample]
    exact (sample_at_identity_residue q o c a hq ho residues).eqTrans
      ((root.eqTrans (root_at_zero c H he)).eqSymm)

/-- The twist prime class gives a literal rational negative sign at minus one. -/
theorem quadratic_minus_one (d : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] primeCharacter d (monus d one) ≐ minusOne := by
  have dpos := Common.pos_of_two_le hd.andE₁
  have aPred : Γ ⊢[PRAAx] monus d one ≐ pred d := by
    have expand := minus_one_add d dpos
    exact add_right_cancel (expand.eqTrans (dpos.eqTrans (show Γ ⊢[PRAAx] succ (pred d) ≐ pred d+one by ipra_ring)))
  have root := rb_of_sign_one ((minus_one_law hd (half_at_class d hr).andE₂).eqTrans (half_odd_at_class d hr))
  have unit : Γ ⊢[PRAAx] eqb (gcd (pred d) d) one ≐ one :=
    eqb_of_eq ((LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd aPred.eqSymm (.eqRefl d)).eqTrans
      (minus_one_unit d dpos))
  have parts := prime_parts d (pred d) hd
  rw [inst2_quadP, inst2_quadM] at parts
  have hp : Γ ⊢[PRAAx] JacobiCharacter.positive d (pred d) ≐ zero := parts.andE₁.eqTrans (mul_eq_zero_of_right root)
  have hm : Γ ⊢[PRAAx] JacobiCharacter.negative d (pred d) ≐ one := by
    ipra_rw [parts.andE₂, unit, root, monus_zero one]
    ipra_ring
  have a := congr_argument dpos (congrAp2 remF aPred (.eqRefl d))
  unfold primeCharacter
  refine Prf.eqTrans ?_ signed_negative_one
  ipra_congr (signedPoint (var 0) (var 1) : PTm 2)
    with [a.andE₁.eqTrans hp, a.andE₂.eqTrans hm] using [subst_signedPoint]

/-- The actual Gaussian twist observation at minus one has the sign of
the original mode, with the same half-turn clock used by the native root. -/
theorem native_minus_one_sign (q o d c s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hc : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) :
    Γ ⊢[PRAAx] distanceBounded (nativeTwist q o d c (monus (q*d) one)) (paritySign (parityBit q o))
      one (unit s) := by
  let a := monus (q*d) one
  let e := exponent q o (monus q one)
  let H := totientT q
  let b := parityBit q o
  have dpos := Common.pos_of_two_le hd.andE₁
  have hH := Common.one_le_of_pos (phi_pos hq)
  have dClass : Γ ⊢[PRAAx] rem a d ≐ rem (monus d one) d := by
    have swap := congrAp2 (Γ := Γ) remF (congrMonus (mul_comm q d) (.eqRefl one)) (.eqRefl d)
    exact swap.eqTrans (minus_one_remainder_factor d q dpos hq)
  have changes := congr_argument dpos dClass
  have qSign : Γ ⊢[PRAAx] primeCharacter d a ≐ primeCharacter d (monus d one) := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [changes.andE₁, changes.andE₂] using [subst_signedPoint]
  have root := (observed_residue q o c a (monus q one) (minus_one_remainder_factor q d hq dpos)).eqTrans
    (observed_minus_one_root q o c hq ho)
  have digit := native_parity_digit q o hq ho
  have r := qSign.eqTrans (quadratic_minus_one d hd hr)
  have observed : Γ ⊢[PRAAx] nativeTwist q o d c a ≐ qmul minusOne (rootSample c H e) :=
    qmul_congr r root
  have cases := retained_minus_one_exponent q o hq ho
  ipra_rcases cases as zeroTurn | halfTurn with [hq, ho, hH, hc, digit, observed, r]
  · let Δ := (e ≐ zero) :: Γ
    have readBit : Δ ⊢[PRAAx] b ≐ one :=
      eqb_of_eq (digit.eqTrans (congrSucc zeroTurn))
    have centered : Δ ⊢[PRAAx] rootSample c H e ≐ qone := by
      refine Prf.eqTrans ?_ (root_at_zero c H hH)
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl c, .eqRefl H, zeroTurn] using [subst_rootSample]
    have same := observed.eqTrans ((qmul_congr (.eqRefl _) centered).eqTrans
      (qmul_one_right minusOne (qnegative_canonical qone)))
    exact distance_congr same.eqSymm (sel_one readBit).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_refl (unit_positive s))
  · let Δ := (e+e ≐ H) :: Γ
    have he : Δ ⊢[PRAAx] le one e := by
      refine OrderTactics.one_le_of_ne_zero ?_
      ipra_enter [zeroTurn] with [halfTurn, hH]
      have gone := (congrAdd zeroTurn zeroTurn).eqTrans (zero_add zero)
      exact lt_zero_absurd _ (le_congr (.eqRefl _) (halfTurn.eqSymm.eqTrans gone) hH)
    have epos : Δ ⊢[PRAAx] neg (e ≐ zero) := by
      ipra_enter [ez] with [he]
      exact lt_zero_absurd _ (le_congr (.eqRefl _) ez he)
    have readBit : Δ ⊢[PRAAx] b ≐ zero := by
      refine eqb_of_ne ?_
      ipra_enter [h] with [digit, epos]
      exact epos.impE (succ_inj (digit.eqSymm.eqTrans h))
    have halfAt := half_turn_near_negative_one c H e s hH he
      (exponent_lt q o (monus q one) hq ho (minus_one_unit q hq)) halfTurn hc
    have signBound := GaussianRationalReciprocal.bound_congr r (.eqRefl _) (.eqRefl _) (character_unit d a)
    have near := multiply_distance_bound minusOne _ _ _ _ (unit_positive s) signBound halfAt
    have square : Δ ⊢[PRAAx] qmul (minusOne : PTm n) minusOne ≐ qone :=
      (negative_as_minusOne minusOne).eqSymm.eqTrans (GaussianDeterminantSignTransport.negative_involution qone qone_canonical)
    exact distance_congr observed.eqSymm
      (square.eqTrans (sel_zero readBit).eqSymm) (.eqRefl _) (.eqRefl _) near

#print axioms quadratic_minus_one
#print axioms native_minus_one_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeParitySign
