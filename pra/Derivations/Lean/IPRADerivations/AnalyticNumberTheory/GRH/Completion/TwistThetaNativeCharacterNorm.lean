import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussPairEnergy

/-! The literal primitive twist coefficients vanish off the units and
have squared norm close to one on the units. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCharacterNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left cop_right cop_both rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootUnitReserve (root_norm_square_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point point_congr point_embed point_mul)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (block count block_entry)
open JacobiCharacter (positive negative denominator_product square_parts)
open RawExponentTableProgram (totientT)
open RetainedCharacterColumn (sample_at_nonunit)
open RetainedCharacterColumnSeparation (sample_unit_root)
open RetainedCharacterCycle (packet_exponent_lt)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaGaussPairEnergy (coefficientPair)
open TwistThetaPairExpansion (signedPoint signed_mul)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quadratic_norm (d a : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hu : Γ ⊢[PRAAx] gcd a d ≐ one) :
    Γ ⊢[PRAAx] qmul (primeCharacter d a) (point (primeCharacter d a)) ≐ qone := by
  let u := positive d a
  let v := negative d a
  have mulBits := denominator_product d d a hd hd
  have sqBits := square_parts d a hd
  have pos : Γ ⊢[PRAAx] u*u+v*v ≐ one :=
    mulBits.andE₁.eqSymm.eqTrans (sqBits.andE₁.eqTrans (eqb_of_eq hu))
  have neg : Γ ⊢[PRAAx] u*v+v*u ≐ zero := mulBits.andE₂.eqSymm.eqTrans sqBits.andE₂
  have sign : Γ ⊢[PRAAx] signedPoint (u*u+v*v) (u*v+v*u) ≐ signedPoint one zero := by
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [pos, neg]
  exact (qmul_congr (.eqRefl (primeCharacter d a)) (point_embed _)).eqTrans
    ((signed_mul u v u v).eqTrans (sign.eqTrans RationalGaussianEmbedding.embed_one))

private theorem quadratic_zero (d a : PTm n) (h : Γ ⊢[PRAAx] neg (gcd a d ≐ one)) :
    Γ ⊢[PRAAx] primeCharacter d a ≐ qzero := by
  have bit := eqb_of_ne h
  have pos : Γ ⊢[PRAAx] positive d a ≐ zero := (congrMul bit (.eqRefl _)).eqTrans (zero_mul _)
  have neg : Γ ⊢[PRAAx] negative d a ≐ zero := (congrMul bit (.eqRefl _)).eqTrans (zero_mul _)
  have sign : Γ ⊢[PRAAx] primeCharacter d a ≐ signedPoint zero zero := by
    change Γ ⊢[PRAAx] signedPoint (positive d a) (negative d a) ≐ _
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [pos, neg]
  exact sign.eqTrans RationalGaussianEmbedding.embed_zero

theorem native_nonunit (q o d c a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hu : Γ ⊢[PRAAx] neg (gcd a (q*d) ≐ one)) :
    Γ ⊢[PRAAx] nativeTwist q o d c a ≐ qzero := by
  refine .orE (eq_or_ne (gcd a q) one) ?_ ?_
  · ipra_branch hc with [hq, hd, hu]
    have hd' : (gcd a q ≐ one) :: Γ ⊢[PRAAx] neg (gcd a d ≐ one) := by
      ipra_enter [hc'] with [hq, hd, hc, hu]
      exact hu.impE (cop_both hq hd hc hc')
    exact (qmul_congr (quadratic_zero d a hd') (.eqRefl _)).eqTrans (qmul_zero_left _)
  · ipra_branch hnc with [hq, ho]
    exact (qmul_congr (.eqRefl _) (sample_at_nonunit q o c a hq ho hnc)).eqTrans (qmul_zero_right _)

/-- An actual unit coefficient times its rational conjugate approaches
one at the original independently supplied character clock. -/
theorem native_unit_square (q o d c a s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hu : Γ ⊢[PRAAx] gcd a (q*d) ≐ one)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (coefficientPair q o d c a a) qone productBudget (unit s) := by
  let X := primeCharacter d a
  let Y := ChangedLevelCharacterSamples.sample q o c a
  let h := totientT q
  let e := monus (entry (sndT (entry (block q) o)) (rem a q)) one
  let Z := rootSample c h e
  let hq' := Common.pos_of_two_le hq
  have root : Γ ⊢[PRAAx] Y ≐ Z := sample_unit_root q o c a hq (cop_left hq' hu) ho
  have order : Γ ⊢[PRAAx] fstT (entry (block q) o) ≐ h :=
    (congrFst (block_entry q o ho)).eqTrans (fst_pair _ _)
  have he : Γ ⊢[PRAAx] le e h :=
    le_of_lt (lt_congr (.eqRefl _) order (packet_exponent_lt q o (rem a q) hq' ho (rem_lt' hq' a)))
  have hh : Γ ⊢[PRAAx] le one h :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos hq')
  have sq := (qmul_congr (.eqRefl (qmul X Y)) (point_mul X Y)).eqTrans
    ((qmul_shuffle X Y (point X) (point Y)).eqTrans
      ((qmul_congr (quadratic_norm d a hd (cop_right hd hu)) (qmul_congr root (point_congr root))).eqTrans
        ((qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))))
  exact distance_congr (sq.eqTrans (GaussianExponentialRealPart.conjugate_product Z)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (root_norm_square_distance c h e s hh he hc)

#print axioms native_nonunit
#print axioms native_unit_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCharacterNorm
