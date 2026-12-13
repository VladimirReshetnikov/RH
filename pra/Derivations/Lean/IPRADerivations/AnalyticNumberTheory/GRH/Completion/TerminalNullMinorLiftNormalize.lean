import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftTarget

/-! Normalize a nonzero rational factor without extracting a sign bit.
For r = a/D the scale is cDa / |a|², so the positive and negative cases
use the same expression. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalPrimeValuation (nonzero)
open RationalArithmetic (multiply multiply_guard represents)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalNormalForm (normalize_well_formed denominator_positive)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq subst_zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjust (c r : PTm n) :=
  let a := numeratorOf r
  normalize (ZT.ofNat (c * denominatorOf r) * a) (zabs a * zabs a)
ipra_subst adjust [subst_normalize,subst_zabs,subst_numeratorOf,subst_denominatorOf,
  ZT.subst_mul,ZT.subst_ofNat]

theorem adjust_mul (c r : PTm n) (hr : Γ ⊢[PRAAx] nonzero r) :
    Γ ⊢[PRAAx] multiply (adjust c r) r ≐ natCode c := by
  let a := numeratorOf r
  let D := denominatorOf r
  let A := zabs a * zabs a
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_mul _ _ hr hr
  have h : Γ ⊢[PRAAx] represents (adjust c r) (ZT.ofNat (c * D) * a) A :=
    normalize_preserves_value _ _ hA
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (multiply_guard _ _) (normalize_well_formed _ _ (le_refl _))
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ h
      (RationalRepresentations.represents_self r))
    (GaussianEuclideanDistanceName.fraction_represents c one (le_refl _))
    (Common.one_le_mul _ _ hA (denominator_positive r)) (le_refl _)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one]
  unfold A D a
  rw [Q.mk_mul (zabs _ * zabs _),map_mul,zabs_sq]
  simp only [Q.mk_mul,map_mul]
  ring

#print axioms adjust_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
