import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentInjective

/-! Test all the actual adjusted columns simultaneously against a
natural input. No sign or denominator condition on the adjustment is
needed for the finite scalar extraction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalFiniteFubini (column subst_column)
open RationalSumLinearity (scaledSum scaledBody scaled_term sum_homogeneous)
open TerminalJetChain (first)
open MinorLift (adjust adjust_mul)
open RationalPrimeValuation (nonzero)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArithmetic (subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def weightedBody (T P k l c X : PTm 1) : PTm 2 :=
  let W := Blend.coefficients a T P k l c
  let A := Blend.powers a.Q (Blend.side a) (pw a.p a.spacing) (var 0)
  multiply (natCode (entry (inst1 X (var 1)) (var 0)))
    (column (first W A) (var 0) (inst1 (Blend.size a) (var 1)) (var 1))

def weighted (T P k l c X : PTm 1) :=
  RationalFiniteSum.sum (weightedBody a T P k l c X) (codeCount a) (var 0)

theorem weighted_at (T P k l c X i : PTm 1) :
    Δ ⊢[PRAAx] inst2 (weightedBody a T P k l c X) i (var 0) ≐
      inst2 (scaledBody (responseBody a (succ P) k l X)) i
        (pairT (adjust c (Blend.mass a T)) (var 0)) := by
  let h := adjust c (Blend.mass a T)
  have val := Blend.power_column (Γ := Δ) (MinorLift.transform a (succ P) k l) a.degree a.Q
    (Blend.side a) (pw a.p a.spacing) h (var 0) i (var 0)
  simp only [slot_inst] at val
  refine Prf.eqTrans ?_ (scaled_term (responseBody a (succ P) k l X) i h (var 0)).eqSymm
  simp only [RationalFiniteSum.term,weightedBody,responseBody,inst2,subst_multiply,subst_natCode,
    subst_entry,subst_fstT,subst_moment,subst_column,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,slot_inst]
  refine (multiply_congr (.eqRefl _) val).eqTrans ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

#print axioms weighted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
