import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentRecords

/-! Test a natural coefficient list against the real moments of the
actual network at radix p^spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open HeckeColengthResidueSums (coordinateBody)
open MinorLift (transform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def codeCount := pw (pw a.p a.spacing) a.Q

def responseBody (H k l X : PTm 1) : PTm 2 :=
  let x := var 1
  multiply (natCode (entry (inst1 X x) (var 0)))
    (fstT (moment (inst1 (transform a H k l) x) (inst1 a.degree x) (inst1 a.Q x)
      (inst1 (succ (MinorLift.horizon a)) x) (inst1 (pw a.p a.spacing) x) (var 0)))

def response (H k l X : PTm 1) :=
  RationalFiniteSum.sum (responseBody a H k l X) (codeCount a) (var 0)

def output (H k X : PTm 1) :=
  outputData a.p a.degree a.S H (a.commonFactor H k) (pw a.p a.J) X

theorem response_at (H k l X i : PTm 1) (hp : Δ ⊢[PRAAx] prime a.p)
    (hi : Δ ⊢[PRAAx] lt i (codeCount a)) :
    Δ ⊢[PRAAx] inst2 (responseBody a H k l X) i (var 0) ≐
      inst2 (natCode (coordinateBody amount twisted)) i (pairT (output a H k X) l) := by
  simp only [responseBody,inst2,subst_multiply,subst_natCode,subst_entry,subst_fstT,subst_moment,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]
  have raw := network_code a H k l i hp hi
  refine (multiply_congr (.eqRefl _) ((congrFst raw).eqTrans (natural_real _))).eqTrans ?_
  refine (natCode_multiply _ _).eqTrans (natCode_congr ?_)
  exact (combination_at a.p a.degree a.S H (a.commonFactor H k) (pw a.p a.J) X i l).eqSymm

#print axioms response_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
