import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution

/-! # The univariate correction program

Its data contain the split velocity, the period, the inverse unit V
and the packet parameters. The first two outputs are zero. Every
other output divides the required slope by the scalar and then by
the power of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeTarget (q p D R S m y j : PTm n) :=
  scalarVector q D (inst2 degreeClassWeight j (pairT m (succ p)))
    (monicMul q D R S (inst2 slopeBody j y) (generatorPower q D R S j))
ipra_subst slopeTarget [subst_scalarVector,subst_inst2,subst_monicMul,subst_generatorPower]

def slopeCode (q p D R S V m y : PTm n) :=
  pairT (pairT (pairT q p) (pairT D R)) (pairT (pairT S V) (pairT m y))
ipra_subst slopeCode

def slopeOutput (q p D R S V m y j : PTm n) :=
  select (eqb (monus two j) zero) (digitRows q D zero)
    (slopeQuotient q p D (p+one) R S V (inst2 derivativeWeight j p) (slopeTarget q p D R S m y j))
ipra_subst slopeOutput [subst_select,subst_eqb,subst_digitRows,subst_slopeQuotient,subst_inst2,subst_slopeTarget]

def slopeProgram : PTm 2 :=
  let j := var 0
  let l := fstT (var 1)
  let r := sndT (var 1)
  let q := fstT (fstT l)
  let p := sndT (fstT l)
  let D := fstT (sndT l)
  let R := sndT (sndT l)
  let S := fstT (fstT r)
  let V := sndT (fstT r)
  let m := fstT (sndT r)
  let y := sndT (sndT r)
  slopeOutput q p D R S V m y j

theorem slope_program_at (q p D R S V m y j : PTm n) :
    Γ ⊢[PRAAx] inst2 slopeProgram j (slopeCode q p D R S V m y) ≐
      slopeOutput q p D R S V m y j := by
  ipra_eval [slopeProgram,slopeCode,subst_slopeOutput]

theorem slope_program_order (q p D R S V m y : PTm n) :
    Γ ⊢[PRAAx] correctionOrder slopeProgram q D (slopeCode q p D R S V m y) := by
  unfold correctionOrder
  ipra_enter [hj] using [subst_inst2,subst_slopeCode,subst_coeffZero]
  exact (slope_program_at _ _ _ _ _ _ _ _ _).eqTrans
    (select_zero _ _ _ (eqb_zero_of_gt (Common.one_le_monus_of_lt _ _ hj)))

theorem slope_program_high (q p D R S V m y j : PTm n) (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] inst2 slopeProgram j (slopeCode q p D R S V m y) ≐
      slopeQuotient q p D (p+one) R S V (inst2 derivativeWeight j p) (slopeTarget q p D R S m y j) :=
  (slope_program_at _ _ _ _ _ _ _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq hj))

#print axioms slope_program_at
#print axioms slope_program_order
#print axioms slope_program_high

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
