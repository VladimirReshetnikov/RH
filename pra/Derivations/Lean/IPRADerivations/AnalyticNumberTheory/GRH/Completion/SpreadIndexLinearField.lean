import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalIntegerMinorDeterminants
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicLinearDomain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDomain

/-! The rational specialization uses the monic polynomial X + 1.
Its constant term is nonzero, and the quotient test is independent
of the coefficient list and the selected rank. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open RationalGaussianEmbedding (scalarOne embed_congr embed_one)
open RationalIntegerMinorDeterminants (normalize_unit_denominator)
open RationalMonicDomain (linear_domain)
open TerminalLatticeSource (integers)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def linearField (a : Data 1) : Data 1 :=
  { a with degree := one, generator := singleton scalarOne }

theorem linear_integers : Γ ⊢[PRAAx] integers (singleton scalarOne) one := by
  unfold integers
  ipra_enter [hi]
  have e := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
  ipra_rw [e,singleton_lookup scalarOne]
  exact normalize_unit_denominator _

theorem linear_field (a : Data 1) (L r : PTm 1) :
    Γ ⊢[PRAAx] fieldInput (linearField a) L r := by
  refine .andI (le_refl _) (.andI linear_integers (.andI ?_ ?_))
  · exact linear_domain (sequence_length _ _ _) (TerminalCrossScalar.shaped _ _)
  · have e := (entry_congr (Γ := Γ) (.eqRefl (singleton scalarOne)) (pred_succ zero)).eqTrans
      (singleton_lookup scalarOne)
    exact .impI (gaussian_one_nonzero.impE (((embed_congr e).eqTrans embed_one).eqSymm.wk.eqTrans Prf.hyp0))

#print axioms linear_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
