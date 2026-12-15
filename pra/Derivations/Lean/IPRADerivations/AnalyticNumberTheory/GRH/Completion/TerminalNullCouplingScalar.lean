import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum

/-! Separate the common rational scale from the natural product of the selected values and the prefactor weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative multiply_congr)
open TerminalJetExponential (divisor subst_divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitScale (p D d L c : PTm n) :=
  multiply c (normalize (ZT.ofNat (pw p (scaleDebit p D d L)))
    (pw p (scaleCredit p D d L) * divisor p L))
ipra_subst unitScale [subst_multiply,subst_normalize,ZT.subst_ofNat,subst_divisor,
  subst_scaleDebit,subst_scaleCredit]

theorem weighted_raw (p D d J Z L c y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] weighted p D d J Z L (multiply c (natCode y)) ≐
      multiply (unitScale p D d L c) (natCode (entryProduct (blockMap blockProduct p J Z L) L * y)) := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) (scaleCredit p D d L)
  unfold weighted shiftedFraction unitScale
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) (RationalNaturalFractions.collect_natural _ _ _ _
    (Common.one_le_mul _ _ h (divisor_positive _ _ hp)))

#print axioms weighted_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
