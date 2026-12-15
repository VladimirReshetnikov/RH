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
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open TerminalJetExponential (divisor subst_divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitScale (p D d L c : PTm n) :=
  multiply c (normalize (ZT.ofNat (pw p (scaleDebit p D d L)))
    (pw p (scaleCredit p D d L) * divisor p L))
ipra_subst unitScale [subst_multiply,subst_normalize,ZT.subst_ofNat,subst_divisor,
  subst_scaleDebit,subst_scaleCredit]

private theorem collect_natural (a D x y : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (natCode y) (normalize (ZT.ofNat (a*x)) D) ≐
      multiply (normalize (ZT.ofNat a) D) (natCode (x*y)) := by
  refine (scale_fraction _ _ _ hD).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ ((scale_fraction (x*y) a D hD).eqTrans (multiply_commutative _ _))
  have eq : Γ ⊢[PRAAx] y*(a*x) ≐ x*y*a := by ipra_ring
  ipra_rw [eq] using [subst_normalize,ZT.subst_ofNat]

theorem weighted_raw (p D d J Z L c y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] weighted p D d J Z L (multiply c (natCode y)) ≐
      multiply (unitScale p D d L c) (natCode (entryProduct (blockMap blockProduct p J Z L) L * y)) := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) (scaleCredit p D d L)
  unfold weighted shiftedFraction unitScale
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) (collect_natural _ _ _ _
    (Common.one_le_mul _ _ h (divisor_positive _ _ hp)))

#print axioms weighted_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
