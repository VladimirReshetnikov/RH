import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingResidueEquation

/-! A solution over a free module with unit in the first basis position descends to a scalar solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFubini (rowBody row_body_at)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_as_residue_sum
  scalarVector scalar_vector_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

def vectorEquation (b D d j F y : PTm 1) :=
  integral a.p y ⋏ s.vectorRow a b D d j F ≐
    scalarVector (pw a.p d) F (scalarResidue a.p d y) (coordinateVector F zero)

theorem projected_equation {Δ : List (Fm PTm 1)} (b D d j F y : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hF : Δ ⊢[PRAAx] lt zero F)
    (e : Δ ⊢[PRAAx] s.vectorEquation a b D d j F y) :
    Δ ⊢[PRAAx] residueEquation a.p d y (s.projected.rowSum a b D d j) := by
  refine .andI e.andE₁ ((s.first_coordinate a b D d j F hF).eqSymm.eqTrans ?_)
  refine (entry_congr e.andE₂ (.eqRefl zero)).eqTrans ((scalar_vector_at _ _ _ _ _ hF).eqTrans ?_)
  have unit := (coordinate_vector_at F zero zero hF).eqTrans (eqb_of_eq (.eqRefl _))
  have er : Δ ⊢[PRAAx] scalarResidue a.p d y * entry (coordinateVector F zero) zero ≐
      scalarResidue a.p d y := (congrMul (.eqRefl _) unit).eqTrans (by ipra_ring)
  refine (congrAp2 remF er (.eqRefl _)).eqTrans ?_
  exact (Division.div_mod_of_lt (Common.pos_pw (Common.pos_of_two_le hp.andE₁) d)
    (scalar_residue_lt _ _ _ hp)).andE₂

end SourcePlan

#print axioms SourcePlan.projected_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
