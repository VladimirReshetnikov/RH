import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNaturalRow

/-! Projection to the first coordinate commutes with every source row. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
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

/-- Evaluate over a free module using the vector stored in the scalar
field at each term. Neither the weights nor the words read that field. -/
def vectorRow (b D d j F : PTm 1) :=
  let weights := rowBody (({s with scalar := one} : SourcePlan).matrix a b D d)
  let vectors := inst2 s.scalar (var 0 : PTm 2) (sndT (var 1))
  weightedVector weights vectors (pw a.p d) F s.size (pairT j (var 0))

def projected : SourcePlan := {s with scalar := entry s.scalar zero}

theorem first_coordinate {Δ : List (Fm PTm 1)} (b D d j F : PTm 1)
    (hF : Δ ⊢[PRAAx] lt zero F) :
    Δ ⊢[PRAAx] entry (s.vectorRow a b D d j F) zero ≐
      rem (s.projected.rowSum a b D d j) (pw a.p d) := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hF).eqTrans
    (weighted_coordinate_as_residue_sum _ _ _ _ _ _ _ _ ?_)
  ipra_enter [_ht]
  have pull (i x : PTm 2) : inst2 (inst2 s.scalar (var 0 : PTm 2) (sndT (var 1))) i x =
      inst2 s.scalar i (sndT x) := by
    change Syn.subst ![i,x] (inst2 s.scalar (var 0 : PTm 2) (sndT (var 1))) = _
    simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [matrix_at,matrix_at,pull]
  simp only [factors,projected,words,inst2,PTm.subst_mul,subst_entry,one,PTm.subst_zero,PTm.subst_succ]
  ipra_ring

end SourcePlan

#print axioms SourcePlan.first_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
