import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPacked

/-! Read the natural contraction as one coefficient of a polynomial in the output index. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LiftDual (projected subst_projected)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)
open VectorGrid (kernel kernel_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def contractionFunction (d U : PTm 1) (R B : PTm 3) :=
  pB (kernel (readWeight d U R) (packedProjection B))

theorem contraction_function_at (d U i : PTm 1) (R B : PTm 3) (J x t l : PTm n) :
    Γ ⊢[PRAAx] inst2 (contractionFunction d U R B) (inst1 i x) (pairT J (pairT (pairT x t) l)) ≐
      contraction d U i R B J t x l := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hj] using [subst_inst1,subst_pairT]
  rw [← GaussianRationalFubini.column_body_at]
  refine (VectorGrid.read_column _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalFubini.column_entry _ _ _ _).eqTrans (contraction_at _ _ _ _ _ _ _ _ _)).eqSymm)
  rw [kernel_at]
  refine (congrMul (read_weight_at _ _ _ _ _ _ _) (packed_projection_at _ _ _ _ _ _)).eqTrans ?_
  unfold projected
  ipra_ring

#print axioms contraction_function_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
