import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbeddingIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeed

/-! # The integral right factors of an ordinary edge

The rectangular inclusion uses the adjacent diagrams. The first
edge also applies the increasing filling of its source diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (seed_integer)
open GaussianFillingBlocks (valid)
open GaussianFillingExtension (embedding_integer fits_diagram)
open GaussianIntegerCells (integerRect)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (rowProgram rank_step)

variable {Γ : List (Fm PTm 1)}

theorem seedColumn_integer (s : Inputs) (x t : PTm 1) :
    Γ ⊢[PRAAx] integerRect (seedColumn s x t) (levelWidth s x t zero) one :=
  seed_integer (incoming_valid s x t zero)
    (fits_diagram rowProgram _ _ _ (add_le_add₂ (le_refl _)
      (mul_le_mul_right _ (Common.monus_le_self zero one))))

theorem edgeEmbedding_integer (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    Γ ⊢[PRAAx] integerRect (edgeEmbedding s x t j) (edgeWidth s x t j) (levelWidth s x t j) :=
  embedding_integer (incoming_valid s x t j) (valid _ _ _ _ (rank_step s x t j))
    (fits_diagram _ _ _ _ (rank_step s x t j)) (incoming_aligned s x t j srcF srcG six large hj)

#print axioms seedColumn_integer
#print axioms edgeEmbedding_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
