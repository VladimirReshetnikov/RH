import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridDiagram
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbedding

/-! # Filling spaces at the ends of a lift

At level zero the columns already have the initial shape, in the
initial dimension. At a positive level the incoming diagram is
exactly the preceding output. Thus the first embedding only enlarges
the dimensions. Each subsequent embedding also inserts full columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (diagram subst_diagram valid)
open GaussianFillingExtension (aligned subst_aligned aligned_zero embedding embedding_gram fits_diagram)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matId)
open SpreadOrthogonalProjector (gram)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalGainArchLiftDiagrams (laterColumns)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (edgeDiagram edgeRank blockWidth rowData rowProgram rank_step edge_aligned)

variable {Γ : List (Fm PTm 1)} {i j : PTm 1}

def incoming (s : Inputs) (x t j : PTm 1) :=
  let i := monus j one
  diagram rowProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t i) (edgeRank s x t j) (rowData s x t i)

def levelWidth (s : Inputs) (x t j : PTm 1) :=
  retainedFillingCount (incoming s x t j) (fullCount s.leftModulus x * blockWidth s x t)

def added (x j : PTm 1) := sel (eqb j zero) zero (laterColumns (auxiliaryRank x))

def edgeEmbedding (s : Inputs) (x t j : PTm 1) :=
  embedding (incoming s x t j) (edgeDiagram s x t j) (fullCount s.leftModulus x)
    (blockWidth s x t) (added x j)

private theorem rank_congr (s : Inputs) (x t : PTm 1) (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] edgeRank s x t i ≐ edgeRank s x t j :=
  congrAdd (.eqRefl _) (congrMul e (.eqRefl _))

private theorem rows_congr (s : Inputs) (x t : PTm 1) (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] rowData s x t i ≐ rowData s x t j :=
  congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT e (.eqRefl _)))

theorem incoming_succ (s : Inputs) (x t j : PTm 1) :
    Γ ⊢[PRAAx] incoming s x t (succ j) ≐ edgeDiagram s x t j := by
  have prev : Γ ⊢[PRAAx] monus (succ j) one ≐ j := (succ_monus_succ j zero).eqTrans (monus_zero j)
  dsimp only [incoming,edgeDiagram]
  ipra_rw [rank_congr s x t prev, rows_congr s x t prev] using [subst_diagram]

theorem levelWidth_succ (s : Inputs) (x t j : PTm 1) :
    Γ ⊢[PRAAx] levelWidth s x t (succ j) ≐ edgeWidth s x t j := by
  unfold levelWidth edgeWidth
  ipra_rw [incoming_succ] using [subst_retainedFillingCount]

theorem incoming_valid (s : Inputs) (x t j : PTm 1) :
    Γ ⊢[PRAAx] fillingValid (incoming s x t j) (fullCount s.leftModulus x * blockWidth s x t) :=
  valid rowProgram _ _ _ (add_le_add₂ (le_refl _)
    (mul_le_mul_right _ (Common.monus_le_self j one)))

theorem incoming_aligned (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    Γ ⊢[PRAAx] aligned (incoming s x t j) (edgeDiagram s x t j)
      (fullCount s.leftModulus x) (blockWidth s x t) (added x j) := by
  dsimp only [incoming,edgeDiagram,added]
  ipra_cases (eq_or_ne j zero) as [first,later] with [srcF,srcG,six,large,hj]
  · have prev := ((congrMonus first (.eqRefl one)).eqTrans (zero_monus one)).eqTrans first.eqSymm
    ipra_rw [sel_one (eqb_of_eq first),rank_congr s x t prev,rows_congr s x t prev]
      using [subst_aligned,subst_diagram]
    exact aligned_zero _ _ _ _ _ (rank_step s x t j)
  · have step := (eq_monus_one_add_one later).eqTrans (succ_eq_add_one _).eqSymm
    ipra_rw [sel_zero (eqb_of_ne later),rank_congr s x t step,rank_congr s x t (congrSucc step),
      rows_congr s x t step] using [subst_aligned,subst_diagram]
    exact edge_aligned s x t (monus j one) srcF srcG six large
      (lt_of_le_of_lt (Common.monus_le_self _ _) hj)

theorem edgeEmbedding_gram (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    Γ ⊢[PRAAx] gram (edgeEmbedding s x t j) (edgeWidth s x t j) (levelWidth s x t j) ≐
      matId (levelWidth s x t j) :=
  embedding_gram (incoming_valid s x t j) (valid _ _ _ _ (rank_step s x t j))
    (fits_diagram _ _ _ _ (rank_step s x t j)) (incoming_aligned s x t j srcF srcG six large hj)

#print axioms rank_congr
#print axioms rows_congr
#print axioms incoming_succ
#print axioms levelWidth_succ
#print axioms incoming_valid
#print axioms incoming_aligned
#print axioms edgeEmbedding_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
