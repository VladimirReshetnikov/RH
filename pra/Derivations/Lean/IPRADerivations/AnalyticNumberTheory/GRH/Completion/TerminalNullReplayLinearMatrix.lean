import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDelta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPoint

/-! Insert each list of lifted directions into the full source matrix.
The raw coefficients can be left unreduced until the evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (pointTerm point_term assignment assignment_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def component : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  inst2 (pB selected) (sndT v) (pairT (sndT (fstT u))
    (data (fstT (fstT u)) (sndT (fstT u)) (sndT u) (fstT v) (var 0)))

def matrixBody : PTm 3 :=
  let h := fstT (var 2)
  let k := sndT (var 2)
  sequence component (fstT k)
    (pairT (pairT h (var 0)) (pairT (entry (sndT k) (var 0)) (var 1)))

def matrix (Q b m F L : PTm n) :=
  table matrixBody (slotCount Q b) (volume Q b m) (pairT (pairT b m) (pairT F L))
ipra_subst matrix

theorem matrix_at (Q b m F L i j l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hj : Γ ⊢[PRAAx] lt j (volume Q b m))
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (cell (matrix Q b m F L) i j) l ≐
      inst2 (pB selected) j (pairT m (data b m i (entry L i) l)) := by
  have read : Γ ⊢[PRAAx] cell (matrix Q b m F L) i j ≐
      sequence component F (pairT (pairT (pairT b m) i) (pairT (entry L i) j)) := by
    refine (table_lookup matrixBody _ _ _ _ _ hi hj).eqTrans ?_
    ipra_eval [matrixBody,subst_sequence,subst_entry]
  refine (entry_congr read (.eqRefl _)).eqTrans ((sequence_decode component hl).eqTrans ?_)
  ipra_eval [component,subst_inst2,subst_data]
  have a := fst_pair (Γ := Γ) (pairT (pairT b m) i) (pairT (entry L i) j)
  have h := a.fstE
  have r := (snd_pair (Γ := Γ) (pairT (pairT b m) i) (pairT (entry L i) j)).fstE
  refine Prf.eqTrans ?_ (pB_at _ _ _ _).eqSymm
  unfold data
  exact congrAp2 (sumF (colB selected)) (.eqRefl _) (congrPairT (.eqRefl _)
    (congrPairT (congrPairT h.fstE h.sndE)
      (congrPairT a.sndE (congrPairT r (.eqRefl _)))))

#print axioms matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
