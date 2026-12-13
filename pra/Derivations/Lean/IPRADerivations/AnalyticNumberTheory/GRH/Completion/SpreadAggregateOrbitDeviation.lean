import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitEntries

/-! Use one scalar bound for each individual block. Its normalized Gram error pays for every full column frame, including the one arising from any greedy history. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open SpreadMatrixCompression (energy subst_energy)
open SpreadMatrixTrace (dimension)
open SpreadTranslatedTable (translate subst_translate)
open SpreadGramError (deviation subst_deviation threshold_eq full error_of_energy)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadProjectionPairing (of_frame)
open SpreadOrthogonalProjector (projector)
open SpreadRealTrace (lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def error (Y v d A H : PTm n) :=
  positive (qsub (naturalPoint d) (energy (deviation (gram Y v d) d (A*H) H) d d))

def blocks (T : PTm 3) (G v d y A H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    error (translate T (Syn.shift v) (Syn.shift d) (var 0) (Syn.shift y))
      (Syn.shift v) (Syn.shift d) (Syn.shift A) (Syn.shift H))

ipra_subst error
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst]

theorem lower_of_error (Y v d A h F k : PTm n) (hh : Γ ⊢[PRAAx] le one (h+h))
    (e : Γ ⊢[PRAAx] error Y v d A (h+h))
    (hk : Γ ⊢[PRAAx] le k d)
    (hf : Γ ⊢[PRAAx] shape F d k ⋏ (rank F d k ≐ k)) :
    Γ ⊢[PRAAx] lower (gram Y v d) (projector F d k) d k A (h+h) := by
  have a := error_of_energy Y v d (A*(h+h)) h hh e
  have f := full _ _ _ _ _ _ _ a (of_frame _ _ _ hf.andE₁ hf.andE₂)
    (dimension _ _ _ hf.andE₁ hf.andE₂) hk
  ipra_rw [threshold_eq d k A (h+h)] at f using [subst_positive,subst_qsub]
  exact f

#print axioms lower_of_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
