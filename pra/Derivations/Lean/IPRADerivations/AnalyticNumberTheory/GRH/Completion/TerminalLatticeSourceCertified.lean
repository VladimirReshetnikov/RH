import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceArithmetic

/-! Supply the late witness from the companion and transfer its row
bound to the predetermined precision. No late observation is needed
as an input, even if the action powers have large coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem later_row (F G m L j d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j L) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] later F G m (targetTable F G m L) j d := by
  let u := rowCost F G m j (two*d) + powerCost F scalarOne G m j (two*d)
  have budget : Γ ⊢[PRAAx] le (rowCost F G m j (two*d)) u := le_add_right _ _
  have row := fine_row F G m L j (two*d) u hm int rank shape hj
    (Common.one_le_mul _ _ Common.one_le_two hd) (le_add_left _ _)
  refine .exI u ?_
  simpa [Syn.subst_inst_shift,Syn.inst_zero,subst_rowCost,subst_observed,
    TerminalLatticeMixed.subst_numerical] using Prf.andI budget row

theorem certified_row (F G m L j d r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j L) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le (rowCost F G m j (two*d)) r) :
    Γ ⊢[PRAAx] numerical G m (observed F m r) (targetTable F G m L) j d :=
  fixed_row _ _ _ _ _ _ _ hm rank hd hr (later_row _ _ _ _ _ _ hm int rank shape hj hd)

#print axioms later_row
#print axioms certified_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
