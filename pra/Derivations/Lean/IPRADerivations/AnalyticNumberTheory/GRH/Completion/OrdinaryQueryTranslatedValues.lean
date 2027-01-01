import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleExact
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnResidual

/-! # Values read from a translated polynomial table

The observation is the evaluation of the polynomial at the indicated
address. This equality holds even before the mesh is fine enough for
rounding the mixed traces. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianScalarColumnSelection (cell_congr)
open TerminalCoefficientColumn (observations observation_at)
open TerminalGeneratorReadback (value)
open TerminalLatticeCyclic (scale_positive)
open TerminalLatticeSource (observed)
open TerminalLiftResidual (close)
open TerminalThetaPolynomial (response)
open TerminalTraceGram renaming Data → TraceData

namespace TerminalLatticeSample

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i : PTm n}

theorem matrix_target (F L u U X N a l : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] lt a X) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target (cell (matrix (pool F m L u) U X N) a l) m i ≐
      value (polynomial L (cell U a l)) m (entry (observed F m u) i) := by
  have e := (matrix_at (pool F m L u) U X N a l ha hl).eqTrans (pool_at F m L u (cell U a l))
  ipra_rw [e] using [TerminalGeneratorProjection.subst_target]
  exact unscaled _ _ _ _ i (scale_positive _ _ _) hi

end TerminalLatticeSample

namespace OrdinaryInvolutionBounded.TranslatedTable

open PrincipalSlots (groupSize)
open TerminalLatticeSample (pool polynomial matrix_target responseTable_selected)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {z : M.V}
  (x : PTm 1) (d : TraceData 1) (r F u L J P S B : PTm 1)
  {i h j t a l : PTm 1}

theorem pool_observation (hi : Γ ⊢[PRAAx] lt i d.degree) (hh : Γ ⊢[PRAAx] lt h d.classes)
    (hr : Γ ⊢[PRAAx] le r d.columns) (sel : Γ ⊢[PRAAx] lt j r)
    (ht : Γ ⊢[PRAAx] lt t (groupSize x)) (ha : Γ ⊢[PRAAx] lt a d.support)
    (hl : Γ ⊢[PRAAx] lt l d.coordinates) :
    let V := entry (cell (ofPool x d r F u L J P S B).responses h j) t
    Γ ⊢[PRAAx] cell (observations V d.degree i d.coordinates d.support) l a ≐
      value (polynomial L (cell (response (cell P h j) t) a l)) d.degree
        (entry (observed F d.degree u) i) := by
  intro V
  have e := responseTable_selected (pool F d.degree L u) P d.coordinates d.support
    hh (le_trans sel hr) sel ht
  refine (observation_at V _ _ _ _ _ _ hl ha).eqTrans ?_
  have f := cell_congr e (.eqRefl a) (.eqRefl l)
  dsimp only [V,ofPool]
  ipra_rw [f] using [TerminalGeneratorProjection.subst_target]
  exact matrix_target F L u _ _ _ _ _ hi ha hl

theorem close_of_pool (C q : PTm 1) (gen : Generated M z)
    (hi : lt i d.degree ∈ theory M z) (hh : lt h d.classes ∈ theory M z)
    (hr : le r d.columns ∈ theory M z) (sel : lt j r ∈ theory M z)
    (ht : lt t (groupSize x) ∈ theory M z) (ha : lt a d.support ∈ theory M z)
    (near : ∀ l, lt l d.coordinates ∈ theory M z →
      distanceBounded (value (polynomial L (cell (response (cell P h j) t) a l)) d.degree
        (entry (observed F d.degree u) i)) (cell C l zero) one q ∈ theory M z) :
    let V := entry (cell (ofPool x d r F u L J P S B).responses h j) t
    close (observations V d.degree i d.coordinates d.support) C d.coordinates a zero one q ∈ theory M z := by
  intro V
  unfold close
  ipra_model_enter gen [l,hl] using [subst_distanceBounded,subst_cell]
  ipra_derive [hi,hh,hr,sel,ht,ha,hl,b := near l hl]
  exact distance_congr (pool_observation x d r F u L J P S B hi hh hr sel ht ha hl).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) b

#print axioms TerminalLatticeSample.matrix_target
#print axioms pool_observation
#print axioms close_of_pool

end OrdinaryInvolutionBounded.TranslatedTable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
