import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabels

/-! # Simultaneous substitutions on independent matrix variables

Multiplying the evaluation of each group by a square matrix gives a
single new assignment, even when several diagram columns share that
group. Thus the induced filling operator takes samples to samples. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields scalarDot subst_scalarDot)
open GaussianRationalRightMapRank (right_map_cell)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (same_shape_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)
open TerminalNullFrame.MinorSubst (evaluation subst_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y k i j p : PTm n} {g : PTm 2}

private def evaluationBody : PTm 2 :=
  let u := sndT (var 1)
  evaluation (sndT u) (entry (fstT (var 1)) (var 0)) (dimension (entry (fstT u) (var 0)))

def groupEvaluations (E w M : PTm n) :=
  sequence evaluationBody M (pairT (coordinateMatrices (var 0) E M zero) (pairT E w))

def updateLabels (E A w M : PTm n) :=
  labelValues E (composition E A (groupEvaluations E w M) M) M

ipra_subst [groupEvaluations,updateLabels]

theorem groupEvaluations_at (E w : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (groupEvaluations E w M) p ≐
      evaluation w (entry (coordinateMatrices (var 0) E M zero) p) (dimension (entry E p)) := by
  ipra_seq hp [evaluationBody,subst_evaluation,subst_entry,subst_dimension]

theorem labelled_group (w : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (matrices (labelled g D E d M y) w d) k ≐
      entry (groupEvaluations E w M) (inst2 g k y) := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have a : Γ ⊢[PRAAx] scalarFields (fstT (entry (labelled g D E d M y) k)) 0 ≐
      entry (coordinateLabels g E d M y) k :=
    field_at D (coordinateLabels g E d M y) zero (columns D d) (columns D d) 0 hk
  have m := (same_shape_at _ _ _ _ (labelled_shape g D E d M y) hk).andE₁.eqTrans
    (assigned_dimension_at h hk)
  refine (matrices_at _ _ _ _ hk).eqTrans (Prf.eqTrans ?_ (groupEvaluations_at E w hp).eqSymm)
  ipra_congr! with [a.eqTrans (byGroup_at g _ y hk),m] using [subst_evaluation]

theorem updateLabels_at (A w : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    Γ ⊢[PRAAx] entry (updateLabels E A w M) (coordinateIndex E p i j) ≐
      scalarDot (entry A p) (entry (groupEvaluations E w M) p) (dimension (entry E p)) i j := by
  refine (labelValues_at _ hp hi hj).eqTrans ?_
  ipra_rw [composition_at E A (groupEvaluations E w M) hp] using [subst_cell]
  exact right_map_cell _ _ _ _ _ _ _ hi hj

theorem labelled_update_at (A w : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry (labelled g D E d M y) k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry (labelled g D E d M y) k))) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] entry (updateLabels E A w M) (cell (scalarFields (fstT (entry L k)) 0) i j) ≐
      scalarDot (entry (byGroup g A d y) k) (entry (matrices L w d) k) (dimension (entry L k)) i j := by
  intro L
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have s := (same_shape_at _ _ _ _ (labelled_shape g D E d M y) hk).andE₁
  have m := s.eqTrans (assigned_dimension_at h hk)
  have e := labelled_at c h hk (lt_congr (.eqRefl i) s hi) (lt_congr (.eqRefl j) s hj)
  refine (entry_congr (.eqRefl _) e).eqTrans ((updateLabels_at A w hp
    (lt_congr (.eqRefl _) m hi) (lt_congr (.eqRefl _) m hj)).eqTrans ?_)
  ipra_rw [byGroup_at g A y hk,labelled_group w c h hk,m] using [subst_scalarDot]

theorem labelled_updates (A w : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] updates (labelled g D E d M y) (byGroup g A d y) w (updateLabels E A w M) d := by
  unfold updates labelUpdate updatedTable updatedRow
  ipra_enter [hk,hi,hj] with [c,h] using [subst_covers,subst_assignedDimensions,subst_labelled,
    subst_byGroup,subst_updateLabels,subst_dimension,subst_entry,subst_cell,subst_scalarFields,
    subst_matrices,subst_scalarDot]
  exact labelled_update_at _ _ c h hk hi hj

theorem labelled_samples_update (A w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] scalarDot (operator L (byGroup g A d y) d) (samples L w d) (retainedFillingCount L d) i zero ≐
      cell (samples L (updateLabels E A w M) d) i zero :=
  samples_update (labelled_valid g E M y hd) (labelled_updates A w c h)
    (lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi)

#print axioms subst_groupEvaluations
#print axioms subst_updateLabels
#print axioms groupEvaluations_at
#print axioms labelled_group
#print axioms updateLabels_at
#print axioms labelled_update_at
#print axioms labelled_updates
#print axioms labelled_samples_update

end LeanProofs.IPRA.Analysis.GaussianFillingAction
