import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBinaryLayout
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedEvaluations

/-! # An exponential lower bound on a marked dimension

In each of f groups suppose A*B consecutive columns have height h.
If A ≤ h and at least 2B rows remain, assign one bit to each of
these slots. Products of minors compare arbitrary pairs of the
resulting words. The evaluation matrix is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_or_iff block_digit_gap)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianFillingAction (value subst_value columns byGroup value_one_of_factors value_zero_of_factor
  paired height_le marked_evaluation_bound)
open GaussianFillingBlocks (tag diagram dimension_at diagram_heights tag_covers assigned valid)
open GaussianFillingBranch (initial_columns)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (subst_diagramRowValid)
open TerminalFillingProductAction (height)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)

variable {M : PRAModel} {z : M.V} {A B f W h L m D i j : PTm 1}

theorem Layout.comparison (r : Layout M z D A B h m L f W) (gen : Generated M z)
    (hi : lt i (pw two (A*B*f)) ∈ theory M z) (hj : lt j (pw two (A*B*f)) ∈ theory M z) :
    let X := selectors i A B h L W D (f*W)
    let V := byGroup tag (inputs j A B h m f) (f*W) W
    (value D V X (columns D (f*W)) (f*W) ≐ delta i j) ∈ theory M z := by
  intro X V
  rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (eq_or_ne i j)) with eq | ne
  · have one := value_one_of_factors gen (fun t ht => r.matched i ht)
    ipra_derive [eq,one]
    unfold V
    refine Prf.eqTrans ?_ (delta_equal _ _ eq).eqSymm
    ipra_rw [← eq] using [subst_value,GaussianFillingAction.subst_byGroup,subst_inputs]
    exact one
  · obtain ⟨p,a,b,hp,ha,hb,gap⟩ := block_digit_gap (of_derivation .nil Common.one_le_two) hi hj ne
    ipra_derive [ne,hp,ha,hb,gap,width := r.width,e := r.at_test i j hp ha hb]
    exact (value_zero_of_factor (index_lt width hp ha hb)
      (e.eqTrans (delta_unequal _ _ gap))).eqTrans (delta_unequal _ _ ne).eqSymm

theorem dimension (u : PTm 2) (N x : PTm 1) {P K U Z : PTm 1} (gen : Generated M z)
    (fit : le N m ∈ theory M z) (width : le (L+A*B) W ∈ theory M z)
    (head : le A h ∈ theory M z) (room : le (h+two*B) m ∈ theory M z) :
    let D := diagram u f W N m x
    let E := paired tag D (f*W) m W
    (∀ p a b, lt p f ∈ theory M z → lt a A ∈ theory M z → lt b B ∈ theory M z →
      (height (entry D (index L W B p a b)) ≐ h) ∈ theory M z) →
    markedRowsValid E P (f*W) K ∈ theory M z →
    (diagramCertificateBit E P (diagramRadix E (f*W)) (f*W) K U Z ≐ one) ∈ theory M z →
    le (pw two (A*B*f)) K ∈ theory M z := by
  intro D E uniform hp cert
  let k := pw two (A*B*f)
  let X := family A B h L W D (f*W) k
  have r : Layout M z D A B h m L f W :=
    ⟨width,head,room,of_derivation .nil (initial_columns u _ _ _ _ _),
      fun i hi => ipra_fact [hi] => dimension_at u N m x hi,
      fun i hi => ipra_fact [hi,fit] => le_trans (height_le (diagram_heights u f W N m x) hi) fit,
      uniform⟩
  have hd := ipra_fact [fit] => valid u f W x fit
  refine marked_evaluation_bound X k gen hd (of_derivation .nil (tag_covers f W))
    (of_derivation .nil (assigned u f W N m x)) hp cert ?_ ?_
  · intro i hi
    ipra_derive [hi,ok := r.valid i gen]
    unfold X
    ipra_rw [family_at A B h L W D (f*W) hi] using [subst_diagramRowValid]
    exact ok
  · intro j hj
    refine ⟨inputs j A B h m f,?_⟩
    intro i hi
    ipra_derive [hi,e := r.comparison gen hi hj]
    unfold X
    ipra_rw [family_at A B h L W D (f*W) hi] using [subst_value]
    exact e

#print axioms Layout.comparison
#print axioms dimension

end LeanProofs.IPRA.Analysis.GaussianFillingBinary
