import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEvaluations
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedMap
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedTransfer

/-! # Testing the dimension of a paired marking

The flag vector uses one input per group. Transport its projection
identity to the paired labels and recover its marked coordinates.
Consequently a family of coordinate evaluations on the original
diagram bounds the number of marks in any certified paired basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianFillingBlocks (groups)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (identityMatrix markedRowsValid)
open TerminalFillingDiagramRows (diagramRowValid)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)

variable {g : PTm 2}

theorem paired_reconstruction {n : ℕ} {Γ : List (Fm PTm n)} {D d M R y P N U Z : PTm n}
    (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    let E := paired g D d R y
    let b := retainedFillingCount D d
    let V := vector D (byGroup g W d y) d
    (Γ ⊢[PRAAx] markedRowsValid E P d N) →
    (Γ ⊢[PRAAx] diagramCertificateBit E P (diagramRadix E d) d N U Z ≐ one) →
    (Γ ⊢[PRAAx] same (rightMap (markedColumns E d N Z) (rightMap (identityMatrix E P d N) V N b one)
      b N one) V b one) := by
  intro E b V hp cert
  have fixed := paired_fixed_image hd c a (orbit_fixed W hd c a)
  unfold b
  ipra_rw [← paired_count g D d R y] using [subst_same,subst_rightMap]
  refine marked_reconstruction (paired_valid g R y hd) hp cert ?_
  ipra_rw [paired_count g D d R y] using [subst_same,subst_rightMap]
  exact fixed

theorem marked_evaluation_bound {T : PRAModel} {z : T.V} {D d M R y P N U Z : PTm 1}
    (X k : PTm 1) (gen : Generated T z) (hd : fillingValid D d ∈ theory T z)
    (c : covers g d M y ∈ theory T z) (a : assignedDimensions g D (groups M R) d y ∈ theory T z) :
    let E := paired g D d R y
    markedRowsValid E P d N ∈ theory T z →
    (diagramCertificateBit E P (diagramRadix E d) d N U Z ≐ one) ∈ theory T z →
    (∀ i, lt i k ∈ theory T z → diagramRowValid D (entry X i) d ∈ theory T z) →
    (∀ j, lt j k ∈ theory T z → ∃ W, ∀ i, lt i k ∈ theory T z →
      (value D (byGroup g W d y) (entry X i) (columns D d) d ≐ delta i j) ∈ theory T z) →
    le k N ∈ theory T z := by
  intro E hp cert valid hit
  refine evaluation_bound (markedColumns E d N Z) X N k gen hd valid ?_
  intro j hj
  obtain ⟨W,test⟩ := hit j hj
  have e := ipra_fact [hd,c,a,hp,cert] => paired_reconstruction W hd c a hp cert
  exact ⟨byGroup g W d y,_,e,test⟩

#print axioms paired_reconstruction
#print axioms marked_evaluation_bound

end LeanProofs.IPRA.Analysis.GaussianFillingAction
