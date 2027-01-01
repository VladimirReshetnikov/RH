import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBinaryTests
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom

/-! # Validity and values of binary selectors on a diagram

The tests require a rectangle of slots of height h in each block,
with enough space below h for the two rows representing each bit.
The remaining slots may have arbitrary heights within the ambient
dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianBinaryCorner (testRow testRow_lt matrix subst_matrix bit)
open GaussianFillingAction (byGroup columns initialFilling initialFilling_at factor subst_factor
  principal_factor binary_factor)
open GaussianFillingBlocks (tag)
open GaussianInitialSelectors (initialRows subst_initialRows initial_in replaced_in)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalSyntheticDivision (qone)
open TerminalFillingDiagramRows (diagramRowValid)
open TerminalFillingMinorAction (selectionIn subst_selectionIn)
open TerminalFillingProductAction (dimension height subst_dimension subst_height)

variable {M : PRAModel} {z : M.V} {D A B h m L f W : PTm 1}

structure Layout (M : PRAModel) (z : M.V) (D A B h m L f W : PTm 1) : Prop where
  width : le (L+A*B) W ∈ theory M z
  head : le A h ∈ theory M z
  room : le (h+two*B) m ∈ theory M z
  initial : (columns D (f*W) ≐ initialFilling D (f*W)) ∈ theory M z
  dim : ∀ i, lt i (f*W) ∈ theory M z → (dimension (entry D i) ≐ m) ∈ theory M z
  fit : ∀ i, lt i (f*W) ∈ theory M z → le (height (entry D i)) m ∈ theory M z
  uniform : ∀ p a b, lt p f ∈ theory M z → lt a A ∈ theory M z → lt b B ∈ theory M z →
    (height (entry D (index L W B p a b)) ≐ h) ∈ theory M z

namespace Layout

variable (r : Layout M z D A B h m L f W)
include r

theorem column {i : PTm 1} (hi : lt i (f*W) ∈ theory M z) :
    (entry (columns D (f*W)) i ≐ initialRows (height (entry D i))) ∈ theory M z := by
  ipra_derive [hi,e := r.initial]
  exact (entry_congr e (.eqRefl _)).eqTrans (initialFilling_at _ hi)

theorem valid (u : PTm 1) (gen : Generated M z) :
    diagramRowValid D (selectors u A B h L W D (f*W)) (f*W) ∈ theory M z := by
  unfold diagramRowValid
  ipra_model_enter gen [i,hi] using [subst_selectionIn,subst_height,subst_dimension,subst_entry]
  rcases classify u A B h L D hi with outside | ⟨p,a,b,hp,ha,hb,eq⟩
  · ipra_derive [outside,dim := r.dim _ hi,fit := r.fit _ hi]
    ipra_rw [outside,dim] using [subst_selectionIn]
    exact initial_in _ _ fit
  · ipra_derive [hp,ha,hb,eq,dim := r.dim _ hi,e := r.uniform p a b hp ha hb,
      room := r.room,head := r.head,width := r.width]
    have hs := lt_of_lt_of_le ha head
    ipra_rw [dim,eq,e,selector_test u h D width hp ha hb] using [subst_selectionIn,subst_height,subst_entry]
    exact replaced_in _ _ _ _ (le_trans (le_add_right _ _) room) hs (testRow_lt u _ hb room)

theorem at_test (u w : PTm 1) {p a b : PTm 1}
    (hp : lt p f ∈ theory M z) (ha : lt a A ∈ theory M z) (hb : lt b B ∈ theory M z) :
    let t := index L W B p a b
    let V := byGroup tag (inputs w A B h m f) (f*W) W
    let X := selectors u A B h L W D (f*W)
    (factor D V X (columns D (f*W)) t ≐ delta (bit u (A*B*p) B a b) (bit w (A*B*p) B a b)) ∈
      theory M z := by
  intro t V X
  have hi := ipra_fact [hp,ha,hb,width := r.width] => index_lt width hp ha hb
  ipra_derive [hp,ha,hb,hi,dim := r.dim _ hi,col := r.column hi,e := r.uniform p a b hp ha hb,
    room := r.room,head := r.head,width := r.width]
  have v := group_at w A B h m hi
  ipra_rw [(group_index p width ha hb).andE₁] at v using [subst_matrix]
  ipra_rw [e] at col using [subst_initialRows]
  exact binary_factor dim e room v (selector_test u h D width hp ha hb) col (lt_of_lt_of_le ha head) hb

theorem matched (u : PTm 1) {i : PTm 1} (hi : lt i (f*W) ∈ theory M z) :
    let V := byGroup tag (inputs u A B h m f) (f*W) W
    let X := selectors u A B h L W D (f*W)
    (factor D V X (columns D (f*W)) i ≐ qone) ∈ theory M z := by
  intro V X
  rcases classify u A B h L D hi with outside | ⟨p,a,b,hp,ha,hb,eq⟩
  · ipra_derive [hi,outside,dim := r.dim _ hi,fit := r.fit _ hi,col := r.column hi]
    exact principal_factor dim (.eqRefl _) fit (group_at u A B h m hi) outside col
  · ipra_derive [eq,e := r.at_test u u hp ha hb]
    ipra_rw [eq] using [subst_factor]
    exact e.eqTrans (delta_equal _ _ (.eqRefl _))

#print axioms column
#print axioms valid
#print axioms at_test
#print axioms matched

end Layout
end LeanProofs.IPRA.Analysis.GaussianFillingBinary
