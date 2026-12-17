import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramOrder

/-! # Read the same cleared index for every term of the two scans

Store the level power in the common input of the individual term
programs. Neither the output nor the term number affects this field. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open MomentParameters (rowValues shared shared_at readField readField_at)
open RationalMatrixFamilies.PairScan (parameters)
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def Cut.fixedIndex (c : Cut 2) := {c with index := fstT (sndT (var 1))}

namespace TraceDiagram

def termInput (N f y : PTm n) := pairT (pw N (two*f)) y

def fixedIndices (r : PairRow n) :=
  let i := pw r.N (two*r.f)
  r.x.cut.index ≐ i ⋏ r.y.cut.index ≐ i

theorem read_indices (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (w M B H m z y v cfg k f level N x : PTm n) :
    let u := parameters M B H m z (termInput N f y) v cfg (rowValues k f level N x)
    let r := (d.output mix c.fixedIndex K).read w u
    Γ ⊢[PRAAx] fixedIndices r := by
  intro u r
  have dim : Γ ⊢[PRAAx] r.f ≐ f :=
    read_count d mix c.fixedIndex K w M B H m z (termInput N f y) v cfg k f level N x
  have hn : Γ ⊢[PRAAx] r.N ≐ N := by
    change Γ ⊢[PRAAx] inst2 (sndT (sndT shared)) w u ≐ N
    have eq := shared_at (Γ := Γ) w M B H m z (termInput N f y) v cfg k f level N x
    simpa only [inst2,subst_sndT] using
      (congrSnd ((congrSnd eq).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)
  have read (side : PTm 2) : Γ ⊢[PRAAx] inst2 (readField K side c.fixedIndex.index) w u ≐
      pw r.N (two*r.f) := by
    refine Prf.eqTrans (readField_at K side c.fixedIndex.index w M B H m z (termInput N f y) v
      (pairT cfg (rowValues k f level N x))) ?_
    simp only [Cut.fixedIndex,inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    unfold termInput
    ipra_pair_simp
    ipra_rw [hn,dim]
  exact .andI (read (row K)) (read (col K))

def indexRows (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) (J u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ fixedIndices ((d.output mix c K).read (var 0) (Syn.shift u)))

theorem fixed_indices (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (J M B H m z y v cfg k f level N x : PTm n) :
    let u := parameters M B H m z (termInput N f y) v cfg (rowValues k f level N x)
    Γ ⊢[PRAAx] d.indexRows mix c.fixedIndex K J u := by
  dsimp only [indexRows]
  ipra_enter [hw] using [rowValues,termInput]
  exact read_indices d mix c K _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms fixed_indices

end TraceDiagram
end LeanProofs.IPRA.Analysis.PairedDiscriminants
