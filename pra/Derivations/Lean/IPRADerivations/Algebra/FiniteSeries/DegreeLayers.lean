import IPRADerivations.Algebra.FiniteSeries.WordDegreeAdd

/-! # Assemble a packed series from a family indexed by homogeneous degree

At address i the program reads the i-th coefficient of the table
specified by the degree of i. A uniform support bound on the family
passes to the assembled series. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def layerBody (f : PTm 2) : PTm 2 :=
  entry (inst2 f (quo (var 0) (fstT (var 1))) (sndT (var 1))) (var 0)

def degreeLayers (f : PTm 2) (d U x : PTm n) :=
  sequence (layerBody f) (wordLength d U) (pairT (wordBlock d U) x)
omit [Coefficients] in
ipra_subst degreeLayers [subst_sequence,subst_wordLength,subst_wordBlock]

omit [Coefficients] in
theorem degree_layer_at (f : PTm 2) (d U x i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (degreeLayers f d U x) i ≐ entry (inst2 f (quo i (wordBlock d U)) x) i := by
  refine (sequence_decode (layerBody f) hi).eqTrans ?_
  ipra_eval [layerBody,subst_entry,subst_inst2,quo]
  exact entry_congr (congrInst2 f (congrAp2 quoF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)) (.eqRefl _)

def layersSupported (f : PTm 2) (d U q F x : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶
      jetSupport wordMask (pairT (Syn.shift d) (Syn.shift U)) (Syn.shift q) (Syn.shift F)
        (wordLength (Syn.shift d) (Syn.shift U)) (inst2 f (var 0) (Syn.shift x)))
omit [Coefficients] in
ipra_subst layersSupported [subst_wordLength,subst_inst2,subst_jetSupport,Syn.shift_subst,Syn.subst_shift]

theorem degree_layers_support (f : PTm 2) (d U q F x : PTm n)
    (supp : Γ ⊢[PRAAx] layersSupported f d U q F x) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) (degreeLayers f d U x) := by
  unfold jetSupport
  ipra_enter [hi,out] with [supp] using [subst_degreeLayers,subst_wordLength,subst_inst2,subst_layersSupported]
  ipra_scope i sh Δ shifting [d,U]
  have hd := word_degree_le d' U' i hi
  refine (degree_layer_at _ _ _ _ _ hi).eqTrans ?_
  unfold layersSupported at supp
  ipra_specialize supp at (quo i (wordBlock d' U')) as active with [hd]
    using [subst_wordLength,subst_inst2,subst_jetSupport]
  exact jet_support_at _ _ _ _ _ _ _ active hi out

#print axioms degree_layer_at
#print axioms degree_layers_support

end LeanProofs.IPRA.Algebra.FiniteSeries
