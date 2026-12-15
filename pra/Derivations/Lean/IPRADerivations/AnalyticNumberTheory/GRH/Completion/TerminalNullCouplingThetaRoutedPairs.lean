import IPRADerivations.Algebra.FiniteSeries.MatrixForms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectAtom

/-! Each occurrence in the routed sum pairs a powered source variable
with one copy of its target. Graded addresses add even beyond the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open MinorSubst (volume subst_volume)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries
  (packedVariable subst_packedVariable packed_variable_pair)

def routedPairsData (p d Q b m T e I : PTm n) :=
  pairT (pairT (pairT p I) (pairT d (volume Q b m))) (pairT (pairT (b*m) T) e)
ipra_subst routedPairsData [subst_volume]

def routedPairBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let c := sndT (fstT (var 1))
  let t := fstT (sndT (var 1))
  let p := fstT a
  let I := sndT a
  let N := wordLength (fstT c) (sndT c)
  let z := packedVariable p I (fstT c) (sndT c)
  jetMul p I zero zero N (jetPower p I zero zero N (z (var 0)) (pw p (sndT (sndT (var 1)))))
    (z (routedIndex (fstT t) (sndT t) (var 0)))

theorem routed_pair_at (p d Q b m T e I u : PTm n) :
    let L := volume Q b m
    let N := wordLength d L
    Γ ⊢[PRAAx] inst2 routedPairBody u (routedPairsData p d Q b m T e I) ≐
      jetMul p I zero zero N (jetPower p I zero zero N (packedVariable p I d L u) (pw p e))
        (packedVariable p I d L (routedIndex (b*m) T u)) := by
  ipra_eval [routedPairBody,routedPairsData,subst_jetMul,subst_wordLength,subst_jetPower,
    subst_packedVariable,pw,subst_routedIndex]

theorem routed_sum_pairs (p d Q b m T e I : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) :
    let L := volume Q b m
    Γ ⊢[PRAAx] routedSum p d Q b m T e I ≐
      jetSum routedPairBody p I (wordLength d L) L (routedPairsData p d Q b m T e I) := by
  dsimp only
  unfold routedSum degreeList
  ipra_rw [gamma_words_count] using [subst_evalOccurrences]
  unfold evalOccurrences
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] with [hp,hI] using [subst_routedPairsData,subst_volume,subst_wordLength,
    subst_occurrenceData,subst_listData,subst_gammaWords,subst_unit,subst_monicPacket,pw]
  ipra_scope u sh Δ shifting [p,I,d,Q,b,m,T,e]
  refine (occurrence_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (routed_pair_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (packed_variable_pair _ _ _ _ _ _ _ hp hI).eqSymm
  refine jet_monomial_congr _ _ _ ?_ ?_
  · refine (degree_address_at _ _ _ _ _ _ _ _).eqTrans ?_
    ipra_rw [gamma_words_exponent _ _ _ _ _ _ _ hu] using [subst_wordIndex]
  · have hR := pw_one_le (le_trans Common.one_le_two hp) I'
    refine (list_vector_at _ _ _ _ _ _ _ _).eqTrans ?_
    exact (monic_unit_action p' I' zero zero _ hp hI hR).eqSymm.eqTrans
      (monic_residue_unit_square _ _ _ _ hp hI hR)

#print axioms subst_routedPairsData
#print axioms routed_pair_at
#print axioms routed_sum_pairs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
