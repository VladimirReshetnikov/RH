import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePathMatrices
import IPRADerivations.Combinatorics.RepeatedSupportMatch

/-! # Reversing steps with stabilizer labels

A return move j → k carries one of the stabilizer labels at k. A forward
move k → j carries one of the labels at j. A bijection of these decorated
choices gives the cross-multiplied balance equation for the two counts. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.RepeatedSupport
open LeanProofs.IPRA.Foundations.NaturalHistogram (routed fiber subst_fiber)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G r h s : PTm 2} {p t i j k x z v m : PTm n}

def forwardCount (r : PTm 2) (p t i x k : PTm n) :=
  fiber formBit r (pw p t) (formData p t i) x k

def edgeMatch (F G r h s : PTm 2) (p t i j k x z v : PTm n) :=
  matching F G (rowB (routed rowIncidence h)) (rowB (routed formBit r))
    (inst2 s k v) (inst2 s j v) (pw p t) (pw p t)
    (pairT k (pairT (rowIncidenceData p t (coordinateRow p t i)) (pairT j z)))
    (pairT j (pairT (formData p t i) (pairT k x)))

def edgeRow (F G r h s : PTm 2) (p t i m j x z v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    edgeMatch F G r h s (Syn.shift p) (Syn.shift t) (Syn.shift i) (Syn.shift j) (var 0)
      (Syn.shift x) (Syn.shift z) (Syn.shift v))

def edgeReversal (F G r h s : PTm 2) (p t i m x z v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    edgeRow F G r h s (Syn.shift p) (Syn.shift t) (Syn.shift i) (Syn.shift m) (var 0)
      (Syn.shift x) (Syn.shift z) (Syn.shift v))

ipra_subst forwardCount [subst_fiber,subst_formData]
ipra_subst edgeMatch [subst_matching,subst_inst2,subst_rowIncidenceData,subst_coordinateRow,subst_formData]
ipra_subst edgeRow [Syn.subst_shift,Syn.shift_subst,subst_edgeMatch]
ipra_subst edgeReversal [Syn.subst_shift,Syn.shift_subst,subst_edgeRow]

theorem formBit_bits (p t i : PTm n) :
    Γ ⊢[PRAAx] bits formBit (pw p t) (formData p t i) := by
  unfold bits
  ipra_enter [_hu] using [subst_formData,subst_inst2]
  exact le_congr (formBit_at _ _ _ _).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)

theorem rowIncidence_bits (p t U : PTm n) :
    Γ ⊢[PRAAx] bits rowIncidence (pw p t) (rowIncidenceData p t U) := by
  unfold bits
  ipra_enter [_hz] using [subst_rowIncidenceData,subst_inst2]
  exact le_congr (rowIncidence_at _ _ _ _).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)

theorem edgeReversal_at (rev : Γ ⊢[PRAAx] edgeReversal F G r h s p t i m x z v)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] edgeMatch F G r h s p t i j k x z v := by
  have row : Γ ⊢[PRAAx] edgeRow F G r h s p t i m j x z v := by
    ipra_elim rev at j with [hj] using [edgeReversal,subst_edgeRow]
  ipra_elim row at k with [hk] using [edgeRow,subst_edgeMatch]

theorem reversed_counts (hp : Γ ⊢[PRAAx] le one p)
    (rev : Γ ⊢[PRAAx] edgeReversal F G r h s p t i m x z v)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] returnCount h p t i (pairT j z) k * inst2 s k v ≐
      forwardCount r p t i (pairT k x) j * inst2 s j v :=
  matching_fibers (pw_one_le hp t) (pw_one_le hp t) (rowIncidence_bits _ _ _) (formBit_bits _ _ _)
    (edgeReversal_at rev hj hk)

#print axioms formBit_bits
#print axioms rowIncidence_bits
#print axioms edgeReversal_at
#print axioms reversed_counts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
