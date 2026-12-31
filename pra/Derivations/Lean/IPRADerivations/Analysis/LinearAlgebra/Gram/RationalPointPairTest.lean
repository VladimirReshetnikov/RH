import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPointTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportSearch

/-! # A comparison independent of the length of the table

Reject invalid rows, including on the diagonal. For two valid rows
search for a rational transport using only their own supports. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowTest (L V : PTm 2) (E a C U h i z : PTm n) :=
  let t := inst2 V i z
  isometricPointTest L E a (basisTraceGram E C h) U h (fstT t) (sndT t)

ipra_subst rowTest [subst_isometricPointTest,subst_basisTraceGram,subst_inst2,subst_fstT,subst_sndT]

def pairTest (F : TransportLevel) (L V : PTm 2) (E a C U h K c w i j z : PTm n) :=
  let D := pairCutoff V i j z
  let t := paddedArg E C U h K z D
  (rowTest L V E a C U h i z + rowTest L V E a C U h j z) +
    miss F (paddedRows L V) E a (basisTraceGram E C h) U h D c w (t i) (t j)

ipra_subst pairTest [subst_rowTest,subst_miss,subst_basisTraceGram,subst_pairCutoff,subst_paddedArg]

variable {F : TransportLevel} {L V : PTm 2} {E a C U h K c w i j z N : PTm n}

theorem pairTest_rows (hit : Γ ⊢[PRAAx] pairTest F L V E a C U h K c w i j z ≐ zero) :
    Γ ⊢[PRAAx] rowTest L V E a C U h i z ≐ zero ⋏ rowTest L V E a C U h j z ≐ zero := by
  unfold pairTest at hit
  have both := add_eq_zero_left hit
  exact .andI (add_eq_zero_left both) (add_eq_zero_right both)

theorem pairTest_iff (F : TransportLevel) (K c : PTm n)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (ai : Γ ⊢[PRAAx] rowTest L V E a C U h i z ≐ zero)
    (aj : Γ ⊢[PRAAx] rowTest L V E a C U h j z ≐ zero) :
    Γ ⊢[PRAAx] Fm.iff (pairTest F L V E a C U h K c w i j z ≐ zero)
      (pairEquivalent F L V E a (basisTraceGram E C h) C U h K c i j z) := by
  have valid := pair_isometric L V C K i j z b.andE₂.andE₁.andE₁
    ((isometricPointTest_iff L E a _ U h _ _).iffMp ai)
    ((isometricPointTest_iff L E a _ U h _ _).iffMp aj)
  refine Prf.iffTrans ?_ (test_iff F E a c b.andE₂.andE₂.andE₂.andE₂.andE₂ tr
    (valid_point valid.andE₁) (valid_point valid.andE₂))
  unfold pairTest
  refine .iffI (.impI (add_eq_zero_right .hyp0)) (.impI ?_)
  have e := (congrAdd ai aj).eqTrans (zero_add zero)
  exact (congrAdd e.wk .hyp0).eqTrans (zero_add zero)

theorem pairTest_table (F : TransportLevel) (K c : PTm n)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ai : Γ ⊢[PRAAx] rowTest L V E a C U h i z ≐ zero)
    (aj : Γ ⊢[PRAAx] rowTest L V E a C U h j z ≐ zero) :
    let D := familyCutoff L V N E C U h K z
    let t := paddedArg E C U h K z D
    Γ ⊢[PRAAx] Fm.iff (pairTest F L V E a C U h K c w i j z ≐ zero)
      (equivalentAt F (paddedRows L V) E a (basisTraceGram E C h) U h D c (t i) (t j)) :=
  (pairTest_iff F K c b tr ai aj).iffTrans (pair_family_iff F L V E a _ C U h K c z hi hj)

#print axioms subst_rowTest
#print axioms subst_pairTest
#print axioms pairTest_rows
#print axioms pairTest_iff
#print axioms pairTest_table

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
