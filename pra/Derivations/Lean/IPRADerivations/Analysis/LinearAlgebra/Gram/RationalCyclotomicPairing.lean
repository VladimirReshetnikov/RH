import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicRotationTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicStar

/-! # The trace pairing on projected powers -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBorderScale (border)
open RationalDeterminantOrder (border_diag_at)
open RationalDivision (subtract subtract_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalNegacyclic (border_off)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_at regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j N a : PTm n}

theorem pairing_rotation (i j : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] rem (j+inverseIndex N (inverseIndex N i+j)) N ≐ rem i N := by
  have swap : Γ ⊢[PRAAx] rem (inverseIndex N (inverseIndex N i+j)) N ≐ rem (inverseIndex N j+i) N := by
    ipra_rw [add_comm (inverseIndex N i) j] using [subst_ap2,subst_inverseIndex]
    exact inverse_difference j i pos
  have e : Γ ⊢[PRAAx] j+(inverseIndex N j+i) ≐ j+i+inverseIndex N j := by ipra_ring
  exact (rem_add_congr pos (.eqRefl _) swap).eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans
    ((rem_add_congr pos (Division.rem_idempotent pos).eqSymm (.eqRefl _)).eqTrans (undo_shift j i pos)))

theorem pairing_residue (i j : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    let N := h+s
    Γ ⊢[PRAAx] rem (j+inverseIndex N (inverseIndex N i+j)) s ≐ rem i s := by
  intro N
  have pos := cycle_pos h hs
  have drop (x : PTm n) := Division.rem_rem_of_mul (x := x) (Common.pos_of_one_le hs) pos
    (period_factor hm)
  exact (drop _).eqSymm.eqTrans ((congrAp2 remF (pairing_rotation i j pos) (.eqRefl _)).eqTrans (drop i))

theorem full_rotation (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    let N := h+s
    Γ ⊢[PRAAx] rotationTrace N (inverseIndex N (inverseIndex N i+j)) ≐ cell (border N h) i j := by
  intro N
  have pos := cycle_pos h hs
  have u := lt_of_lt_of_le hi (le_add_right h s)
  have v := lt_of_lt_of_le hj (le_add_right h s)
  refine (rotation_entry pos (pairing_rotation i j pos)).eqTrans ?_
  ipra_rw [(Division.div_mod_of_lt pos u).andE₂,(Division.div_mod_of_lt pos v).andE₂] using [subst_cell]
  ipra_rcases eq_or_ne i j as same | diff with [hi,hj,u,v]
  · ipra_rw [same] using [subst_cell]
    exact (border_diag_at _ v).eqTrans (border_diag_at _ hj).eqSymm
  exact (border_off _ u v diff).eqTrans (border_off _ hi hj diff).eqSymm

theorem gram_cell (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis h s) (conjugation h s) h) i j ≐
      matTrace (shiftMatrix h s (inverseIndex (h+s) i+j)) h := by
  refine (basisTraceGram_at _ _ _ _ _ hi hj).eqTrans (matTrace_congr_matEq ?_)
  have conj := matEq_trans (regRep_congr_matEq (E := basis h s) (conjugate_col hs hm hi))
    (regular_power _ hs hm)
  exact matEq_trans (matMul_congr_left _ _ _ _ conj)
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_of_eq (basis_at s hj))) (shift_product _ _ hs hm))

theorem gram_entry (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis h s) (conjugation h s) h) i j ≐
      subtract (cell (border (h+s) h) i j) (cell (border s s) (rem i s) (rem j s)) :=
  (gram_cell hs hm hi hj).eqTrans ((shift_trace _ hs hm).eqTrans
    (subtract_congr (full_rotation hs hi hj)
      (rotation_entry (Common.pos_of_one_le hs) (pairing_residue i j hs hm))))

#print axioms gram_entry

end LeanProofs.IPRA.Analysis.RationalCyclotomic
