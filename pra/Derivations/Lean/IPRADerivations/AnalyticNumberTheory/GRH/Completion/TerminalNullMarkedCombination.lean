import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedCoordinate

/-! At a fixed exponent, the scalar sum over rows can be reduced before
or after multiplying the weights by the signed coefficients. In particular
the input weights do not have to be canonical residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedCoordinate coordinateBody coordinate_body_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_combo (w f : PTm 2) (q A B N j x l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 w (var 0) (Syn.shift x) ≐ entry (Syn.shift A) (var 0)) ⋏
      (entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift l) ≐
        rem (integerLift (Syn.shift q) (cell (Syn.shift B) (var 0) (Syn.shift j))) (Syn.shift q)))) :
    Γ ⊢[PRAAx] weightedCoordinate w f q N x l ≐ rem (comboCoefficient q A B N j) q := by
  apply rem_sum_congr (coordinateBody w f) comboBody _ _ N (Common.pos_of_one_le hq)
  ipra_enter [hi] with [hq] using [subst_comboData]
  ipra_scope i sh Δ shifting [q,A,B,j,x,l]
  have read := h.allOpen.wk.impE hi
  have pos := Common.pos_of_one_le hq
  refine (congrAp2 remF (coordinate_body_at w f x' i l') (.eqRefl q')).eqTrans ?_
  refine .eqTrans ?_ (congrAp2 remF (combo_body_at q' A' B' j' i) (.eqRefl q')).eqSymm
  exact rem_mul_congr pos ((congrAp2 remF read.andE₁ (.eqRefl q')).eqTrans
    (rem_rem' _ pos).eqSymm) (rem_eq_of_eq_rem pos read.andE₂)

theorem weighted_off (w f : PTm 2) (q N x l : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift l) ≐ zero)) :
    Γ ⊢[PRAAx] weightedCoordinate w f q N x l ≐ zero := by
  refine (congrAp2 remF (sum_zero_of_bounded (coordinateBody w f) _ _ ?_) (.eqRefl q)).eqTrans
    (rem_zero _)
  ipra_enter [hi]
  exact (coordinate_body_at w f _ _ _).eqTrans (mul_eq_zero_of_right (h.allOpen.wk.impE hi))

def rowCombination (w f : PTm 2) (p F S H J b v A B N L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 w (var 0) (Syn.shift x) ≐ entry (Syn.shift A) (var 0)) ⋏
    (inst2 f (var 0) (Syn.shift x) ≐ evaluateRow (Syn.shift p) (Syn.shift F) (Syn.shift S)
      (Syn.shift H) (Syn.shift J) (Syn.shift b) (Syn.shift v) (Syn.shift B) (Syn.shift N) (Syn.shift L) (var 0)))
ipra_subst rowCombination [Syn.subst_shift,Syn.shift_subst,subst_evaluateRow]

theorem row_combination_at (w f : PTm 2) (p F S H J b v A B N L x i : PTm n)
    (rows : Γ ⊢[PRAAx] rowCombination w f p F S H J b v A B N L x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] (inst2 w i x ≐ entry A i) ⋏ (inst2 f i x ≐ evaluateRow p F S H J b v B N L i) := by
  ipra_elim rows at i with [hi] using [rowCombination,subst_inst2,subst_evaluateRow,subst_entry]

#print axioms weighted_combo
#print axioms weighted_off
#print axioms row_combination_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
