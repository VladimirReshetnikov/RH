import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularPoint

/-! A sum supported modulo q on the first coordinate
reduces to that term. Apply this twice to the actual quadratic
box evaluator at the packed point p·e₀. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborBox (base subst_base vector subst_vector edge subst_edge
  dotBody dot_at outerBody outer_at quadratic subst_quadratic residue_body_at subst_packing)
open SpreadNeighborScalar (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

theorem first (F : PTm 2) (x q d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] lt zero d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶ neg (zero ≐ var 0) ⟶
      rem (inst2 F (var 0) (Syn.shift x)) (Syn.shift q) ≐ zero)) :
    Γ ⊢[PRAAx] rem (ap2 (sumF F) d x) q ≐ rem (inst2 F zero x) q := by
  refine (rem_sum_congr F (dB F) x (pairT zero x) d (Common.pos_of_one_le hq) ?_).eqTrans
    (congrAp2 remF (sum_delta F hd) (.eqRefl _))
  ipra_enter [hi]
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair]
  have s := h.allOpen.wk.impE hi
  ipra_rcases eq_or_ne zero (var 0 : PTm (n+1)) as e | e with [s]
  · ipra_rw [eqb_of_eq e,one_mul]
  · ipra_rw [eqb_of_ne e,zero_mul,rem_zero]
    exact s.impE e

theorem vanishes (d p q i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i d)
    (off : Γ ⊢[PRAAx] neg (zero ≐ i)) :
    Γ ⊢[PRAAx] rem (SpreadNeighborBox.coordinate p q (witness d p) i) q ≐ rem zero q :=
  (centered _ _ _ _ hq hi).eqTrans
    (congrAp2 remF (mul_eq_zero_of_left (eqb_of_ne off)) (.eqRefl _))

theorem at_origin (d p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] lt zero d) :
    Γ ⊢[PRAAx] rem (SpreadNeighborBox.coordinate p q (witness d p) zero) q ≐ rem p q :=
  (centered _ _ _ _ hq hd).eqTrans (congrAp2 remF
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _))

theorem dot_zero (T d p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] lt zero d) :
    Γ ⊢[PRAAx] rem (SpreadNeighborBox.linear T d p q (witness d p) zero) q ≐
      rem (residue (cell T zero zero) q*p) q := by
  refine (first dotBody _ _ _ hq hd ?_).eqTrans ?_
  · ipra_enter [hi,off] with [hq] using [SpreadNeighborBox.subst_data,subst_witness]
    ipra_rw [dot_at]
    exact (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _) (vanishes _ _ _ _ hq hi off)).eqTrans
      ((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _))
  · ipra_rw [dot_at]
    exact rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _) (at_origin _ _ _ hq hd)

theorem evaluate (T d p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] lt zero d) :
    Γ ⊢[PRAAx] rem (quadratic T d p q (witness d p)) q ≐
      rem (p*(residue (cell T zero zero) q*p)) q := by
  refine (first SpreadNeighborBox.outerBody _ _ _ hq hd ?_).eqTrans ?_
  · ipra_enter [hi,off] with [hq] using [SpreadNeighborBox.subst_data,subst_witness]
    ipra_rw [SpreadNeighborBox.outer_at]
    exact (rem_mul_congr (Common.pos_of_one_le hq) (vanishes _ _ _ _ hq hi off) (.eqRefl _)).eqTrans
      ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _))
  · ipra_rw [outer_at]
    exact rem_mul_congr (Common.pos_of_one_le hq) (at_origin _ _ _ hq hd) (dot_zero _ _ _ _ hq hd)

end Regular

#print axioms Regular.evaluate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
