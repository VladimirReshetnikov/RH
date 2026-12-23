import IPRADerivations.Algebra.FiniteSeries.MonicMultiplicationRows
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Core.PredecessorBounds

/-! # Computing the rows of multiplication by the monic generator

Below the last column, the generator shifts each basis vector one
place to the right. The last column subtracts the lower coefficients
of the monic relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def readEntry : PTm 2 := entry (var 1) (var 0)

private theorem read_entry_at (V i : PTm n) :
    Γ ⊢[PRAAx] inst2 readEntry i V ≐ entry V i := by
  ipra_eval [readEntry,subst_entry]

private theorem cancel_last (q x t a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rem (a+b) q ≐ zero) :
    Γ ⊢[PRAAx] rem (rem (x + t*b) q + a*t) q ≐ rem x q := by
  have pos := Common.pos_of_one_le hq
  have e : Γ ⊢[PRAAx] x + t*b + a*t ≐ x + (a+b)*t := by ipra_ring
  refine (rem_add_congr pos (rem_rem' _ pos) (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF e (.eqRefl q)).eqTrans ?_
  refine (rem_add_congr pos (.eqRefl _) (rem_mul_congr pos (h.eqTrans (rem_zero q).eqSymm)
    (.eqRefl _))).eqTrans ?_
  exact congrAp2 remF (by ipra_ring) (.eqRefl q)

variable [Coefficients] [MonicCoefficients]

theorem generator_times_basis (q D R S j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] coeffMul q D R S (basis q D one) (basis q D j) ≐
      coeffPower q D R S (basis q D one) (succ j) := by
  refine (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq)
    (le_trans Common.one_le_two hD)).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (generator_power _ _ _ _ _ hq hD hR hj).eqSymm
    (.eqRefl _)).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm

private theorem initial_columns (q D R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt (succ i) D) :
    Γ ⊢[PRAAx] ap2 (sumF multiplicationRow) (pred D)
      (crossData q D R S (basis q D one) V (succ i)) ≐ entry V i := by
  have low : Γ ⊢[PRAAx] lt i (pred D) := Common.le_pred_of_lt hi
  have last := Common.pred_lt (Common.pos_of_one_le (le_trans Common.one_le_two hD))
  refine Prf.eqTrans ?_ ((LeanProofs.IPRA.sum_delta readEntry (x := V) low).eqTrans (read_entry_at _ _))
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hD,hR,hi,last] using [subst_crossData,subst_basis]
  ipra_scope j sh Δ shifting [q,D,R,S,i]
  have small := lt_of_le_of_lt hj last
  have shift := (generator_times_basis q' D' R' S' j hq hD hR (lt_of_lt_of_le hj
    (le_of_lt last))).eqTrans (generator_power _ _ _ _ _ hq hD hR small)
  have bit := (entry_congr shift (.eqRefl (succ i'))).eqTrans
    ((basis_at _ _ _ _ hq hi).eqTrans (eqb_succ_succ _ _))
  rw [inst2_dB]
  ipra_rw [multiplication_row_at,bit,fst_pair,snd_pair,read_entry_at] using [subst_inst2]
  exact mul_comm _ _

/-- Multiplication by the generator, read at a positive coordinate.
The correction on the left cancels the last column. -/
theorem companion_step [CoordinateCoefficients] (q D R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hi : Γ ⊢[PRAAx] lt (succ i) D) :
    Γ ⊢[PRAAx] rem (entry (coeffMul q D R S (basis q D one) V) (succ i) +
      coef q R (succ i) * entry V (pred D)) q ≐ rem (entry V i) q := by
  have pos := le_trans Common.one_le_two hq
  have hD : Γ ⊢[PRAAx] le two D := lt_of_le_of_lt (Common.one_le_succ i) hi
  have d := le_trans Common.one_le_two hD
  have e := Common.pos_of_one_le d
  have last := Common.pred_lt e
  have col := (generator_times_basis q D R S (pred D) hq hD hR last).eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) e.eqSymm).eqTrans (generator_relation _ _ _ _ hq hD hR))
  have tail := (entry_congr col (.eqRefl (succ i))).eqTrans (residue_word_vector_at _ _ _ _ hi)
  have neg : Γ ⊢[PRAAx] rem (coef q R (succ i) + coef q (pneg q (D+D) R) (succ i)) q ≐ zero :=
    (padd_coef _ _ _ _ pos (lt_of_lt_of_le hi (le_add_right D D))).eqSymm.eqTrans
      ((coef_congr (.eqRefl q) (padd_neg _ _ pos R) (.eqRefl _)).eqTrans (coef_zero_word pos _))
  have split := (congrAp2 (sumF multiplicationRow) e
    (.eqRefl (crossData q D R S (basis q D one) V (succ i)))).eqTrans
      ((sum_succ' _ _ _).eqTrans (congrAdd (initial_columns _ _ _ _ _ _ hq hD hR hi)
        ((multiplication_row_at _ _ _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) tail))))
  have row := (multiplication_row _ _ _ _ _ _ _ hq d hi).eqTrans (congrAp2 remF split (.eqRefl _))
  exact (congrAp2 remF (congrAdd row (.eqRefl _)) (.eqRefl _)).eqTrans
    (cancel_last _ _ _ _ _ pos neg)

#print axioms generator_times_basis
#print axioms companion_step

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
