import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Core.BoundedSums

/-! # Multiplying the input weights of a rational row by a common scalar -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalKernel

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteFubini (row)
open GaussianRationalFubini (row_entry)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_at (c : PTm 1) (B : PTm 2) (j t : PTm n) :
    inst2 (multiply (Syn.shift c) B) j t = multiply (inst1 c t) (inst2 B j t) := by
  simp only [inst2,inst1,subst_multiply,Syn.subst_shift]
  congr 2

theorem sample_scaled_at (c : PTm 1) (B : PTm 2) (j : PTm 1) :
    inst2 (multiply (Syn.shift c) B) j (var 0) = multiply c (inst2 B j (var 0)) := by
  simp only [inst2,subst_multiply,subst_shift_unary]

theorem scaled_row (c : PTm 1) (B : PTm 2) (A : PTm 3) (i L t : PTm n) :
    Γ ⊢[PRAAx] multiply (row (second B A) i L t) (inst1 c t) ≐
      row (second (multiply (Syn.shift c) B) A) i L t := by
  refine (multiply_commutative _ _).eqTrans ((sum_homogeneous _ _ _ _).eqSymm.eqTrans ?_)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.row_body_at]
  refine (scaled_term _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  rw [second_at]
  erw [scaled_at c B]
  refine (multiply_congr (.eqRefl _) (row_entry _ _ _ _)).eqTrans ?_
  rw [second_at]
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem sample_scaled_row (c : PTm 1) (B : PTm 2) (A : PTm 3) (i L : PTm 1)
    {Δ : List (Fm PTm 1)} :
    Δ ⊢[PRAAx] multiply (row (second B A) i L (var 0)) c ≐
      row (second (multiply (Syn.shift c) B) A) i L (var 0) := by
  simpa only [inst1_var] using scaled_row (Γ := Δ) c B A i L (var 0)

#print axioms sample_scaled_row
#print axioms scaled_at
#print axioms sample_scaled_at
#print axioms scaled_row

end LeanProofs.IPRA.Analysis.RationalKernel
