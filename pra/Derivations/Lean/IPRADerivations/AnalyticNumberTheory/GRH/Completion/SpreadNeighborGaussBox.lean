import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussBilinear

/-! Reduction of a centered box point to its representative in
the complete residue box. The quadratic value on that word is
congruent to the value computed by the shell counter. No comparison
of the box radius with the conductor is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborBox (coordinate subst_coordinate data subst_data dotBody dot_at outerBody outer_at
  quadratic subst_quadratic)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def reduceBody : PTm 2 :=
  let q := fstT (var 1)
  let b := sndT (var 1)
  rem (coordinate (fstT b) q (sndT b) (var 0)) q

def reduce (q d R w : PTm n) := packed reduceBody d (pairT q (pairT R w)) q

ipra_subst reduce [subst_packed]

theorem reduce_at (q R w j : PTm n) :
    Γ ⊢[PRAAx] inst2 reduceBody j (pairT q (pairT R w)) ≐ rem (coordinate R q w j) q := by
  ipra_eval [reduceBody,subst_coordinate]

private theorem valid (q d R w : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 reduceBody (var 0) (Syn.shift (pairT q (pairT R w)))) (Syn.shift q)) := by
  ipra_enter [_hj] with [hq]
  ipra_rw [reduce_at]
  exact (div_mod_at (Common.pos_of_two_le hq)).andE₂

theorem reduce_lt (q d R w : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (reduce q d R w) (pw q d) :=
  packed_lt _ _ _ _ (valid q d R w hq)

theorem coordinate_mod (q d R w j : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rem (digit q (reduce q d R w) j) q ≐ rem (coordinate R q w j) q := by
  have v := (packed_digit _ _ _ _ _ (valid q d R w hq) hj).eqTrans (reduce_at _ _ _ _)
  exact (congrAp2 remF v (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_two_le hq))

theorem linear_box (A q d R w j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (linear A q d (reduce q d R w) j) q ≐
      rem (SpreadNeighborBox.linear A d R q w j) q := by
  refine rem_sum_congr coefficient dotBody _ _ _ (Common.pos_of_two_le hq) ?_
  ipra_enter [hk] with [hq] using [subst_rowData,subst_data,subst_reduce]
  ipra_rw [coefficient_at,dot_at]
  exact rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _) (coordinate_mod _ _ _ _ _ hq hk)

theorem pairing_box (A q d R w : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (pairing A q d (reduce q d R w) (reduce q d R w)) q ≐
      rem (quadratic A d R q w) q := by
  refine rem_sum_congr productBody SpreadNeighborBox.outerBody _ _ _ (Common.pos_of_two_le hq) ?_
  ipra_enter [hj] with [hq] using [subst_pairData,subst_data,subst_reduce]
  ipra_rw [product_body_at,outer_at]
  exact rem_mul_congr (Common.pos_of_two_le hq) (coordinate_mod _ _ _ _ _ hq hj)
    (linear_box _ _ _ _ _ _ hq)

#print axioms pairing_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
