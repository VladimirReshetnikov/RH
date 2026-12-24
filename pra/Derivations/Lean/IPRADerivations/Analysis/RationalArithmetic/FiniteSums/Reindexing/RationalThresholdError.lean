import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalFractionIncrement

/-! # The positive difference of two threshold counts

The comparison is one-sided, so truncated subtraction suffices.
For a threshold v the error has denominator v(v+1). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ReciprocalThreshold

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add)
open RationalSquareMajorant (fraction_add)

def excess {n : ℕ} (a b u : PTm 2) (K z v : PTm n) :=
  monus (count a u K z v) (count b u K z v)

def errorBody (a b u : PTm 2) : PTm 2 :=
  fraction (monus (inst2 (oB (hits a u)) (succ (var 0)) (var 1))
    (inst2 (oB (hits b u)) (succ (var 0)) (var 1))) (succ (var 0) * succ (succ (var 0)))

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem error_at (a b u : PTm 2) (K z t : PTm n) :
    inst2 (errorBody a b u) t (pairT K z) =
      fraction (excess a b u K z (succ t)) (succ t * succ (succ t)) := by
  rw [inst2]
  simp only [errorBody,subst_fraction,subst_inst2,PTm.subst_succ,PTm.subst_mul,PTm.subst_monus,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,excess,count]

private theorem difference (p q : PTm n) {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rationalLE (fraction p d) (add (fraction q d) (fraction (monus p q) d)) := by
  have cover : Γ ⊢[PRAAx] le p (q + monus p q) := by
    ipra_cases (lt_or_le p q) as [lt,ge]
    · exact le_trans (le_of_lt lt) (le_add_right _ _)
    · exact le_congr (.eqRefl _) (eq_add_of_le ge) (le_refl _)
  refine rationalLE_congr (.eqRefl _) (fraction_add _ _ _ _ hd hd).eqSymm
    (fraction_order _ _ _ _ hd (Common.one_le_mul _ _ hd hd) ?_)
  ipra_le 𝔞 d * 𝔞 d * sl cover

theorem layer_le (a b u : PTm 2) (K z t : PTm n) :
    Γ ⊢[PRAAx] rationalLE (inst2 (layer a u) t (pairT K z))
      (add (inst2 (layer b u) t (pairT K z)) (inst2 (errorBody a b u) t (pairT K z))) := by
  rw [error_at]
  change Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.term (layer a u) t (pairT K z))
    (add (RationalFiniteSum.term (layer b u) t (pairT K z)) _)
  rw [layer_at,layer_at]
  exact difference _ _ (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _))

theorem error_le (a b u : PTm 2) {K z t H j : PTm n}
    (raw : Γ ⊢[PRAAx] le (pw two j * excess a b u K z (succ t)) (H * succ t)) :
    Γ ⊢[PRAAx] rationalLE (inst2 (errorBody a b u) t (pairT K z))
      (fraction H (pw two j * succ t)) := by
  rw [error_at]
  refine fraction_order _ _ _ _
    (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _))
    (Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) (Common.one_le_succ _)) ?_
  have up := le_succ_self (Γ := Γ) (succ t)
  ipra_le 𝔞 (succ t) * sl raw + 𝔞 H * 𝔞 (succ t) * sl up

#print axioms error_at
#print axioms layer_le
#print axioms error_le

end LeanProofs.IPRA.Analysis.ReciprocalThreshold
