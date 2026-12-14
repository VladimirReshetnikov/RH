import IPRADerivations.Algebra.DividedPowers.GaussianRows
import IPRADerivations.Algebra.DividedPowers.TableMonomial

/-! # The Gaussian correction and its logarithmic derivative

Write W = e t and G = exp(−e t²/2). The recurrence on raw
derivatives proves G′ = −W G at every finite precision, over
arbitrary modular coefficients, without first taking logarithms. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem linear_product_initial (q F R S N e A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] binomialConvolution jetEntry jetEntry q F R S
      (jetMonomial q F N one e) A zero ≐ coeffZero q F := by
  unfold binomialConvolution
  ipra_rw [coeff_sum_succ,coeff_sum_zero,binomial_cross_at,jet_entry,
    linear_initial _ _ _ _ hN,empty_left_product,scalar_zero_vec]
    using [subst_coeffAdd,subst_coeffScale,subst_coeffMul]
  exact empty_add_empty _ _

private theorem gaussian_next (q F R S N e i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] gaussianRow q F R S e (succ i) ≐
      coeffScale q F (pred q) (binomialConvolution jetEntry jetEntry q F R S
        (jetMonomial q F N one e) (gaussian q F R S N e) i) := by
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hi]
  · ipra_rw [z,gaussian_row_one] using [subst_gaussianRow,subst_coeffScale,subst_binomialConvolution]
    have pos := le_congr (congrSucc z) (.eqRefl _) hi
    exact ((scalar_right_congr _ _ _ (linear_product_initial _ _ _ _ _ _ _ pos)).eqTrans
      (scalar_zero_vec _ _ _)).eqSymm
  · have live := lt_congr s (.eqRefl _) hi
    ipra_rw [s,gaussian_row_step,binomial_linear_at _ _ _ _ _ _ _ _ hq live]
      using [subst_gaussianRow,subst_coeffScale,subst_binomialConvolution]
    have low := lt_of_le_of_lt (le_succ_self _) live
    exact scalar_right_congr _ _ _ (scalar_right_congr _ _ _
      (mul_pair_congr _ _ _ _ (.eqRefl _) (gaussian_at _ _ _ _ _ _ _ low).eqSymm))

theorem table_diff_gaussian (q F R S N e : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let G := gaussian q F R S (succ N) e
    let W := jetMonomial q F (succ N) one e
    Γ ⊢[PRAAx] tableDiff N G ≐ jetScale q F N (pred q) (tableMul q F R S N W G) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using
    [subst_tableDiff,subst_gaussian,subst_jetMonomial,subst_jetScale,subst_tableMul]
  have live := Common.succ_le_succ hi
  refine (table_diff_at _ _ _ hi).eqTrans ((gaussian_at _ _ _ _ _ _ _ live).eqTrans ?_)
  refine (gaussian_next _ _ _ _ _ _ _ hq (le_trans hi (le_succ_self _))).eqTrans ?_
  exact ((jet_scale_at _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (table_mul_at _ _ _ _ _ _ _ _ hi))).eqSymm

theorem slope_gaussian [ModularCoefficients] (c : TableContext Γ) (e : PTm n) :
    let G := gaussian c.q c.F c.R c.S (succ c.N) e
    let W := jetMonomial c.q c.F (succ c.N) one e
    slope c G = -(ofTable c W) * ofTable c G := by
  dsimp only
  rw [_root_.neg_mul]
  exact of_table_congr c (table_diff_gaussian _ _ _ _ _ _ (table_modulus_pos c))

#print axioms table_diff_gaussian
#print axioms slope_gaussian

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
