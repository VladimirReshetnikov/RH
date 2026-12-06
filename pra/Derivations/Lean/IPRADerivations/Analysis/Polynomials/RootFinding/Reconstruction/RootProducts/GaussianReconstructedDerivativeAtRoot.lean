import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeNewtonPolynomials

/-! # The exact derivative of a reconstructed polynomial at a listed root

The original finite reconstruction keeps the exact occurrence index.
At its listed root the derivative is the product over the remaining
factors, including the case of repeated sampled roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianReconstructedDerivativeAtRoot

open_ipra
open GaussianRationalDeflation (remaining remaining_step)
open GaussianRationalHorner (qmul qadd qzero horner_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalReconstruction
  (factors factorsF reconstruction_evaluation reconstruct suffix suffix_step suffix_canonical suffix_length suffix_zero)
open GaussianRationalRootLogDerivative (derivative_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qmul_zero_left qzero_add)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_zero_right)
open GaussianVandermondeNewtonPolynomials (differenceProduct difference_zero difference_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "value" => GaussianRationalHorner.evaluate
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

private theorem suffix_value_zero (L m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] value (suffix L m j) (entry L i) ≐ qzero := by
  let hit := succ (monus m (succ i))
  let y := entry L i
  have count : Γ ⊢[PRAAx] hit+monus i j ≐ remaining m j := by
    apply add_right_cancel (c := j)
    have h₁ := natEq (AnalyticNumberTheory.Totatives.split_lt hi)
    have h₂ := natEq (eq_add_of_le hj)
    have h₃ := natEq (eq_add_of_le (le_trans hj (le_of_lt hi)))
    apply deriveNat
    unfold hit remaining
    ipra_simps
    linear_combination -h₁-h₂+h₃
  exact (reconstruction_evaluation L m y (remaining m j)).eqTrans
    ((congrAp2 factorsF count.eqSymm (.eqRefl _)).eqTrans
      (GaussianReconstructionRoots.zero_after L m y hit (monus i j) (GaussianReconstructionRoots.factor_hit_zero L m i hi)))

private theorem derivative_suffix_step (L m j y : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] derivative (suffix L m j) y ≐
      qadd (qmul (qsub y (entry L j)) (derivative (suffix L m (succ j)) y)) (value (suffix L m (succ j)) y) :=
  (derivative_congr (suffix_step L m j hj) (.eqRefl y)).eqTrans
    (GaussianRationalLinearDerivative.linear_derivative (suffix L m (succ j)) (entry L j) y (remaining m j)
      ((suffix_length L m (succ j)).eqTrans (remaining_step m j hj).eqSymm) (suffix_canonical L m (succ j)))

private theorem derivative_at_first (L m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] derivative (suffix L m i) (entry L i) ≐ value (suffix L m (succ i)) (entry L i) := by
  have eq := derivative_suffix_step L m i (entry L i) hi
  exact eq.eqTrans ((qadd_congr
    ((qmul_congr (GaussianCoefficientNormOrder.qsub_self _) (.eqRefl _)).eqTrans (qmul_zero_left _))
    (.eqRefl _)).eqTrans (qzero_add _ (horner_canonical _ _ _)))

private def derivativePrefixLaw (L m i j : PTm n) : Fm PTm n :=
  le j i ⟶ qmul (differenceProduct L (entry L i) j) (derivative (suffix L m j) (entry L i)) ≐
    derivative (suffix L m zero) (entry L i)

ipra_subst derivativePrefixLaw

private theorem derivative_prefix_zero (L m i : PTm n) : Γ ⊢[PRAAx] derivativePrefixLaw L m i zero := by
  let y := entry L i
  let S := suffix L m zero
  refine .impI ?_
  have canon : le zero i :: Γ ⊢[PRAAx] GaussianRationalHorner.canonical (derivative S y) :=
    GaussianRationalHorner.canonical_congr
      ((congrAp3 GaussianRationalHornerDerivative.prefixF (suffix_length L m zero) (.eqRefl S) (.eqRefl y)).eqTrans
        (GaussianRationalHornerDerivative.prefix_succ S y (remaining m zero)))
      (GaussianRationalHorner.qadd_canonical _ _)
  exact (qmul_congr (difference_zero L y) (.eqRefl _)).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans (qmul_one_right _ canon))

private theorem derivative_prefix_step (L m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (ih : Γ ⊢[PRAAx] derivativePrefixLaw L m i j) :
    Γ ⊢[PRAAx] derivativePrefixLaw L m i (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) i :: Γ
  let y := entry L i
  let Q := derivative (suffix L m (succ j)) y
  let f := qsub y (entry L j)
  let P := differenceProduct L y j
  have bound : Δ ⊢[PRAAx] lt j i := Prf.hyp0
  have prev : Δ ⊢[PRAAx] qmul P (derivative (suffix L m j) y) ≐ derivative (suffix L m zero) y :=
    ih.wk.impE (le_of_lt bound)
  have zero := suffix_value_zero L m i (succ j) hi.wk (Prf.hyp0 : Δ ⊢[PRAAx] le (succ j) i)
  have step : Δ ⊢[PRAAx] derivative (suffix L m j) y ≐ qmul f Q :=
    (derivative_suffix_step L m j y (lt_of_lt_of_le bound (le_of_lt hi.wk))).eqTrans
      ((qadd_congr (.eqRefl _) zero).eqTrans (qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)))
  exact (qmul_congr (difference_succ L y j) (.eqRefl Q)).eqTrans
    ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl P) step.eqSymm).eqTrans prev))

/-- The actual Horner derivative at a selected root is the forward
prefix product times the suffix product with that occurrence removed. -/
theorem reconstructed_derivative_at_root (L m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let y := entry L i
    Γ ⊢[PRAAx] derivative (reconstruct L m m) y ≐
      qmul (differenceProduct L y i) (value (suffix L m (succ i)) y) := by
  let sh (a : PTm n) := Syn.shift a
  let Δ := Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] lt (sh i) (sh m) := Order.shift_lt hi
  have all : Γ ⊢[PRAAx] .all (derivativePrefixLaw (sh L) (sh m) (sh i) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_derivativePrefixLaw]
    · exact derivative_prefix_zero L m i
    · exact derivative_prefix_step (sh L) (sh m) (sh i) (var 0) hs.wk Prf.hyp0
  have atI : Γ ⊢[PRAAx] derivativePrefixLaw L m i i := by
    ipra_simpa_inst [sh, subst_derivativePrefixLaw] using all.allE i
  exact (derivative_congr (suffix_zero L m).eqSymm (.eqRefl _)).eqTrans
    ((atI.impE (le_refl i)).eqSymm.eqTrans (qmul_congr (.eqRefl _) (derivative_at_first L m i hi)))

end LeanProofs.IPRA.Analysis.GaussianReconstructedDerivativeAtRoot
