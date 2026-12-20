import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.Exponential.FiniteSeries.GaussianLaplaceDisk
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! The literal finite Laplace moment columns form a canonical original
polynomial buffer for the existing coded Cauchy calculus. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.GaussianLaplaceCoefficientBuffer

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalPowerExpansion (term_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianLaplaceDisk (diskPrefix disk_body_at)
open GaussianFiniteLaplaceMoments (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (d N x : PTm n) : PTm n := pairT d (pairT N x)

def coefficientBody (weight argument : PTm 2) : PTm 2 :=
  let y := var 1
  column (matrix weight argument) (monus (fstT y) (var 0)) (fstT (sndT y)) (sndT (sndT y))

def buffer (weight argument : PTm 2) (d N x : PTm n) : PTm n :=
  sequence (coefficientBody weight argument) (succ d) (data d N x)

ipra_subst data
ipra_subst buffer [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence]

theorem buffer_length (weight argument : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] length (buffer weight argument d N x) ≐ succ d :=
  sequence_length _ _ _

/-- The body of the buffer at the index `j`: the moment of the exponent `d ∸ j`. -/
theorem body_at (weight argument : PTm 2) (d N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficientBody weight argument) j (data d N x) ≐
      column (matrix weight argument) (monus d j) N x := by
  have tails := snd_pair (Γ := Γ) d (pairT N x)
  simp only [coefficientBody, data, inst2, subst_column, PTm.subst_monus, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (column (matrix weight argument) (var 0) (var 1) (var 2) : PTm 3)
    with [congrMonus (fst_pair d (pairT N x)) (.eqRefl j), tails.fstE, tails.sndE]

/-- Every original Horner coefficient is the actual finite Laplace
moment at the same exponent and integration cutoff. -/
theorem coefficient_at (weight argument : PTm 2) (d N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] coefficient (buffer weight argument d N x) d j ≐
      column (matrix weight argument) j N x := by
  have h := Order.le_of_lt_succ hj
  have index := Order.lt_succ_of_le (Common.monus_le_self (Γ := Γ) d j)
  have eq := sequence_decode (coefficientBody weight argument) (x := data d N x) index
  have reverse : Γ ⊢[PRAAx] monus d (monus d j) ≐ j :=
    Common.monus_of_eq ((eq_add_of_le h).eqTrans (add_comm _ _))
  exact ipra_chain [eq, body_at weight argument d N x (monus d j),
    GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) (congrPairT reverse (.eqRefl _))]

theorem coefficient_canonical (weight argument : PTm 2) (d N x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] canonical (coefficient (buffer weight argument d N x) d j) :=
  GaussianRationalHorner.canonical_congr (coefficient_at weight argument d N x j hj) (sum_canonical _ _ _)

/-- The actual complex Taylor approximation is the existing polynomial
evaluator on its literal finite moment buffer. -/
theorem evaluate_at (weight argument : PTm 2) (d N x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d N x) z ≐ diskPrefix weight argument N (succ d) x z := by
  ipra_rw [evaluate_power_sum _ d _ (buffer_length weight argument d N x)]
  ipra_qsum_congr [hj] using [GaussianBivariatePowerExpansion.powerSum, diskPrefix]
  exact ipra_chain [term_body_at _ _ _ _,
    qmul_congr (coefficient_at weight argument _ _ _ (var 0) hj) (.eqRefl _),
    GaussianRationalPowerAlgebra.qmul_commutative _ _, (disk_body_at weight argument (var 0) _ _ _).eqSymm]

#print axioms coefficient_at
#print axioms evaluate_at

end LeanProofs.IPRA.Analysis.GaussianLaplaceCoefficientBuffer
