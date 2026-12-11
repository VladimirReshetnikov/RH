import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDualKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddReflection
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Interchange the signed reciprocal kernel and the finite quadratic
character sum. Both modes give the same negative Gauss multiple. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDualColumns

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row column)
open GaussianRationalHorner (qmul qadd subst_qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open MetricTactics (qnegative_congr)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaNativeClassParity (negativeIndex subst_negativeIndex)
open TwistThetaOrdinaryDualKernel (phaseDifference body body_at data subst_data kernel)
open TwistThetaOrdinaryGaussCorrelation (prime_character_mod)
open TwistThetaOrdinaryGaussFourier (frequency frequency_at ordinary_fourier_identity)
open TwistThetaOrdinaryGaussRows (gaussSum)
open TwistThetaOrdinaryOddReflection (prime_reflected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix : PTm 3 :=
  qmul (primeCharacter (fstT (var 2)) (var 0)) (inst2 body (var 1) (pairT (var 0) (var 2)))

theorem matrix_at (P l a i U V q z : PTm n) :
    Γ ⊢[PRAAx] inst3 matrix a i (data P l U V q z) ≐
      qmul (primeCharacter P a) (inst2 body i (pairT a (data P l U V q z))) := by
  simp only [matrix, inst3, subst_inst2, subst_qmul, subst_primeCharacter, subst_pairT, subst_fstT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have h : Γ ⊢[PRAAx] fstT (data P l U V q z) ≐ P := fst_pair P (pairVector 4 ![l,U,V,q,z])
  refine qmul_congr ?_ (.eqRefl _)
  ipra_congr! with [h] using [subst_primeCharacter]

theorem row_at (P l a N U V q z : PTm n) :
    Γ ⊢[PRAAx] row matrix a N (data P l U V q z) ≐ qmul (primeCharacter P a) (kernel P l a N U V q z) := by
  unfold kernel
  ipra_qsum_congr [_hi] using [subst_data, subst_primeCharacter]
  ipra_scope i sh _
  exact matrix_at (sh P) (sh l) (sh a) i (sh U) (sh V) (sh q) (sh z)

private theorem phase_split (a b c w : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul (qsub b c) w) ≐ qmul (qsub (qmul a b) (qmul a c)) w := by
  ipra_gauss_eq

/-- A column is the exact difference of two ordinary Gauss sums at
opposite frequencies, multiplied by the original reflected weight. -/
theorem column_at (P l i U V q z : PTm n) :
    Γ ⊢[PRAAx] column matrix i P (data P l U V q z) ≐
      qmul (qsub (frequency P l (negativeIndex P (succ i))) (frequency P l (succ i)))
        (sample (succ i*V) (P*U) one z q) := by
  unfold frequency
  ipra_qsum_congr [_ha] using [subst_data, TwistThetaOrdinaryGaussFourier.subst_data,
    subst_negativeIndex, subst_sample]
  ipra_scope a sh _ shifting [P, l, i, U, V, q, z]
  refine (matrix_at P' l' a i' U' V' q' z').eqTrans ?_
  refine (qmul_congr (.eqRefl _) (body_at P' l' a i' U' V' q' z')).eqTrans ?_
  exact (phase_split _ _ _ _).eqTrans (qmul_congr
    (qsub_congr (frequency_at P' l' (negativeIndex P' (succ i')) a).eqSymm
      (frequency_at P' l' (succ i') a).eqSymm) (.eqRefl _))

private theorem twice_negative (g c w : PTm n) :
    let y := qmul g (qmul c w)
    Γ ⊢[PRAAx] qmul (qsub (qmul g (qnegative c)) (qmul g c)) w ≐ qnegative (qadd y y) := by
  intro y
  ipra_gauss_eq using [y]

/-- Includes the frequencies divisible by the conductor. The phase
clock is arbitrary and the identity has no sampling error. -/
theorem signed_column (P l i U V q z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) :
    let w := sample (succ i*V) (P*U) one z q
    let y := qmul (gaussSum P l) (qmul (primeCharacter P (succ i)) w)
    Γ ⊢[PRAAx] column matrix i P (data P l U V q z) ≐ qnegative (qadd y y) := by
  intro w y
  let j := succ i
  have hP := le_trans Common.one_le_two hp.andE₁
  have hr := le_of_lt (div_mod_at (x := j) (Common.pos_of_one_le hP)).andE₂
  have parity := (prime_reflected P (rem j P) hp odd class7 hr).eqTrans
    (qnegative_congr (prime_character_mod P j hP))
  have neg := (ordinary_fourier_identity P l (negativeIndex P j) hp odd).eqTrans
    (qmul_congr (.eqRefl _) parity)
  exact (column_at P l i U V q z).eqTrans
    ((qmul_congr (qsub_congr neg (ordinary_fourier_identity P l j hp odd)) (.eqRefl w)).eqTrans
      (twice_negative (gaussSum P l) (primeCharacter P j) w))

#print axioms row_at
#print axioms signed_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDualColumns
