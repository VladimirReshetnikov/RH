import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDisk
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! The literal finite Laplace moment columns form a canonical original
polynomial buffer for the existing coded Cauchy calculus. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCoefficientBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianRationalFiniteSum (sum sum_canonical sum_congr_bounded)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (canonical evaluate subst_qmul)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderPositiveLaplaceDisk (diskPrefix diskData disk_body_at subst_diskData)
open PrimeRemainderPositiveLaplaceMoments (matrix)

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
  have tails := snd_pair (Γ := Γ) d (pairT N x)
  have body : Γ ⊢[PRAAx] inst2 (coefficientBody weight argument) (monus d j) (data d N x) ≐
      column (matrix weight argument) j N x := by
    simp only [coefficientBody,data,inst2,subst_column,PTm.subst_monus,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (column (matrix weight argument) (var 0) (var 1) (var 2) : PTm 3)
      with [(congrMonus (fst_pair d (pairT N x)) (.eqRefl _)).eqTrans reverse,tails.fstE,tails.sndE]
  exact eq.eqTrans body

theorem coefficient_canonical (weight argument : PTm 2) (d N x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] canonical (coefficient (buffer weight argument d N x) d j) :=
  GaussianRationalHorner.canonical_congr (coefficient_at weight argument d N x j hj) (sum_canonical _ _ _)

/-- The actual complex Taylor approximation is the existing polynomial
evaluator on its literal finite moment buffer. -/
theorem evaluate_at (weight argument : PTm 2) (d N x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d N x) z ≐ diskPrefix weight argument N (succ d) x z := by
  let C := buffer weight argument d N x
  have read := evaluate_power_sum (Γ := Γ) C d z (buffer_length weight argument d N x)
  refine read.eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded termBody (PrimeRemainderPositiveLaplaceDisk.diskBody weight argument)
    (succ d) (GaussianRationalPowerExpansion.data C d z) (diskData z N x) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
  let D := Syn.shift d
  let K := Syn.shift N
  let X := Syn.shift x
  let Z := Syn.shift z
  let i : PTm (n+1) := var 0
  let B := buffer weight argument D K X
  have live : Δ ⊢[PRAAx] lt i (succ D) := by
    simpa only [Δ,i,D,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have left := (term_body_at (Γ := Δ) B D Z i).eqTrans
    ((qmul_congr (coefficient_at weight argument D K X i live) (.eqRefl _)).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _))
  have right := disk_body_at (Γ := Δ) weight argument i K X Z
  simpa only [C,Δ,D,K,X,Z,i,B,Syn.shift,subst_buffer,subst_diskData,GaussianRationalPowerExpansion.subst_data] using
    left.eqTrans right.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCoefficientBuffer
