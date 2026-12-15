import IPRADerivations.Algebra.FiniteSeries.DegreeQuotient

/-! # Divisibility of the degree layers of a dilated series

A coordinate in degree j is reduced modulo p^k after multiplication
by p^j. Reduction preserves divisibility whenever j ≤ k. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open Coefficients
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalar_vector_at)

open CoordinateCoefficients

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_multiple_power (p k F j B : PTm n)
    (pos : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] vectorMultiple F (pw p j) (coeffScale (pw p k) F (pw p j) B) := by
  rw [coordinate_scale]
  unfold vectorMultiple
  ipra_enter [hl] with [pos,hj] using [HeckeColengthResidueSums.subst_scalarVector,pw]
  ipra_scope l sh Δ shifting [p,k,F,j,B]
  have hd := Common.pos_of_one_le (pw_one_le pos j')
  have hq := Common.pos_of_one_le (pw_one_le pos k')
  have factor := (congrAp2 powF (eq_add_of_le hj) (.eqRefl p')).eqTrans (pw_add _ _ _)
  refine (congrAp2 remF (scalar_vector_at _ _ _ _ _ hl) (.eqRefl _)).eqTrans ?_
  refine (Division.rem_rem_of_mul hd hq factor).eqTrans ?_
  exact dvd_of_eq' hd (.eqRefl (pw p' j' * entry B' l))

theorem degree_divisible_dilation (p k F d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (wordDilation (pw p k) F d L p A) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  unfold degreeDivisible
  ipra_enter [hi] with [pos,hk] using [subst_wordDilation,pw]
  ipra_scope i sh Δ shifting [d,L]
  have room := Common.le_of_lt_succ (Division.quo_lt_of_lt_mul (word_block_pos d' L') hi)
  ipra_rw [word_dilation_at _ _ _ _ _ _ _ hi] using [subst_vectorMultiple]
  exact vector_multiple_power _ _ _ _ _ pos (le_trans room hk)

#print axioms vector_multiple_power
#print axioms degree_divisible_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
