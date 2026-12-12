import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateFactor
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! At fixed permutation rank, expansion against the basis vectors
has just one contributing index. The bounded sum over this index
recovers the signed term for the column copied from the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound subst_digit)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalHorner (qmul subst_qmul qzero qmul_canonical)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianScalarDeterminant (signedTerm subst_signedTerm rawProduct factorBody factorData factor_body_at)
open GaussianRationalMonicReconstruction (spikeData subst_spikeData spikeBody spike_body_at
  spike_sum active_on spike_hit spike_miss)
open GaussianRationalFubini (column column_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t i j w : PTm n}

def data (A N t k : PTm n) := pairT A (pairT N (pairT t k))

def terms : PTm 3 :=
  let A := fstT (var 2)
  let N := fstT (sndT (var 2))
  let z := sndT (sndT (var 2))
  qmul (cell A (var 0) (sndT z)) (signedTerm (basis A N (fstT z) (var 0)) N (var 1))

ipra_subst data

theorem terms_at (A N t k i r : PTm n) :
    Γ ⊢[PRAAx] inst3 terms i r (data A N t k) ≐
      qmul (cell A i k) (signedTerm (basis A N t i) N r) := by
  ipra_eval [terms,data,subst_qmul,subst_cell,subst_signedTerm,subst_basis]

theorem absent (A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] neg (i ≐ digit N w t)) :
    Γ ⊢[PRAAx] rawProduct (basis A N t i) N w ≐ qzero := by
  refine GaussianRationalProductAlgebra.product_zero_at factorBody N t
    (factorData (basis A N t i) N w) ht ?_
  exact (factor_body_at _ _ _ _).eqTrans ((basis_hit _ (digit_bound _ _ _ ht) ht hi).eqTrans
    (GaussianRationalLagrangeCardinals.delta_unequal _ _ (Order.ne_symm h)))

theorem spike (A k r : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i N) :
    let j := digit N (wordCode N r) t
    Γ ⊢[PRAAx] inst3 terms i r (data A N t k) ≐
      inst2 spikeBody i (spikeData j (signedTerm (mix A A N t k) N r)) := by
  intro j
  refine (terms_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (spike_body_at _ _ _).eqSymm)
  ipra_rcases eq_or_ne i j as e | e with [ht,hi]
  · refine Prf.eqTrans ?_ (spike_hit _ _ _ e).eqSymm
    ipra_rw [e] using [subst_qmul,subst_cell,subst_signedTerm,subst_basis]
    exact (commute_nested _ _ _).eqTrans (qmul_congr (.eqRefl _) (single A k _ ht))
  have z := (qmul_congr (.eqRefl (GaussianPolynomialDeterminantTerms.signPoint N (wordCode N r))) (absent A ht hi e)).eqTrans (qmul_zero_right _)
  exact ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _)).eqTrans (spike_miss _ _ _ e).eqSymm

theorem collapsed (A k r : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] column terms r N (data A N t k) ≐ signedTerm (mix A A N t k) N r := by
  have h := digit_bound N (wordCode N r) t ht
  refine Prf.eqTrans ?_ ((spike_sum _ (signedTerm (mix A A N t k) N r) N (qmul_canonical _ _)).eqTrans
    (active_on _ _ _ h))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] with [ht] using [subst_data,subst_spikeData,subst_digit,subst_wordCode,
    subst_signedTerm,subst_mix]
  exact (congrInst3 terms (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (spike _ _ _ ht hi)

#print axioms collapsed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate
