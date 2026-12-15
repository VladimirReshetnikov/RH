import IPRADerivations.Algebra.FiniteSeries.RationalRootWordPower

/-! # Reading one coefficient of a prefactor times a power

The rational calculation depends only on the two input polynomials,
the word layout, the exponent and the requested word. Its degree bound
is chosen once for the two input tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalPolynomialPowers (power subst_power)
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordPowerRead (d U A B r e t : PTm n) :=
  let N := wordLength d U
  entry (product A (power B N r) N (r*N)) (wordIndex d U e t)
ipra_subst wordPowerRead [subst_entry,subst_product,subst_power,subst_wordLength,subst_wordIndex]

variable [Coefficients]

theorem scaled_words_read {p k F R S X d U A B e t : PTm n}
    (h : Γ ⊢[PRAAx] scaledWords p k F R S X d U A B)
    (w : Γ ⊢[PRAAx] word d U e t) (ht : Γ ⊢[PRAAx] le t d) :
    let i := wordIndex d U e t
    Γ ⊢[PRAAx] scaledEntry p k F R S X t (entry A i) (entry B i) := by
  intro i
  have a := scaled_words_at h (word_index_lt _ _ _ _ w ht)
  ipra_rw [(word_index_read _ _ _ _ w ht).andE₁.eqSymm] using [subst_scaledEntry]
  exact a.andE₁

theorem scaled_word_power_read [ModularCoefficients] (p k F R S X d U A B C D r e t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWords p k F R S X d U A C)
    (hb : Γ ⊢[PRAAx] scaledWords p k F R S X d U B D)
    (hr : Γ ⊢[PRAAx] le one r) (w : Γ ⊢[PRAAx] word d U e t) (ht : Γ ⊢[PRAAx] le t d) :
    let q := pw p k
    let N := wordLength d U
    let T := jetMul q F R S N C (jetPower q F R S N D r)
    Γ ⊢[PRAAx] scaledEntry p k F R S X t (wordPowerRead d U A B r e t)
      (entry T (wordIndex d U e t)) := by
  intro q N T
  have bound : Γ ⊢[PRAAx] le N (succ N) := by ipra_le!
  have right := le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hr)
  have pow := scaled_words_power p k F R S X d U N B D r hp hq hF hR hb bound hr
  exact scaled_words_read (scaled_words_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha pow bound
    (le_trans bound (Common.succ_le_succ right))) w ht

#print axioms scaled_words_read
#print axioms scaled_word_power_read

end LeanProofs.IPRA.Algebra.FiniteSeries
