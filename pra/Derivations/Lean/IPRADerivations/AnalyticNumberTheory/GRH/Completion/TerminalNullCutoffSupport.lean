import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffOrder

/-! A nonzero coefficient through degree d forces both the exponential
index and the total number of repeated powers below or equal to
floor(d/2). The bound applies to the computed convolution, with zero
padding at indices outside its storage length. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open TerminalJetExponential (padded_zero)
open RationalPolynomialBuffersGaussianEmbedding (padded subst_padded)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def couplingCoeff (p N W A J m k : PTm n) :=
  RationalPolynomialBuffersGaussianEmbedding.padded (couplingProduct p N W A J m) (succ (couplingCap p N J m)) k
ipra_subst couplingCoeff [RationalPolynomialBuffersGaussianEmbedding.subst_padded]

theorem coupling_index_le (p N W A E J m k : PTm n)
    (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (nz : Γ ⊢[PRAAx] neg (couplingCoeff p N W A J m k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le (couplingTotal p E J m) k := by
  have h := coupling_product_starts p N W A E J m ha
  ipra_cases (lt_or_le k (couplingTotal p E J m)) as [bad,ok] with [nz,h]
  · exact .botE _ (nz.impE (padded_zero _ _ _ _ h bad))
  exact ok

theorem coupling_half (p d E J m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p E J m) d) :
    Γ ⊢[PRAAx] le (repeatedCount p J m) (quo d two) := by
  apply Division.le_quo_of_mul_le (Prf.eqRefl two)
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans (repeated_count_double p E J m hp) hd)

theorem coupling_support (p N W A E J m k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] couplingInputs p N A E m) (hk : Γ ⊢[PRAAx] le k d)
    (nz : Γ ⊢[PRAAx] neg (couplingCoeff p N W A J m k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le m (quo d two) ⋏ le (repeatedCount p J m) (quo d two) ⋏
      le (couplingCap p N J m) (N + quo d two*N) ⋏ indicesFit p d E J m := by
  have hd := le_trans (coupling_index_le _ _ _ _ _ _ _ _ ha nz) hk
  have h := coupling_half p d E J m hp hd
  exact .andI (le_trans (repeated_count_le p J m hp) h) (.andI h
    (.andI (add_le_add_left N (mul_le_mul_right N h)) (coupling_bounds p d E J m hp hd).andE₂.andE₂))

#print axioms coupling_index_le
#print axioms coupling_half
#print axioms coupling_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
