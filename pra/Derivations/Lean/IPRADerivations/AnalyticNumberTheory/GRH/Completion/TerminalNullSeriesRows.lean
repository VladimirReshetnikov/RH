import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSum

/-! The power table has the right term and an integral scalar whenever
the live cells have the specified factors. Every selected slot is
carried by a live cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearFactors (p V D I N A J B m R k H Y s : PTm n) :=
  let T := seriesStride p N J m R H
  cellFactors p V D I N A J B m R k (quo s T) (rem s T) (entry Y s)
ipra_subst linearFactors

theorem series_record_result (p V D I W N A J B m R k r H Y s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N)) (hk : Γ ⊢[PRAAx] lt k R)
    (hs : Γ ⊢[PRAAx] lt s (seriesCount p N J m R H))
    (hf : Γ ⊢[PRAAx] neg (linearCell p D I W N A J B m R k r H s ≐ scalarZero) ⟶
      linearFactors p V D I N A J B m R k H Y s) :
    let L := seriesRecords p V D I W N A J B m R k r H Y
    Γ ⊢[PRAAx] cellResult p V D (linearCell p D I W N A J B m R k r H s) (entry L s) :=
  routed_pack_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hV hD ha hw hk
    (series_record_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs) hf

theorem series_record_slot (p V D I W N A J B m R k r H Y s j : PTm n)
    (hs : Γ ⊢[PRAAx] lt s (seriesCount p N J m R H))
    (hj : Γ ⊢[PRAAx] lt j
      (powerLength (entry (seriesRecords p V D I W N A J B m R k r H Y) s))) :
    let L := seriesRecords p V D I W N A J B m R k r H Y
    Γ ⊢[PRAAx] neg (linearCell p D I W N A J B m R k r H s ≐ scalarZero) ⋏
      lt j (quo s (seriesStride p N J m R H)) ⋏ slotReads p (entry L s) (entry Y s) j :=
  routed_pack_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (series_record_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs) hj

#print axioms series_record_result
#print axioms series_record_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
