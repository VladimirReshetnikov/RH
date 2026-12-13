import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesTables

/-! Transfer an input coefficient's local factorization to any slot
that uses it. No dependence on the exponential order is required. -/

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

def slotClaim (p V D I N A J B m R k i t Y j : PTm n) :=
  seriesFactor p V D I (entry (fstT (fstT Y)) j) (entry (sndT (fstT Y)) j)
    (entry (fstT (sndT Y)) j) (entry (sndT (sndT Y)) j)
    (inst3 lastRows j (spotChoice p N J m R i t j) (cellWalk p N A J B m R k i t))
ipra_subst slotClaim

def inputClaim (p V D I A G Z C U a z : PTm n) :=
  seriesFactor p V D I (tableItem G a z) (tableItem Z a z)
    (tableItem C a z) (tableItem U a z) (tableItem A a z)
ipra_subst inputClaim

theorem slot_from_input (p V D I N A J B m R k i t G Z C U Y a z j : PTm n)
    (h : Γ ⊢[PRAAx] tableReads Y G Z C U a z j)
    (eq : Γ ⊢[PRAAx] inst3 lastRows j (spotChoice p N J m R i t j) (cellWalk p N A J B m R k i t) ≐
      entry (entry A a) z)
    (hx : Γ ⊢[PRAAx] inputClaim p V D I A G Z C U a z) :
    Γ ⊢[PRAAx] slotClaim p V D I N A J B m R k i t Y j := by
  unfold slotClaim
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂,eq] using [subst_seriesFactor]
  exact hx

theorem spot_data (p D I W N A E J B m R k r H G Z C U s j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (he : Γ ⊢[PRAAx] couplingInputs p N A E m) (hk : Γ ⊢[PRAAx] lt k R)
    (hs : Γ ⊢[PRAAx] lt s (seriesCount p N J m R H))
    (h : Γ ⊢[PRAAx] neg (linearCell p D I W N A J B m R k r H s ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j (quo s (seriesStride p N J m R H))) :
    let T := seriesStride p N J m R H
    let i := quo s T
    let t := rem s T
    let a := spotSlot p N J m R i t j
    let z := spotDegree p N J m R k i t j
    let Y := spotTables p N J m R k H G Z C U
    Γ ⊢[PRAAx] seriesSpot p N A E J m k a z ⋏ tableReads (entry Y s) G Z C U a z j ⋏
      inst3 lastRows j (spotChoice p N J m R i t j) (cellWalk p N A J B m R k i t) ≐ entry (entry A a) z := by
  intro T i t a z Y
  have q := cell_spot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha he hk h hj
  have y := spot_table_at p N J m R k H G Z C U s hs
  exact .andI q.andE₁ (.andI (spot_reads p N J m R k i t G Z C U (entry Y s) j y hj) q.andE₂)

#print axioms slot_from_input
#print axioms spot_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
