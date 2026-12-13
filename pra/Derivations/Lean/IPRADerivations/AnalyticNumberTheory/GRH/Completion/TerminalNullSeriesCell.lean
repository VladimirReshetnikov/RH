import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesTerm

/-! Decode an actual nonzero cell. V is the common grade denominator
before multiplication by D, and W is the polynomial prefactor. The
exponent table is read directly from the choice word. -/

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

def cellWord (M R i t : PTm n) := picksWord M i (rem t (mixWidth M R i))
ipra_subst cellWord

def cellWalk (p N A J B m R k i t : PTm n) :=
  let M := xiChoices p N J m
  let w := mixWidth M R i
  let v := routeWord M R i (monus k (quo t w)) (rem t w)
  xiWalk p N A J B m R v
ipra_subst cellWalk

def cellScale (M W R i t x : PTm n) :=
  multiply (entry W (quo t (mixWidth M R i))) (pickProduct multiplierRows M i (cellWord M R i t) x)
ipra_subst cellScale

def cellIndices (p N J m R i t : PTm n) :=
  let M := xiChoices p N J m
  chosenTable N (repeatedCount p J m) M J (cellWord M R i t) i
ipra_subst cellIndices

def cellFactors (p V D I N A J B m R k i t Y : PTm n) :=
  let M := xiChoices p N J m
  seriesFactors p V D I (fstT (fstT Y)) (sndT (fstT Y)) (fstT (sndT Y)) (sndT (sndT Y))
    M (cellWord M R i t) (cellWalk p N A J B m R k i t) i
ipra_subst cellFactors

def livePack (p V D I W N A J B m R k i t Y : PTm n) :=
  let M := xiChoices p N J m
  seriesPack p V D I (cellIndices p N J m R i t)
    (fstT (fstT Y)) (sndT (fstT Y)) (fstT (sndT Y)) (sndT (sndT Y)) i
    (cellScale M W R i t (cellWalk p N A J B m R k i t))
ipra_subst livePack

def routedPack (p V D I W N A J B m R k r i t Y : PTm n) :=
  select (eqb (xiCell p D I W N A J B m R k r i t) scalarZero)
    (livePack p V D I W N A J B m R k i t Y) emptyPack
ipra_subst routedPack

theorem live_pack_term (p V D I W N A J B m R k r i t Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N)) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero))
    (hf : Γ ⊢[PRAAx] cellFactors p V D I N A J B m R k i t Y) :
    let v := livePack p V D I W N A J B m R k i t Y
    Γ ⊢[PRAAx] integral p (powerScalar v) ⋏
      xiCell p D I W N A J B m R k r i t ≐ powerTerm p V D v := by
  intro v
  have split := (xi_cell_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha hw hk h).andE₂.andE₂
  have e := series_pack_term p V D I (cellIndices p N J m R i t)
    (fstT (fstT Y)) (sndT (fstT Y)) (fstT (sndT Y)) (sndT (sndT Y))
    (xiChoices p N J m) (cellWord (xiChoices p N J m) R i t) (cellWalk p N A J B m R k i t) i
    (cellScale (xiChoices p N J m) W R i t (cellWalk p N A J B m R k i t)) hp hV hD split.andE₁ hf
  exact .andI e.andE₁ (split.andE₂.eqTrans e.andE₂.eqSymm)

#print axioms live_pack_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
