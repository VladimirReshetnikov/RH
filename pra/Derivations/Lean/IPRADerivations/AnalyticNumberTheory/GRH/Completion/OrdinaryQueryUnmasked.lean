import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalLevelCap
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.TwistPrimeResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelFinalPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSharp
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport

/-! # A cubic saving on the full principal sum

The twist splits below eleven, removing those primes from the
principal sum. At rank D, the denominator of the sampled base
logarithm H/D, the loss coefficient is at least 54 H. The signed
loss is at least
107 φ H² / 54 times the principal sum. Keeping the full column produces
a deduction of 107 φ H³ against a coefficient of 2 D³ times the
lift count. No floor is needed in the ratio between these terms. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_01 prime_of_isP)
open OrdinaryInvolutionBounded (principal_fubini)
open Primes (prime)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid subst_valid)
open private boost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport

variable {n : ℕ} {Γ : List (Fm PTm n)} (z : SourceData)

open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)

theorem principal_square_at (p y c u : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (slots : Γ ⊢[PRAAx] scalarAt z.placeCount y ≐ c*u)
    (hd : Γ ⊢[PRAAx] prime (scalarAt z.twist y))
    (cls : Γ ⊢[PRAAx] rem (scalarAt z.twist y) (num 8) ≐ num 7)
    (div : Γ ⊢[PRAAx] dvd (num 18480) (two*(scalarAt z.twist y+one)))
    (hm : Γ ⊢[PRAAx] le one (scalarAt z.lifts y)) :
    let H := scalarAt z.baseLogNum y
    Γ ⊢[PRAAx] le (num 107*u*(H*H)*inst2 (principal z) p y)
      (num 54*inst2 z.signed.neg p y) := by
  intro H
  have pos := le_trans Common.one_le_two hp.andE₁
  have gain := principal_level_cap z y c hp hq read hd cls div
  have mult := boost (scalarAt z.lifts y) p hm
  ipra_cases (small_or_zero z p y ok hp) as [chosen,off] with [pos,gain,mult,slots]
  · have loss := (small_loss z p y pos chosen).eqTrans
      (congrMul (congrMul (congrMul (congrMul (.eqRefl _) slots) (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
    apply Common.mul_cancel_le pos
    ipra_le [H] 𝔞 (u*H*H)*sl gain +
      𝔞 (num 216*fact (scalarAt z.far y)*c*u*(scalarAt z.near y*scalarAt z.base y)*(H*H))*sl mult
      with 54*natEq loss
  ipra_rw [off.andE₁]
  ipra_le!

theorem principal_square_total {Δ : List (Fm PTm 1)} (N c u B L y : PTm 1)
    (ok : Δ ⊢[PRAAx] valid z y)
    (hq : Δ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Δ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (slots : Δ ⊢[PRAAx] scalarAt z.placeCount y ≐ c*u)
    (hd : Δ ⊢[PRAAx] prime (scalarAt z.twist y))
    (cls : Δ ⊢[PRAAx] rem (scalarAt z.twist y) (num 8) ≐ num 7)
    (div : Δ ⊢[PRAAx] dvd (num 18480) (two*(scalarAt z.twist y+one)))
    (hm : Δ ⊢[PRAAx] le one (scalarAt z.lifts y)) :
    let w := column B L
    let H := scalarAt z.baseLogNum y
    Δ ⊢[PRAAx] le (num 107*u*(H*H)*classOne z w N y)
      (num 54*ap2 (sumF (z.signed.neg*w)) N y) := by
  intro w H
  refine le_congr (congrMul (.eqRefl (num 107*u*(H*H))) (principal_fubini z w N y))
    (.eqRefl _) ?_
  dsimp only [H]
  ipra_sum_lin on N [_hi] with [ok,hq,read,slots,hd,cls,div,hm]
    using [subst_valid,subst_scalarAt,subst_prime,subst_dvd,rem,subst_ap2]
  ipra_scope p sh Θ shifting [y,c,u]
  let h := scalarAt z.baseLogNum y'
  let X := inst2 (principal z) p y'
  let Y := inst2 z.signed.neg p y'
  change Θ ⊢[PRAAx] le (num 107*u'*(h*h)*(X*inst2 w p y')) (num 54*(Y*inst2 w p y'))
  ipra_cases (isP_01 p) as [off,on] with [ok,hq,read,slots,hd,cls,div,hm]
  · ipra_scope _ _ Ξ
    have hz : Ξ ⊢[PRAAx] inst2 w p y' ≐ zero := by
      simp only [w,column,inst2,TerminalGainWeight.subst_log,subst_scalarAt,Syn.subst_var,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      unfold TerminalGainWeight.log
      exact mul_eq_zero_of_left off
    ipra_rw [hz]
    ipra_le!
  have row := principal_square_at z p y' c' u' ok (prime_of_isP on) hq read slots hd cls div hm
  ipra_le [X,Y,h] 𝔞 (inst2 w p y')*sl row

#print axioms principal_square_at
#print axioms principal_square_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open RationalLogarithmRate (lowerMeshDen_positive)
open SpreadSelectionCount (stepCount le_step_count)
open TerminalDeterminantProduct (principal_square_total principal zero_at_split)
open TerminalGainCofinalPlaces (fibre_read)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)

variable {Γ : List (Fm PTm 1)} (q : Request) (M B L : PTm 1)

theorem unmasked_cubic_loss (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := sampleSource q M
    let D := z.baseLogDen
    let H := z.baseLogNum
    let t := stepCount D one H D
    let w := column B L
    Γ ⊢[PRAAx] le (num 107*phi q.movingInputs.leftModulus*H*H*H*classOne z w z.far (var 0))
      (num 18*t*unitLoss z w z.far) := by
  intro z D H t w
  let c := totalPlaceCount cutoffCoordinate
  have hq : Γ ⊢[PRAAx] le two q.movingInputs.leftModulus := by rw [query_modulus q]; ipra_le!
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  let d := q.movingInputs.twist
  have src := ((q.supply_sources q.tailOrder).impI.ofNil.impE guard).andE₁
  have hp : Γ ⊢[PRAAx] Primes.prime d := src.andE₂.andE₁
  have orig : Γ ⊢[PRAAx] dvd (num 18480) q.movingInputs.leftModulus := by
    rw [query_modulus q]
    exact dvd_refl _
  have cls := PrincipalLevelModulus.twist_residue _ d src.andE₁
    (SelectedLevelFinalPrime.sixteen_of_orig _ orig) guard.andE₂.andE₁
  have paid := principal_square_total z z.far c (phi q.movingInputs.leftModulus) B L (var 0)
    (sample_source_valid q M guard)
  simp only [at_variable] at paid
  have row := paid hq (fibre_read q.movingInputs.leftModulus cutoffCoordinate) (.eqRefl _)
    hp cls (dvd_trans_all orig guard.andE₂.andE₁) hm
  have steps : Γ ⊢[PRAAx] le (num 3*H) t :=
    le_step_count D one H D _ (le_refl _) (lowerMeshDen_positive _ _) (by ipra_le!)
  ipra_le [H,w,unitLoss] 𝔞 H*sl row + 𝔞 (num 18*unitLoss z w z.far)*sl steps

def unmaskedPrice : ZT 1 :=
  let z := sampleSource q M
  let D := z.baseLogDen
  let H := z.baseLogNum
  let w := column B L
  let X := classOne z w z.far (var 0)
  ⟨orderScale q M*z.rank*D*z.lifts*X,
    orderScale q M*phaseDeductions q D D M z.far w +
      z.rank*(num 107*phi q.movingInputs.leftModulus*H*H*H)*X⟩

theorem phase_places_le_unmasked (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := sampleSource q M
    let D := z.baseLogDen
    Γ ⊢[PRAAx] zle (phasePlaces q D D M B L z.far (column B L)) (unmaskedPrice q M B L) := by
  intro z D
  have saving := unmasked_cubic_loss q M B L guard
  ipra_zle [unmaskedPrice,phasePlaces,z,D] 𝔞 z.rank*sl saving

theorem ranked_price_le_unmasked (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (paid : Γ ⊢[PRAAx] endpointsPaid q M B L (sampleSource q M).far) :
    let z := sampleSource q M
    let D := z.baseLogDen
    Γ ⊢[PRAAx] zle (rankedPrice q D D M B L z.far) (ZT.ofNat B*unmaskedPrice q M B L) := by
  intro z D
  have first := ranked_price_le_places q D D M B L _ (lowerMeshDen_positive _ _) paid
  have second := phase_places_le_unmasked q M B L guard
  ipra_zle [D,z] zsl first + 𝔞 B*zsl second

#print axioms unmasked_cubic_loss
#print axioms phase_places_le_unmasked
#print axioms ranked_price_le_unmasked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
