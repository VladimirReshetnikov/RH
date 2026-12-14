import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # Lift all period-five correction rows at three

Use the root at precision 3^k and its actual reduction. The input
coefficient test is independent of the number of sites and rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse subst_primePowerInverse)
open LeanProofs.IPRA.Algebra
open MinorSubst (volume)
open Primes (prime)
open ModularArithmetic (frameInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quartic_resolution (u : PTm 2) (k I d Q b m K A B T s t v C X Y : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] le one I)
    (hI : Γ ⊢[PRAAx] le I (inertDegree (num 3)))
    (hT : Γ ⊢[PRAAx] le T d) (cut : Γ ⊢[PRAAx] lt d (pw (num 3) T))
    (inj : Γ ⊢[PRAAx] distinctResidues (num 5) Q K)
    (labels : Γ ⊢[PRAAx] labelRoutes (num 3) (num 5) Q K (positiveGaps two T) A T)
    (perm : Γ ⊢[PRAAx] routes A B Q T) :
    let p : PTm n := num 3
    let q := pw p k
    let H : PTm n := num 5
    let D := inertDegree p
    let F := two*(two*D)
    let L := volume Q b m
    let N := wordLength d L
    let a := pred q * primePowerInverse p k two
    let R := quarticRelation q p D s a
    let r := residueRelation q p F R
    let x := quarticData q p D s t a
    let y := pairT (quarticReturn q p D zero s a) (pairT p I)
    let g := coeffChain quarticRetraction projectBody
    let Z := quarticFifth q p D k s t
    let P := fourierForms q F R t Z H Q b m K (frameInverse p H one)
    let W := fourierWeights H b m (H*(one*one))
    let Λ := inertTable p F r t T C X
    (Γ ⊢[PRAAx] projectedTable u p F d v (inertSeries p F r t d C X)) →
    (Γ ⊢[PRAAx] jetMap quarticEmbedding N x Y ≐
      weightedSum (liftedBody u) q F N ((b*m)*H) W (liftedData q F R t d L P v)) →
    (Γ ⊢[PRAAx] projectJet p I N Y ≐
      projectedCoupling p d Q b m (positiveGaps two T) A (returnedTable g p F d T y Λ) I T) := by
  intro p q H D F L N a R r x y g Z P W Λ coeff sum
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw hk)
  have hd := ModularArithmetic.base_divides_power p k hp.andE₁ hk
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hF := le_trans Common.one_le_two (doubled_degree _ (le_trans Common.one_le_two hJ))
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := double_relation_lt _ _ _ (le_trans Common.one_le_two hq)
  have root := quartic_separation q k s t hk (.eqRefl _)
  have hH : Γ ⊢[PRAAx] le one H := num_le (a := 1) (b := 5) (by decide)
  have unit : Γ ⊢[PRAAx] neg (dvd p H) :=
    .impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have h1 : Γ ⊢[PRAAx] neg (dvd p one) :=
    .impI (not_dvd_num 1 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have norm := ModularArithmetic.frame_normalization p H H H one hp (.eqRefl _) unit h1
  have back := quartic_return q p D I zero s t a hq pos hd hD hI
  have red := projected_output quarticRetraction p I (quarticReturn q p D zero s a) pos
  exact full_resolution quarticEmbedding g u q p F I R t t d Q b m K A B T Z H
    (frameInverse p H one) (H*(one*one)) x y v C X Y hq hp hd hi hF hR hT cut hH root
    perm labels inj norm back.andE₁ red back.andE₂ coeff sum

#print axioms quartic_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
