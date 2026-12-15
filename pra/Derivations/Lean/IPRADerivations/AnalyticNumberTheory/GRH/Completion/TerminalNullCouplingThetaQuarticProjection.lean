import IPRADerivations.Algebra.FiniteSeries.QuarticReturn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicExtensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticRoutes

/-! # Resolve period-five rows in the lifted coefficient space at three

The data for the embedding, edge extension, Fourier matrix,
weights and linear return are all computed. The inputs still
include the actual row comparison and descent of the total sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (quartic_return)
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quartic_projection (u : PTm 2) (q I d Q b m K E A B Λ r s t a Z v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd (num 3) q)
    (hi : Γ ⊢[PRAAx] le one I) (hI : Γ ⊢[PRAAx] le I (inertDegree (num 3)))
    (inj : Γ ⊢[PRAAx] distinctResidues (num 5) Q K)
    (labels : Γ ⊢[PRAAx] labelRoutes (num 3) (num 5) Q K E A r)
    (perm : Γ ⊢[PRAAx] routes A B Q r) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let D := inertDegree p
    let F := two*(two*D)
    let L := volume Q b m
    let N := wordLength d L
    let x := quarticData q p D s t a
    let T := quarticRelation p p D s (pred p * primePowerInverse p one two)
    let w := quarticFifth p p D one s t
    let M := fourierForms p F T t w H Q b m K (frameInverse p H one)
    let W := fourierWeights H b m (H*(one*one))
    (Γ ⊢[PRAAx] jetMap quarticEmbedding N x Z ≐ weightedSum u q F N ((b*m)*H) W v) →
    (Γ ⊢[PRAAx] extendedRows projectBody u p F T t d L E
      (extendTable quarticEmbedding d r x Λ) r M ((b*m)*H) (pairT p F) v) →
    (Γ ⊢[PRAAx] projectJet p I N Z ≐ projectedCoupling p d Q b m E A Λ I r) := by
  intro p H D F L N x T w M W sum rows
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have pos := le_trans Common.one_le_two hp.andE₁
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hF := le_trans Common.one_le_two (doubled_degree _ (le_trans Common.one_le_two hJ))
  have back := quartic_return q p D I zero s t a hq pos hd hD hI
  have res := quartic_routes s t Q b m K E A B r inj labels perm
  exact linear_projection quarticEmbedding _ u p q F I T t d Q b m E A B Λ r M W ((b*m)*H) x _ v Z
    hp (le_trans Common.one_le_two hq) hd hi hF (double_relation_lt _ _ _ pos)
    perm res back.andE₁ back.andE₂ sum rows

#print axioms quartic_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
