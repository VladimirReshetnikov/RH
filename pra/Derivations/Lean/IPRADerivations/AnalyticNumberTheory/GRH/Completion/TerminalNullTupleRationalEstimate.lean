import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleRational

/-! The single-coordinate comparison suffices with a prime-integral rational
jet of any degree above the requested threshold. Its expansion may depend
on the model and on the surviving coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalJetDivisibility (degreeExponent homogeneous factorialTerms)
open TerminalJetExponential (rationalJet homogeneous_rational_jet)
open RationalDeterminantPrimeIntegral (integralTerms)
open RationalNormalForm (denominator_positive)
open SpreadCodedPAdicIntegrality (sDivisible)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (hp : prime a.p ∈ theory M x)
    (D I C d w : PTm 1) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
include hp hs perm lim

theorem of_rational_order (q cost z y b N L : PTm 1) (hq : nonzero q ∈ theory M x)
    (live : (rem z (pw a.p (succ (val a.p (scaledTarget a.p a.J D I d w a.cost q)))) ≐ zero) ∉ theory M x)
    (hd : le d b ∈ theory M x) (hc : le (N*L) cost ∈ theory M x)
    (hy : sDivisible a.p (degreeExponent a.p L N b) y ∈ theory M x)
    (eq : matchesJet a.p (val a.p (scaledTarget a.p a.J D I d w a.cost q))
      (denominatorOf q) z y ∈ theory M x) :
    clearedEstimate a.p a.J D I C d cost w a.fees q ∈ theory M x := by
  have nz : neg (rem z (pw a.p (succ (val a.p (scaledTarget a.p a.J D I d w a.cost q)))) ≐ zero)
      ∈ theory M x := live
  have data := ipra_uses [hd, hc, hy, eq, nz]
  have use := prepend hp (prepend hs (prepend perm (prepend lim (prepend hq data))))
  apply of_derivation use
  have order := rational_order _ _ _ _ _ _ _ _ _ _ (item use 0) (denominator_positive q)
    (item use 7) (item use 5) (item use 6) (item use 8) (item use 9)
  have shift := val_p_factor a.p (zabs (numeratorOf q)) (a.shift D I d w) (item use 0) (item use 4)
  exact recover_price a.p a.J D I C d cost w a.cost a.fees q
    (item use 0) (item use 1) (a.price (item use 0) (item use 2) (item use 3))
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrAdd shift (.eqRefl _))) order)

theorem of_rational_jet (q cost z : PTm 1) (hq : nonzero q ∈ theory M x)
    (live : (rem z (pw a.p (succ (val a.p (scaledTarget a.p a.J D I d w a.cost q)))) ≐ zero) ∉ theory M x)
    (A G : PTm 2) (Q : ZB) (N b L m y : PTm 1)
    (hd : le d b ∈ theory M x) (hc : le (inst1 N y*L) cost ∈ theory M x)
    (small : lt b (pw a.p L) ∈ theory M x) (hom : homogeneous A Q N b m y ∈ theory M x)
    (hg : integralTerms G a.p y m ∈ theory M x)
    (eq : matchesJet a.p (val a.p (scaledTarget a.p a.J D I d w a.cost q))
      (denominatorOf q) z (rationalJet (factorialTerms A N) G Q m y) ∈ theory M x) :
    clearedEstimate a.p a.J D I C d cost w a.fees q ∈ theory M x := by
  have use := ipra_uses [hp, small, hom, hg]
  exact a.of_rational_order hp D I C d w hs perm lim q cost z _ b _ L hq live hd hc
    (of_derivation use (homogeneous_rational_jet A G Q N a.p L b m y
      (item use 0) (item use 1) (item use 2) (item use 3))) eq

#print axioms of_rational_order
#print axioms of_rational_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
