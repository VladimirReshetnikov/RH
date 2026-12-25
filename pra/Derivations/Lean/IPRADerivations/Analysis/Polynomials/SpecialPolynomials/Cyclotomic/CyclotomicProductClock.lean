import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedPowerProduct
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RectangularSums

/-! # One precision for all products of two power columns

For each pair of exponents, include the cost of the monic reduction
and the cost of multiplying its remainder by the fixed column A. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open TerminalVacuumCyclotomicComputedProduct (paidClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pairClock (P A Q b c : PTm n) :=
  let h := phi P
  let G := basis h b
  let H := basis h c
  let D := productRemainder (cyclotomicRow P) G H h
  paidClock P G H (binaryLength Q) + paidClock P A D (binaryLength Q)

ipra_subst pairClock [phi,subst_basis,subst_paidClock,subst_binaryLength,
  subst_productRemainder,subst_cyclotomicRow]

private def productClockBody : PTm 3 :=
  let x : PTm 3 := var 2
  pairClock (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 0) (var 1)

def productClock (P A Q : PTm n) :=
  boxSum productClockBody (phi P) (phi P) (pairT P (pairT A Q))

ipra_subst productClock [phi,subst_boxSum]

theorem product_clock {P A Q p b c : PTm n}
    (hb : Γ ⊢[PRAAx] lt b (phi P)) (hc : Γ ⊢[PRAAx] lt c (phi P))
    (hp : Γ ⊢[PRAAx] le (productClock P A Q) p) :
    let h := phi P
    let G := basis h b
    let H := basis h c
    let D := productRemainder (cyclotomicRow P) G H h
    Γ ⊢[PRAAx] le (paidClock P G H (binaryLength Q)) p ⋏
      le (paidClock P A D (binaryLength Q)) p := by
  dsimp only
  let x := pairT P (pairT A Q)
  have atPair : Γ ⊢[PRAAx] inst3 productClockBody b c x ≐ pairClock P A Q b c := by
    dsimp only [x]
    ipra_eval [productClockBody,subst_pairClock]
  have row := le_congr ((Fubini.row_pt productClockBody b c x).eqTrans atPair)
    (oB_at productClockBody b (phi P) x).eqSymm (sum_term_le (rowB productClockBody) hc)
  have both := le_trans (le_trans row (sum_term_le (oB productClockBody) hb)) hp
  dsimp only [pairClock] at both
  exact .andI (le_trans (le_add_right _ _) both) (le_trans (le_add_left _ _) both)

#print axioms subst_pairClock
#print axioms productClock
#print axioms subst_productClock
#print axioms product_clock

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
