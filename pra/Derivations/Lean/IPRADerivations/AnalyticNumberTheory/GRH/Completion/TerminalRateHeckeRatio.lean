import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFourFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCombinations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeProjection

/-! # The signed lift comparison for a product of inverse Gram ratios

The transfer to the scalar comparison uses just the main ratios and the
ramified row. The projection, auxiliary and residual factors appear only
in the individual height bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open SignedPrimeHeight (Projection finiteValues combine prime_combine prime_refl prime_trans
  finite_arch Scale atIndex indexed realAt row bound)
open TerminalDeterminantProduct (primeMajorant)

variable {Γ : List (Fm PTm 1)}

def ratioRows (A : NormInput) (P : Projection 2) (u w : PTm 2) : InverseRows :=
  mainRows A P (finiteValues (reciprocal u)) (finiteValues (P.residual u)) (finiteValues w)

def ratioFees (A : NormInput) (P : Projection 2) (a w : PTm 2) (n m : PTm 1) :=
  let b := combine ((finiteValues (P.ratio a A.values)).feeSum n)
    ((finiteValues w).feeSum (num 5*m)) one
  combine b b one

theorem ratio_fees (A : NormInput) (P : Projection 2) (a u w : PTm 2) (m : PTm 1)
    {d n N : PTm 1}
    (image : Γ ⊢[PRAAx] P.tests n N d)
    (guard : Γ ⊢[PRAAx] Projection.ratioGuards a A.values u n N) :
    Γ ⊢[PRAAx] primeMajorant (ratioFees A P a w n m) ((ratioRows A P u w).fees n m) N := by
  have main := P.ratio_majorant a A.values u image guard
  have all := prime_combine one main (prime_refl ((finiteValues w).feeSum (num 5*m)) N)
  exact prime_combine one all all

theorem ratio_arch (A : NormInput) (P : Projection 2) (u w : PTm 2) (n m : PTm 1) :
    ZT.toZ Γ ((ratioRows A P u w).arch n m) = 0 := by
  simp only [InverseRows.arch,ratioRows,mainRows,ZT.toZ_mul,ZT.toZ_add,finite_arch]
  ring

def ratioParts (A : NormInput) (P : Projection 2) (u w : PTm 2) (h : ZT 1) (charges : ZB) : Parts :=
  ⟨h,charges,ratioRows A P u w⟩

theorem ratio_parts (A : NormInput) (P : Projection 2) (a u w : PTm 2)
    (h : ZT 1) (charges : ZB) (s : Scale) (Y R : ZB) (T f m b N r β n J units v : PTm 1)
    {d : PTm 1}
    (cmp : indexed Γ m ⊢[PRAAx] bound s.index h charges (ZT.ofNat (atIndex v*(num 3*
      arch (atIndex T) (atIndex f) (atIndex m) (atIndex b)+atIndex r*atIndex β))))
    (tests : indexed Γ m ⊢[PRAAx] (ratioRows A P u w).tests s.index (atIndex n)
      (atIndex m) (atIndex N) (atIndex T) (atIndex β) (atIndex J) (atIndex units))
    (real : indexed Γ m ⊢[PRAAx] zle (realAt Y) h)
    (finite : indexed Γ m ⊢[PRAAx] primeMajorant (row R one)
      (combine charges (ratioFees A P a w (atIndex n) (atIndex m)) (atIndex v)) s.index.N)
    (image : indexed Γ m ⊢[PRAAx] P.tests (atIndex n) s.index.N d)
    (guard : indexed Γ m ⊢[PRAAx] Projection.ratioGuards a A.values u (atIndex n) s.index.N) :
    indexed Γ m ⊢[PRAAx] (ratioParts A P u w h charges).tests s Y R T f m b N r β n J units v := by
  have combined := prime_trans finite (prime_combine (atIndex v) (prime_refl charges s.index.N)
    (ratio_fees A P a u w (atIndex m) image guard))
  refine .andI cmp (.andI tests (.andI ?_ combined))
  refine zle_congr rfl ?_ real
  simp only [ratioParts,ZT.toZ_add,ZT.toZ_mul,ratio_arch]
  ring

#print axioms ratio_fees
#print axioms ratio_arch
#print axioms ratio_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
