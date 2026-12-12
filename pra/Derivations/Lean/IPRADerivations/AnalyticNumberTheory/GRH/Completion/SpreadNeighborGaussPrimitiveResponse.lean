import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrimitiveWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackScale

/-! At prefix length t the response of the packed probe is
the prescribed diagonal scalar times gcd(q,b₀,…,bₜ₋₁).
Every contraction uses the same full frequency b, since each
new adjugate row annihilates the other components. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open PowerResidue (bC bS bT)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

namespace BezoutWord

def response (T : PTm 2) (S q d m f z b i j t : PTm n) :=
  rem (Doubled.forward T q d f b (folded S d m q b i t) z j) q ≐
    rem (factor q*eqb i j*content q b t) q

ipra_subst response [subst_folded,Doubled.subst_forward,subst_factor,subst_content]

theorem initial (T : PTm 2) (S q d m f z b i j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] response T S q d m f z b i j zero := by
  unfold response
  ipra_rw [folded_zero,forward_zero,content_zero] using [Doubled.subst_forward]
  exact ((congrAp2 remF ((mul_comm _ _).eqTrans (zero_add _).eqSymm) (.eqRefl _)).eqTrans
    (rem_add_mul' (Common.pos_of_two_le hq))).eqSymm

theorem transition (T : PTm 2) (C : PTm 3) (q d m f z b i j t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (room : Γ ⊢[PRAAx] le (f*m) d)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (integers : Γ ⊢[PRAAx] integral (stack T C d m f z) d)
    (unit : Γ ⊢[PRAAx] coprime (disc (stack T C d m f z) d q) q)
    (ht : Γ ⊢[PRAAx] lt t f)
    (ih : Γ ⊢[PRAAx] response T (stack T C d m f z) q d m f z b i j t) :
    Γ ⊢[PRAAx] response T (stack T C d m f z) q d m f z b i j (succ t) := by
  let S := stack T C d m f z
  let a := content q b t
  let r := digit q b t
  let u := first q a r
  let v := second q a r
  let w := folded S d m q b i t
  have p := Common.pos_of_two_le hq
  have left := (scale T q d f b u w z j hq).eqTrans (rem_mul_congr p (.eqRefl _) ih)
  have right := selected T C _ _ _ _ _ (factor q*v) t b _ _ hq room ht hi hj integers unit
  have h := (rem_mul_congr p (.eqRefl (rem (factor q*eqb i j) q)) (combine_gcd q a r hq))
  unfold response
  ipra_rw [folded_succ,content_succ] using [Doubled.subst_forward]
  refine (add T q d f b (vector q d u zero w) (word S d q (factor q*v) (t*m+i)) z j hq).eqTrans
    ((rem_add_congr p left right).eqTrans ?_)
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans h

theorem prefix_response (T : PTm 2) (C : PTm 3) (q d m f z b i j t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (room : Γ ⊢[PRAAx] le (f*m) d)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (integers : Γ ⊢[PRAAx] integral (stack T C d m f z) d)
    (unit : Γ ⊢[PRAAx] coprime (disc (stack T C d m f z) d q) q) :
    Γ ⊢[PRAAx] le t f ⟶ response T (stack T C d m f z) q d m f z b i j t := by
  ipra_binduct t using [subst_response,subst_stack]
  · exact .impI (initial T _ _ _ _ _ _ _ _ _ hq.wk)
  · ipra_step [ih] with [hq,room,hi,hj,integers,unit] using
      [subst_stack,subst_integral,subst_coprime,subst_disc,subst_response]
    ipra_enter [ht] with [ih,hq,room,hi,hj,integers,unit]
    exact transition T C _ _ _ _ _ _ _ _ _ hq room hi hj integers unit ht
      (ih.impE (le_of_lt ht))

end BezoutWord

end Stack

end Cofactor

#print axioms Cofactor.Stack.BezoutWord.prefix_response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
