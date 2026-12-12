import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackProbe

/-! A single unit digit of the frequency is sufficient with a
simultaneous completion. Its inverse normalizes the one surviving
term of the weighted sum. The characteristic-three factor is kept. -/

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
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborNormalize (inverse subst_inverse)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

theorem selected (T : PTm 2) (C : PTm 3) (q d m f z u t b i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (room : Γ ⊢[PRAAx] le (f*m) d)
    (ht : Γ ⊢[PRAAx] lt t f) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (integers : Γ ⊢[PRAAx] integral (stack T C d m f z) d)
    (unit : Γ ⊢[PRAAx] coprime (disc (stack T C d m f z) d q) q) :
    let S := stack T C d m f z
    Γ ⊢[PRAAx] rem (Doubled.forward T q d f b (word S d q u (t*m+i)) z j) q ≐
      rem ((u*eqb i j)*digit q b t) q := by
  dsimp only
  have e := (sum_delta (Γ := Γ) (x := pairT q b) unpack ht).eqTrans (unpack_at _ _ _)
  refine Prf.eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _) e) (.eqRefl _))
  apply scaled_sum _ _ _ _ _ _ _ hq
  ipra_enter [hl] with [hq,room,ht,hi,hj,integers,unit] using [subst_stack,subst_word,subst_bundle,
    subst_integral,subst_coprime,subst_disc]
  rw [inst2_dB]
  ipra_rw [Doubled.forward_at,fst_pair,snd_pair,unpack_at]
  have v := scale_hit T C _ _ _ _ _ (Syn.shift u) _ _ _ hq room
    (le_trans (Order.mul_add_lt_mul ht hi) room) hl hj integers unit
  unfold Syn.shift at v
  refine (rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _) v).eqTrans ?_
  ipra_rw [address _ _ _ _ _ hi hj]
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

def scale (q b t : PTm n) := factor q * inverse (digit q b t) q
ipra_subst scale [subst_digit,subst_factor,subst_inverse]

theorem normalize (q b t a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (unit : Γ ⊢[PRAAx] coprime (digit q b t) q) :
    Γ ⊢[PRAAx] rem ((scale q b t*a)*digit q b t) q ≐ rem (factor q*a) q := by
  unfold scale inverse
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    (PowerResidue.mul_inv_rem hq unit _)

#print axioms normalize

end Stack

end Cofactor

#print axioms Cofactor.Stack.selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
