import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackDensity

/-! Combine two probes instead of requiring one invertible
frequency digit. In particular 5·2+1·3≡1 modulo 6. The modular
sum of words preserves the ambient digit bound, irrespective
of the size of the two Bézout coefficients. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

theorem add (T : PTm 2) (q d f b v w z j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (Doubled.forward T q d f b (vector q d one v w) z j) q ≐
      rem (Doubled.forward T q d f b v z j + Doubled.forward T q d f b w z j) q := by
  apply split_sum (Doubled.forwardBody T) _ _ _ _ _ hq
  ipra_enter [_hl] with [hq] using [subst_bundle,subst_vector]
  refine (congrAp2 remF (Doubled.forward_at T _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (congrAp2 remF (congrAdd (Doubled.forward_at T _ _ _ _ _ _ _)
      (Doubled.forward_at T _ _ _ _ _ _ _)) (.eqRefl _)).eqSymm)
  exact multiply _ _ _ _ _ hq (linear_add _ _ _ _ _ _ hq)

def combination (q b t r u v : PTm n) :=
  rem (u*digit q b t+v*digit q b r) q ≐ rem one q

def joint (S d m q t r u v i : PTm n) :=
  vector q d one (word S d q (factor q*u) (t*m+i)) (word S d q (factor q*v) (r*m+i))

ipra_subst combination [subst_digit]
ipra_subst joint [subst_vector,subst_word,subst_factor]

theorem bound (S d m q t r u v i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (joint S d m q t r u v i) (pw q d) :=
  vector_lt _ _ _ _ _ hq

theorem combined (T : PTm 2) (C : PTm 3) (q d m f z u v t r b i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (room : Γ ⊢[PRAAx] le (f*m) d)
    (ht : Γ ⊢[PRAAx] lt t f) (hr : Γ ⊢[PRAAx] lt r f)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (integers : Γ ⊢[PRAAx] integral (stack T C d m f z) d)
    (unit : Γ ⊢[PRAAx] coprime (disc (stack T C d m f z) d q) q)
    (e : Γ ⊢[PRAAx] combination q b t r u v) :
    let S := stack T C d m f z
    Γ ⊢[PRAAx] rem (Doubled.forward T q d f b (joint S d m q t r u v i) z j) q ≐
      rem (factor q*eqb i j) q := by
  dsimp only
  have p := Common.pos_of_two_le hq
  have a := selected T C _ _ _ _ _ (factor q*u) t b _ _ hq room ht hi hj integers unit
  have g := selected T C _ _ _ _ _ (factor q*v) r b _ _ hq room hr hi hj integers unit
  unfold combination at e
  have c := (rem_mul_congr p (.eqRefl (rem (factor q*eqb i j) q)) e).eqTrans
    (congrAp2 remF ((mul_comm _ _).eqTrans (one_mul _)) (.eqRefl _))
  refine (add T q d f b (word (stack T C d m f z) d q (factor q*u) (t*m+i)) (word (stack T C d m f z) d q (factor q*v) (r*m+i)) z j hq).eqTrans ((rem_add_congr p a g).eqTrans ?_)
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans c

#print axioms add

end Stack

end Cofactor

#print axioms Cofactor.Stack.combined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
