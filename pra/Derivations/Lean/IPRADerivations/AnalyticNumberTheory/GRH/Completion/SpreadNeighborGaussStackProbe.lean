import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStack

/-! One adjugate word now pairs against all f trace components,
isolating a single component t and coordinate i. The word does
not require the weighted combination to be invertible. -/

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
open GaussianRationalMatrixFiniteSums (subst_scalarData)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

theorem slot {X M q d u a j k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] lt k d)
    {c : PTm n} (e : Γ ⊢[PRAAx] cell M k c ≐ cell X j k) :
    Γ ⊢[PRAAx] rem (residue (cell X j k) q * digit q (word M d q u a) k) q ≐
      rem (multiplier M d q u * (residue (cell (adjugate M d) a k) q * residue (cell M k c) q)) q := by
  have z : Γ ⊢[PRAAx] residue (cell X j k) q ≐ residue (cell M k c) q := by
    ipra_rw [e] using [subst_residue]
  have p := Common.pos_of_two_le hq
  have v := (congrAp2 remF (read M d q u a k hq hk) (.eqRefl _)).eqTrans (rem_rem' _ p)
  exact (rem_mul_congr p (congrAp2 remF z (.eqRefl _)) v).eqTrans
    (congrAp2 remF ((mul_comm _ _).eqTrans (mul_assoc _ _ _)) (.eqRefl _))

theorem scale_hit (T : PTm 2) (C : PTm 3) (q d m f z u a ℓ j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (room : Γ ⊢[PRAAx] le (f*m) d)
    (ha : Γ ⊢[PRAAx] lt a d) (hl : Γ ⊢[PRAAx] lt ℓ f) (hj : Γ ⊢[PRAAx] lt j m)
    (integers : Γ ⊢[PRAAx] integral (stack T C d m f z) d)
    (unit : Γ ⊢[PRAAx] coprime (disc (stack T C d m f z) d q) q) :
    let S := stack T C d m f z
    Γ ⊢[PRAAx] rem (linear (trace T ℓ z) q d (word S d q u a) j) q ≐
      rem (u*eqb a (ℓ*m+j)) q := by
  dsimp only
  refine Prf.eqTrans ?_ (pay u hq integers ha (le_trans (Order.mul_add_lt_mul hl hj) room) unit)
  apply scaled_sum _ _ _ _ _ _ _ hq
  ipra_enter [hk] with [hq,room,hl,hj] using [subst_stack,subst_trace,subst_multiplier,subst_word,
    subst_rowData,subst_scalarData,subst_adjugate]
  refine (congrAp2 remF (coefficient_at _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _) (term_at _ _ _ _ _ _)) (.eqRefl _)).eqSymm)
  exact slot hq hk (stacked T C _ _ _ _ _ _ _ room hk hl hj)

theorem address (t ℓ m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] eqb (t*m+i) (ℓ*m+j) ≐ eqb t ℓ*eqb i j := by
  ipra_rcases eq_or_ne (t*m+i) (ℓ*m+j) as hit | miss with [hi,hj]
  · have a := euclid_unique ((congrAdd (mul_comm _ t) (.eqRefl _)).eqTrans
      (hit.eqTrans (congrAdd (mul_comm ℓ _) (.eqRefl _)))) hi hj
    ipra_rw [eqb_of_eq hit,eqb_of_eq a.andE₁,eqb_of_eq a.andE₂,one_mul]
  · ipra_rw [eqb_of_ne miss]
    ipra_rcases eq_or_ne t ℓ as yes | no with [miss]
    · have v : (t ≐ ℓ) :: neg (t*m+i ≐ ℓ*m+j) :: Γ ⊢[PRAAx] neg (i ≐ j) :=
        .impI (miss.wk.impE (congrAdd (congrMul yes.wk (.eqRefl _)) Prf.hyp0))
      ipra_rw [eqb_of_ne v,mul_zero]
    · ipra_rw [eqb_of_ne no,zero_mul]

#print axioms address

end Stack

end Cofactor

#print axioms Cofactor.Stack.scale_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
