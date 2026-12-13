import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotColumn

/-! The signed determinant coefficient at any chosen word is exactly its sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct count)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress)
open TerminalBorderingSelectedLabel (pairedPrefix)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow)
open HeckeColengthResidueDeterminant (signTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_isolate (q u E R b m N s : PTm n)
    (hu : Γ ⊢[PRAAx] le one u)
    (hb : Γ ⊢[PRAAx] le two b) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (rows : Γ ⊢[PRAAx] distinct R m)
    (hs : Γ ⊢[PRAAx] lt s (count m)) :
    Γ ⊢[PRAAx] addressSum q u E b m (u * termAddress E b m (wordCode m s) m) ≐ signTerm q m s := by
  let l := u * termAddress E b m (wordCode m s) m
  refine (isolate_term signedAddressBody (count m) s (addressParams q u E b m l) hs ?_).eqTrans
    ((signed_address_at q u E b m l s).eqTrans
      ((congrMul (.eqRefl _) (eqb_of_eq (.eqRefl l))).eqTrans (Common.mul_one_right' _).eqSymm))
  dsimp only [l]
  ipra_enter [ht,ne] with [hu,hb,paired,below,rows,hs] using
    [subst_addressParams,subst_termAddress,subst_wordCode]
  ipra_scope t sh Δ shifting [q,u,E,R,b,m,N,s]
  refine (signed_address_at _ _ _ _ _ _ _).eqTrans ?_
  unfold signedAddress
  refine (congrMul (.eqRefl _) (eqb_of_ne (.impI ?_))).eqTrans (mul_zero _)
  exact ne.wk.impE (twist_address_unique E' R' b' m' t s' N' hb.wk paired.wk below.wk rows.wk
    ht.wk hs.wk (Common.mul_cancel_eq (Common.pos_of_one_le hu.wk) Prf.hyp0.eqSymm))

#print axioms twist_isolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
