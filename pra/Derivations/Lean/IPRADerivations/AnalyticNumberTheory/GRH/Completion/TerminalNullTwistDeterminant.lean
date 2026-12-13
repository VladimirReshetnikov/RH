import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistIsolate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairCongruence

/-! Every paired determinant with distinct rows has nonzero reduction.
The first retained word alone supplies a unit coefficient in any dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct count parity parity_cases words_nonempty)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open TerminalFillingPolynomialMinor (termAddress)
open TerminalBorderingSelectedLabel (pairedPrefix)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow)
open SourceCoefficientReductionPivotDigits (word_label_range)
open HeckeColengthResidueDeterminant (signTerm subst_signTerm)
open HeckeColengthMonicResidueRepack (packResidueVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sign_live (p m s : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (rem (signTerm p m s) p) := by
  have h := le_trans Common.one_le_two hp
  have pos := Common.pos_of_one_le h
  change Γ ⊢[PRAAx] le one (rem (sel (parity m (wordCode m s)) (monus p one) one) p)
  ipra_rcases parity_cases m (wordCode m s) as plus | minus with [h,hp,pos]
  · exact le_congr (.eqRefl _) ((congrAp2 remF (sel_zero plus) (.eqRefl p)).eqTrans
      (rem_of_lt pos hp)).eqSymm (le_refl one)
  · exact le_congr (.eqRefl _) ((congrAp2 remF (sel_one minus) (.eqRefl p)).eqTrans
      (rem_of_lt pos (Common.monus_succ_lt _ _ h))).eqSymm (Common.one_le_monus_of_lt _ _ hp)

theorem twist_det_nonzero (p F S H J E R b m N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw b N) F)
    (hb : Γ ⊢[PRAAx] le two b) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (rows : Γ ⊢[PRAAx] distinct R m) :
    Γ ⊢[PRAAx] neg (packResidueVector p F
      (liftDet p F S H (monomialMatrix p F J b E m) m) ≐ zero) := by
  let l := pw p J * termAddress E b m (wordCode m zero) m
  let A := monomialMatrix p F J b E m
  have pos := le_trans Common.one_le_two hp.andE₁
  have scale := pw_one_le pos J
  have labels := word_label_range E R m (wordCode m zero) N paired below
  have bound := twist_address_lt E R b m _ N hb paired labels
  have hl := lt_of_lt_of_le (Order.mul_lt_mul_left scale bound) hF
  have hF' := le_trans (Common.one_le_mul _ _ scale (pw_one_le (le_trans Common.one_le_two hb) N)) hF
  have iso := twist_isolate (pw p one) (pw p J) E R b m N zero scale hb paired below rows (words_nonempty m)
  have e := (twist_det_at p F S zero J E R b m N l hp hF hb paired below hl).eqTrans
    (congrAp2 remF iso (Common.pw_one _))
  ipra_rw [Common.pw_one] at e using [subst_signTerm]
  have read := (lift_det_at p F S H A m l hp hF' hl).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_one_le pos)))
  have nz := le_congr (.eqRefl _) read.eqSymm (sign_live p m zero hp.andE₁)
  refine .impI ?_
  have z := pack_zero_at p F (liftDet p F S H A m) l hp.wk hl.wk Prf.hyp0
  exact lt_irrefl zero _ (le_congr (.eqRefl _) z nz.wk)

#print axioms twist_det_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
