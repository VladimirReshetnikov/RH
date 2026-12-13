import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalAdjacent

/-! Read the parity budget at a variable exponent and sum its one-step
inequality along the exact range in the original gain. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open Products (fact)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at telescope)
open TerminalOriginalPrimeGainSum (data subst_data placeData subst_placeData powerBody localSum power_term_at)
open TerminalOriginalPrimeGain (gainRow zero_at_zero_exponent partner selected)
open TerminalLocalPrimeGain (multiplicity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst parityBudget [TerminalLocalPrimeGain.multiplicity,Signum.sg,subst_inst2,
  par,subst_ap1,subst_eqb,pw,quo,subst_ap2]

def parityBody : PTm 2 :=
  parityBudget (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (var 1))

theorem parity_at (d p e F : PTm n) :
    Γ ⊢[PRAAx] inst2 parityBody e (pairT (pairT d p) F) ≐ parityBudget d p e F := by
  simp only [parityBody,inst2,subst_parityBudget,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have pair := fst_pair (Γ := Γ) (pairT d p) F
  ipra_congr (parityBudget (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst pair).eqTrans (fst_pair d p),(congrSnd pair).eqTrans (snd_pair d p),
      .eqRefl e,snd_pair (pairT d p) F] using [subst_parityBudget]

theorem parity_start (d p F : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (inst2 parityBody zero (pairT (pairT d p) F)) (two*p*F) := by
  have split := eq_add_of_le (le_trans Common.one_le_two hp)
  have m := multiplicity_cap (Γ := Γ) d p (succ zero)
  have w : Γ ⊢[PRAAx] le (two+monus p one*multiplicity d p (succ zero)) (two*p) := by
    ipra_le 𝔞 (monus p one)*sl m with 2*natEq split
  exact le_congr (parity_at d p zero F).eqSymm (.eqRefl _)
    (Common.mul_le_mul w (Division.quo_le_self (c := zero) (pw_zero p)))

theorem parity_total (d p Q places x N b Y τ : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let v := pairT (pairT d p) (fact N)
    Γ ⊢[PRAAx] le
      (monus p one*(p+one)*ap2 (sumF (shiftBody powerBody)) (binaryLength N)
        (placeData (data d p Q places x N b) Y τ) +
        Y*ap2 (sumF (shiftBody parityBody)) (binaryLength N) v)
      (Y*ap2 (sumF parityBody) (binaryLength N) v) := by
  dsimp only
  ipra_sum_lin on (binaryLength N) [_hi] with [hp] using [subst_data,subst_placeData,fact,subst_ap2]
  ipra_scope j sh Δ shifting [d,p,Q,places,x,N,b,Y,τ]
  have power := power_term_at (Γ := Δ) d' p' (succ j) Q' places' x' N' b' Y' τ'
  exact le_congr (congrAdd (congrMul (.eqRefl _) power.eqSymm)
    (congrMul (.eqRefl _) (parity_at d' p' (succ j) (fact N')).eqSymm))
    (congrMul (.eqRefl _) (parity_at d' p' j (fact N')).eqSymm) (adjacent_row _ _ _ _ _ _ hp)

#print axioms parity_at
#print axioms parity_start
#print axioms parity_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
