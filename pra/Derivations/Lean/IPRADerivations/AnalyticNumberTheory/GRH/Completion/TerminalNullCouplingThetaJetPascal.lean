import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetDistribute
import IPRADerivations.Combinatorics.BinomialIdentities

/-! Pascal recurrence for the table of all retained coefficients of a binomial term. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetCell (q F R S N A B m i : PTm n) :=
  jetScale q F N (binom m i) (jetPair q F R S N A B i (monus m i))
ipra_subst jetCell [subst_jetScale,subst_jetPair,binom,bden,Analysis.Products.fact]

private theorem jet_pair_shift (q F R S N A B i : PTm n) {j k : PTm n} (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] jetPair q F R S N A B i j ≐ jetPair q F R S N A B i k := by
  ipra_rw [h] using [subst_jetPair]

theorem jet_pascal (q F R S N A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let c := jetCell q F R S N A B
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] c (succ m) (succ i) ≐ jetAdd q F N (mul (c m i) A) (mul (c m (succ i)) B) := by
  have pos := le_trans Common.one_le_two hq
  intro c mul
  let P := jetPair q F R S N A B
  let T := P (succ i) (monus m i)
  have left : Γ ⊢[PRAAx] mul (c m i) A ≐ jetScale q F N (binom m i) T :=
    (jet_scale_mul q F R S N _ _ _ pos).eqTrans
      (jet_scale_congr q F N (.eqRefl _) (jet_pair_first q F R S N A B _ _ hq hF hR))
  have right : Γ ⊢[PRAAx] mul (c m (succ i)) B ≐ jetScale q F N (binom m (succ i)) T :=
    (jet_scale_mul q F R S N _ _ _ pos).eqTrans
      (jet_scale_congr q F N (.eqRefl _) ((jet_pair_second q F R S N A B _ _ hq hF hR).eqTrans
        (jet_pair_shift q F R S N A B _ (Common.monus_succ_of_lt hi).eqSymm)))
  exact (jet_scale_congr q F N (pascal_at hi) (jet_pair_shift q F R S N A B _ (succ_monus_succ m i))).eqTrans
    ((jet_scale_add _ _ _ _ _ T pos).eqTrans (jet_add_congr _ _ _ left right).eqSymm)

theorem jet_pascal_first (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := jetCell q F R S N A B
    Γ ⊢[PRAAx] c (succ m) zero ≐ jetMul q F R S N (c m zero) B := by
  intro c
  have k := (binom_zero' (Γ := Γ) (succ m)).eqTrans (binom_zero' m).eqSymm
  have e := (monus_zero (Γ := Γ) (succ m)).eqTrans (congrSucc (monus_zero m).eqSymm)
  refine (jet_scale_congr q F N k (jet_pair_shift q F R S N A B zero e)).eqTrans ?_
  exact ((jet_scale_mul q F R S N _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_scale_congr q F N (.eqRefl _) (jet_pair_second q F R S N A B _ _ hq hF hR))).eqSymm

theorem jet_pascal_last (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := jetCell q F R S N A B
    Γ ⊢[PRAAx] c (succ m) (succ m) ≐ jetMul q F R S N (c m m) A := by
  intro c
  have k := (binom_self' (Γ := Γ) (succ m)).eqTrans (binom_self' m).eqSymm
  refine (jet_scale_congr q F N k (jet_pair_shift q F R S N A B (succ m) (succ_monus_succ m m))).eqTrans ?_
  exact ((jet_scale_mul q F R S N _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_scale_congr q F N (.eqRefl _) (jet_pair_first q F R S N A B _ _ hq hF hR))).eqSymm

#print axioms jet_pascal
#print axioms jet_pascal_first
#print axioms jet_pascal_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
