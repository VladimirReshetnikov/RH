import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPowerPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.Combinatorics.BinomialIdentities

/-! Pascal's recurrence for binomial terms in the packed monic quotient.
At each endpoint only one of the two multiplications contributes. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector)
open private scalar_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cell (q F R S A B m i : PTm n) :=
  scalarVector q F (binom m i) (powerPair q F R S A B i (monus m i))
ipra_subst cell [subst_scalarVector,subst_powerPair,binom,bden,Analysis.Products.fact]

private theorem pair_shift (q F R S A B i : PTm n) {j k : PTm n} (h : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] powerPair q F R S A B i j ≐ powerPair q F R S A B i k := by
  ipra_rw [h] using [subst_powerPair]

theorem pascal (q F R S A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let c := cell q F R S A B
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] c (succ m) (succ i) ≐ sumVector q F (mul (c m i) A) (mul (c m (succ i)) B) := by
  have pos := le_trans Common.one_le_two hq
  intro c mul
  let P := powerPair q F R S A B
  let T := P (succ i) (monus m i)
  have left : Γ ⊢[PRAAx] mul (c m i) A ≐ scalarVector q F (binom m i) T :=
    (monic_scalar_left q F R S _ _ _ pos).eqTrans
      (scalar_congr q F (.eqRefl _) (pair_first q F R S A B _ _ hq hF hR))
  have right : Γ ⊢[PRAAx] mul (c m (succ i)) B ≐ scalarVector q F (binom m (succ i)) T :=
    (monic_scalar_left q F R S _ _ _ pos).eqTrans
      (scalar_congr q F (.eqRefl _) ((pair_second q F R S A B _ _ hq hF hR).eqTrans
        (pair_shift q F R S A B _ (Common.monus_succ_of_lt hi).eqSymm)))
  exact (scalar_congr q F (pascal_at hi) (pair_shift q F R S A B _ (succ_monus_succ m i))).eqTrans
    ((scalar_add_vec _ _ _ _ T pos).eqTrans (HeckeColengthResidueAdd.sum_congr _ _ left right).eqSymm)

theorem pascal_first (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := cell q F R S A B
    Γ ⊢[PRAAx] c (succ m) zero ≐ monicMul q F R S (c m zero) B := by
  intro c
  have k := (binom_zero' (Γ := Γ) (succ m)).eqTrans (binom_zero' m).eqSymm
  have e := (monus_zero (Γ := Γ) (succ m)).eqTrans (congrSucc (monus_zero m).eqSymm)
  refine (scalar_congr q F k (pair_shift q F R S A B zero e)).eqTrans ?_
  exact ((monic_scalar_left q F R S _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (scalar_congr q F (.eqRefl _) (pair_second q F R S A B _ _ hq hF hR))).eqSymm

theorem pascal_last (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := cell q F R S A B
    Γ ⊢[PRAAx] c (succ m) (succ m) ≐ monicMul q F R S (c m m) A := by
  intro c
  have k := (binom_self' (Γ := Γ) (succ m)).eqTrans (binom_self' m).eqSymm
  refine (scalar_congr q F k (pair_shift q F R S A B (succ m) (succ_monus_succ m m))).eqTrans ?_
  exact ((monic_scalar_left q F R S _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (scalar_congr q F (.eqRefl _) (pair_first q F R S A B _ _ hq hF hR))).eqSymm

#print axioms subst_cell
#print axioms pascal
#print axioms pascal_first
#print axioms pascal_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
