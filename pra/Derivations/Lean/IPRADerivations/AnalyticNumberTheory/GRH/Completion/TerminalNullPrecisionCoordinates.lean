import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionFraction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPaidScalarQuotient

/-! Each coupling gives up at most one p. Equal raw coordinates
modulo p^(k+1) therefore give equal divided products modulo p^k
regardless of the length of the product. The divisibility tests
themselves transfer from one list of representatives to the other. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_prod_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open private equal_residues_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalJetResidueProducts
open private quotient_of_mixed_remainder from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPaidScalarQuotient
open private scalarBodyG from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Valuation (pw_pos')
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem precision_drop (M d u x y : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (fac : Γ ⊢[PRAAx] M ≐ d*u) (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) :
    Γ ⊢[PRAAx] rem x d ≐ rem y d :=
  (Division.rem_rem_of_mul (x := x) hd hM fac).eqSymm.eqTrans
    ((congrAp2 remF h (.eqRefl d)).eqTrans (Division.rem_rem_of_mul hd hM fac))

theorem precision_graded_scalar (p k W I a x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem x (pw p (succ k)) ≐ rem y (pw p (succ k))) :
    Γ ⊢[PRAAx] rem (gradedScalar p W I a x) (pw p k) ≐
      rem (gradedScalar p W I a y) (pw p k) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have q := pw_pos' pos k
  have big := pw_pos' pos (succ k)
  unfold gradedScalar
  ipra_cases (lt_or_le a (W*I)) as [low,high] with [pos,q,big,h]
  · ipra_rw [graded_factor_low W I a low,Common.pw_one]
    ipra_rw [pw_succ p k,mul_comm (pw p k) p] at h
    exact (quotient_of_mixed_remainder p _ x pos q).eqSymm.eqTrans
      ((congrAp2 quoF h (.eqRefl p)).eqTrans (quotient_of_mixed_remainder p _ y pos q))
  · ipra_rw [graded_factor_high W I a high,pw_zero,
      Division.quo_eq_mul (.eqRefl one) (one_mul x).eqSymm,
      Division.quo_eq_mul (.eqRefl one) (one_mul y).eqSymm]
    exact precision_drop _ _ _ x y big q (pw_succ p k) h

theorem precision_graded_entry (p k W D I a x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] gradedEquations p W D I a x)
    (h : Γ ⊢[PRAAx] rem x (pw p (succ k)) ≐ rem y (pw p (succ k))) :
    Γ ⊢[PRAAx] gradedEquations p W D I a y := by
  refine .andI hx.andE₁ (graded_scalar p W I a y hp ?_)
  ipra_cases (lt_or_le a (W*I)) as [low,high] with [hp,hx,h]
  · have pos := Common.pos_of_two_le hp.andE₁
    have eq := precision_drop _ _ _ x y (pw_pos' pos (succ k)) pos
      ((pw_succ p k).eqTrans (mul_comm _ _)) h
    have dx := hx.andE₂
    ipra_rw [graded_factor_low W I a low,Common.pw_one] at dx
    exact .orI₁ (eq.eqSymm.eqTrans (dvd_of_eq' pos dx))
  · exact .orI₂ high

theorem precision_graded_list (p k W D I A X Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] gradedList p W D I A X m)
    (h : Γ ⊢[PRAAx] equalResidues (pw p (succ k)) m X Y) :
    Γ ⊢[PRAAx] gradedList p W D I A Y m := by
  unfold gradedList
  ipra_enter [hi] with [hp,hx,h] using [Fermat.subst_prime,subst_gradedList,subst_equalResidues,
    subst_gradedEquations,subst_entry,pw]
  exact precision_graded_entry _ _ _ _ _ _ _ _ hp (graded_list_at _ _ _ _ _ _ _ _ hx hi)
    (equal_residues_at _ _ _ _ _ h hi)

private theorem graded_body_at (p W I A X i : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBodyG i (pairT p (pairT (pairT W I) (pairT A X))) ≐
      gradedScalar p W I (entry A i) (entry X i) := by
  ipra_eval [scalarBodyG,subst_gradedScalar,subst_entry]

theorem precision_graded_output (p k W I A X Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] equalResidues (pw p (succ k)) m X Y) :
    Γ ⊢[PRAAx] rem (gradeOutput p W I A X m) (pw p k) ≐
      rem (gradeOutput p W I A Y m) (pw p k) := by
  apply rem_prod_congr scalarBodyG scalarBodyG (pw_pos' (Common.pos_of_two_le hp.andE₁) k)
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_equalResidues,pw]
  ipra_rw [graded_body_at,graded_body_at]
  exact precision_graded_scalar _ _ _ _ _ _ _ hp (equal_residues_at _ _ _ _ _ h hi)

#print axioms precision_graded_scalar
#print axioms precision_graded_entry
#print axioms precision_graded_list
#print axioms precision_graded_output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
