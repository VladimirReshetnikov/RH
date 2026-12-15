import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyCross

/-! Transport a scaled integrality bound through a change of the functional
on the degree slice seen by the transpose pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (degreeWord)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem projected_agreement (d U j p z a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] degreeWord d U j d ⟶ agreesAt p zero a b) :
    Γ ⊢[PRAAx] agreesAt p zero (multiply a (natCode (projected d U j z)))
      (multiply b (natCode (projected d U j z))) := by
  ipra_by_cases live : degreeWord d U j d with *
  · exact agree_congr (multiply_commutative _ _) (multiply_commutative _ _)
      (agree_integral_factor hp (VectorJet.nat_integral _ _ hp) (h.impE live))
  have off := natCode_congr (projected_other d U j z live)
  have vanish (t : PTm n) := (multiply_congr (.eqRefl t) off).eqTrans
    (TerminalJetExponential.multiply_zero_right _)
  exact agree_congr (vanish a).eqSymm (vanish b).eqSymm (agree_self _ _ _ hp)

theorem pairing_approximation (d U i : PTm 1) (G G' : PTm 2) (B : PTm 3) (J p x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      degreeWord (inst1 d (Syn.shift x)) (inst1 U (Syn.shift x)) (var 0) (inst1 d (Syn.shift x)) ⟶
      agreesAt (Syn.shift p) zero (inst2 G (var 0) (Syn.shift x)) (inst2 G' (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] agreesAt p zero (pairing d U i G B J x l) (pairing d U i G' B J x l) := by
  refine agree_sum _ _ _ _ _ _ _ hp ?_
  ipra_enter [hj] with [hp] using [subst_pairT,Fermat.subst_prime]
  exact agree_congr (pairing_body_at d U i G B _ _ _).eqSymm
    (pairing_body_at d U i G' B _ _ _).eqSymm
    (projected_agreement _ _ _ _ _ _ _ hp (h.allOpen.wk.impE hj))

theorem pairing_integral_of_approximation (d U i : PTm 1) (G G' : PTm 2) (B : PTm 3)
    (J p x l r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      degreeWord (inst1 d (Syn.shift x)) (inst1 U (Syn.shift x)) (var 0) (inst1 d (Syn.shift x)) ⟶
      agreesAt (Syn.shift p) zero (inst2 G (var 0) (Syn.shift x)) (inst2 G' (var 0) (Syn.shift x))))
    (paid : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p r)) (pairing d U i G' B J x l))) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p r)) (pairing d U i G B J x l)) :=
  RationalPrimeDivisibility.integral_of_agreement hp (VectorJet.nat_integral _ _ hp)
    (pairing_approximation d U i G G' B J p x l hp h) paid

#print axioms pairing_approximation
#print axioms pairing_integral_of_approximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
