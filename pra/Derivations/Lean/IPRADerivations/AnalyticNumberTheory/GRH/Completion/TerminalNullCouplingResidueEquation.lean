import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision

/-! Compare a cleared rational coefficient with a natural linear expression by an integrality test and one equality of bounded residues. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume degreeWord subst_degreeWord)
open TerminalFillingKronecker (labelRange subst_labelRange)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard)
open GaussianRationalSyntheticBounds (natCode_congr)
open RationalNormalForm (wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueEquation (p d y z : PTm n) :=
  integral p y ⋏ rem z (pw p d) ≐ scalarResidue p d y
ipra_subst residueEquation [subst_integral,subst_scalarResidue]

theorem agreement_of_equation {p d y z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] residueEquation p d y z) :
    Γ ⊢[PRAAx] agreesAt p d y (natCode z) := by
  have y₀ := scalar_residue p d y hp e.andE₁
  exact agree_chain hp (agree_congr (.eqRefl _) (natCode_congr e.andE₂.eqSymm) y₀)
    (agree_remainder _ _ _ hp)

theorem equation_of_agreement {p d y z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] wellFormed y) (e : Γ ⊢[PRAAx] agreesAt p d y (natCode z)) :
    Γ ⊢[PRAAx] residueEquation p d y z := by
  have ok := integral_of_scalar_agreement hp hy (VectorJet.nat_integral _ _ hp) e
  refine .andI ok ?_
  have test := agree_chain hp (VectorJet.reverse_agreement hp e) (scalar_residue p d y hp ok)
  have r := SourceEvaluation.residues hp (q_agree_embed hp test)
  exact r.eqTrans (Division.div_mod_of_lt (Common.pos_pw (Common.pos_of_two_le hp.andE₁) d)
    (scalar_residue_lt p d y hp)).andE₂

#print axioms agreement_of_equation
#print axioms equation_of_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
