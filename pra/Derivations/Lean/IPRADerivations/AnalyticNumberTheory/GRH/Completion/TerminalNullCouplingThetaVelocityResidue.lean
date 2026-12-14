import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveScalarInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponential
import IPRADerivations.Algebra.FiniteSeries.VelocityTest

/-! # Vanishing of the first velocity coefficient modulo p

The test on the cleared parameter at degree I+1 determines enough
digits to force the coefficient at degree I to vanish after projection.
This holds in every coordinate, including when the full width exceeds I. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open TerminalJetExponential (inertDegree inert_square)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem velocity_residue (p d D I R S a C B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le (succ I) d)
    (test : Γ ⊢[PRAAx] curveInputTest p d D I R S a C)
    (row : let q := pw p (d+d)
      let T := curveParameter p (d+d) D I R S d a
      Γ ⊢[PRAAx] scalarVector q D (pw p (succ I)) B ≐ scalarVector q D (pw p two) (entry T (succ I))) :
    Γ ⊢[PRAAx] scalarVector p D one B ≐ digitRows p D zero := by
  let k := d+d
  let q := pw p k
  have hd := le_trans (Common.one_le_succ I) hm
  have hk := le_trans hd (le_add_right d d)
  have room : Γ ⊢[PRAAx] lt d k := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  have pos := le_trans Common.one_le_two hp.andE₁
  have vanish := scalar_input_velocity p k D (succ I) _ C B pos (lt_of_le_of_lt hm room)
    (test.impE (Common.lt_succ_of_le hm)) row
  have small := WeightedMangoldt.pw_lt_exp hp.andE₁ (Common.pred_lt (Common.pos_of_one_le hk))
  refine Prf.eqTrans ?_ (project_zero p q D D (le_refl D))
  refine packet_scalar_cancel p k D D (pw p (pred k)) _ _ hp (pw_one_le pos _) small (le_refl D) ?_
  exact vanish.eqTrans (scalar_zero_vec _ _ _).eqSymm

theorem inert_velocity_residue (p d D R S a C B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le (p*p) d)
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C)
    (row : let q := pw p (d+d)
      let T := curveParameter p (d+d) D (inertDegree p) R S d a
      Γ ⊢[PRAAx] scalarVector q D (pw p (p*p)) B ≐ scalarVector q D (pw p two) (entry T (p*p))) :
    Γ ⊢[PRAAx] scalarVector p D one B ≐ digitRows p D zero := by
  refine velocity_residue p d D (inertDegree p) R S a C B hp
    (le_congr (inert_square p hp).eqSymm (.eqRefl _) hm) test ?_
  dsimp only
  ipra_rw [inert_square p hp] using [subst_scalarVector,subst_entry,pw]
  exact row

#print axioms velocity_residue
#print axioms inert_velocity_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
