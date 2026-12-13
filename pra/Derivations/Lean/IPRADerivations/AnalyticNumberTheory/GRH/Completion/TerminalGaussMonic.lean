import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairEndomorphism
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedCompanion

/-! Read the leading unit and the other coefficients of the monic recurrence in descending order. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (select_one select_zero multiply negative)
open RationalGaussianEmbedding (scalarOne)
open TerminalLatticeSample.Pairing (monic monic_entry subst_monic)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open TerminalIndexedValuation (pays scaled subst_pays)
open Fermat (subst_prime)
open Primes (prime)
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalized (C m : PTm n) := monic (ascending C m) m

ipra_subst normalized [subst_monic,subst_ascending]

theorem head (F m : PTm n) : Γ ⊢[PRAAx] entry (monic F m) zero ≐ scalarOne :=
  (monic_entry F m zero (Common.one_le_succ _)).eqTrans (select_zero _ _ _ Signum.sg_zero)

theorem unit (p F m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lead p (monic F m) := by
  unfold lead
  ipra_rw [head F m]
  exact one_value p hp

theorem tail (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (monic F m) (succ i) ≐ entry F i :=
  (monic_entry F m (succ i) ((succ_monus_succ _ _).eqTrans hi)).eqTrans
    ((select_one _ _ _ (Signum.sg_succ _)).eqTrans (entry_congr (.eqRefl F) (pred_succ _)))

theorem distance (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] monus m i ≐ succ (slot m i) := by
  have e : Γ ⊢[PRAAx] m ≐ succ (slot m i) + i :=
    (eq_add_of_le hi).eqTrans (by unfold slot; ipra_ring)
  exact (congrMonus e (zero_add i).eqSymm).eqTrans
    ((monus_add_add (succ (slot m i)) zero i).eqTrans (monus_zero _))

theorem read_slot (C m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (normalized C m) (succ (slot m i)) ≐
      multiply scalarOne (negative (entry C i)) := by
  have h := slot_range _ _ hi
  refine (tail _ _ _ h).eqTrans ((ascending_at C m _ h).eqTrans ?_)
  ipra_rw [slot_complement _ _ hi]

#print axioms head
#print axioms unit
#print axioms tail
#print axioms distance
#print axioms read_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
