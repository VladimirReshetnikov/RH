import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearInput

/-! At an arbitrary lifted source vector, each replayed entry separates into the matching power-site scalar and its unscaled coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open MinorSubst (volume powerSites)
open HeckeColengthResidueSums (scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_entry (d z Q N m s i a : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell (entry (powerSites (succ d) (visibleNat z) Q N m) s) i a ≐
      visibleNat (pw z (pw (succ d) (MinorSubst.address N m s i a))) :=
  (MinorSubst.sites_cell _ _ _ _ _ _ _ hs hi ha).eqTrans
    ((MinorSubst.power_vector_at _ _ _ _ (MinorSubst.address_lt Q N m s i a hs hi ha)).eqTrans
      (natural_power _ _))

theorem input_entry (p k F X Q N m s R h d z a j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt (entry R j) N)
    (ha : Γ ⊢[PRAAx] lt a m) (hj : Γ ⊢[PRAAx] lt j h) :
    let x := ReplayLinear.input (pw p k) F X (volume Q N m) d z
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (cell (ReplaySource.input x N m s R h) a j) l))
      (qmul (cell (entry (powerSites (succ d) (visibleNat z) Q N m) s) (entry R j) a)
        (visibleNat (entry (entry X (MinorSubst.address N m s (entry R j) a)) l))) := by
  intro x
  have haddr := MinorSubst.address_lt Q N m s (entry R j) a hs hi ha
  have read := (ReplaySource.input_at x N m s R h a j ha hj).eqTrans
    (ReplayLinear.input_at _ _ _ _ _ _ _ haddr)
  have coord := (entry_congr read (.eqRefl l)).eqTrans (scalar_vector_at _ _ _ _ _ hl)
  refine q_agree_congr (.eqRefl _) ?_ (visible_remainder p k _ _ hp coord)
  exact (visible_mul _ _).eqTrans (qmul_congr (power_entry _ _ _ _ _ _ _ _ hs hi ha).eqSymm
    (.eqRefl _))

#print axioms power_entry
#print axioms input_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
