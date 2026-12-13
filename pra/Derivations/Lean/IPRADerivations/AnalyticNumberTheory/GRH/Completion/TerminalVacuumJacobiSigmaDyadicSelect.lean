import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicSearch

/-! A signed coordinate killed by any power of two and nonintegral at the start passes through a computable half-period. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicSelect

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumJacobiSigmaHalfWave (midway)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
open TerminalVacuumJacobiSigmaDyadicRemainder (residue_zero multiple detect)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open TerminalVacuumJacobiSigmaDoubleClock (subst_times)
open TerminalVacuumJacobiSigmaDyadicSearch (killed first previous found before change_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem initial (N : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] killed N zero a) :
    Γ ⊢[PRAAx] remainder a N ≐ zero := by
  have e : Γ ⊢[PRAAx] unit zero ≐ one := pw_zero two
  have k := multiple N (times zero a) hN h
  exact residue_zero N a _ hN (show Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat N*quotient (times zero a) N) by
    ipra_lc [times] ZT.toZ_eq k-ZT.toZ Γ a*natEq e)

private theorem next (N i : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] killed N (succ i) a) :
    Γ ⊢[PRAAx] remainder (times i a+times i a) N ≐ zero := by
  have e : Γ ⊢[PRAAx] unit (succ i) ≐ unit i*two := pw_succ two i
  have k := multiple N (times (succ i) a) hN h
  refine residue_zero N _ (quotient (times (succ i) a) N) hN ?_
  ipra_lc [times] ZT.toZ_eq k-ZT.toZ Γ a*natEq e

theorem select (N T : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hn : Γ ⊢[PRAAx] neg (remainder a N ≐ zero)) (h : Γ ⊢[PRAAx] killed N T a) :
    Γ ⊢[PRAAx] midway N (times (previous N T a) a) := by
  let i := previous N T a
  have hf := (found N T a h).andE₁
  refine .orE (zero_or_succ (first N T a)) ?_ ?_
  · exact .botE _ (hn.wk.impE (initial N a hN.wk (change_index N _ _ a Prf.hyp0 hf.wk)))
  · have e : (first N T a ≐ succ i) :: Γ ⊢[PRAAx] first N T a ≐ succ i := Prf.hyp0
    have smaller := before N T i a (le_congr (.eqRefl _) e.eqSymm (le_refl (succ i)))
    exact detect N (times i a) hN.wk smaller (next N i a hN.wk (change_index N _ _ a e hf.wk))

theorem preserve (N T : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] remainder a N ≐ zero) :
    Γ ⊢[PRAAx] killed N T a := by
  refine residue_zero N _ (times T (quotient a N)) hN ?_
  ipra_lc [times] Groth.ι (Q.mk Γ (unit T))*ZT.toZ_eq (multiple N a hN h)

#print axioms select
#print axioms preserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicSelect
