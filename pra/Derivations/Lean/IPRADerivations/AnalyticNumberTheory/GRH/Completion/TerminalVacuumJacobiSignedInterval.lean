import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientInterval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNativeSlope

/-! A signed displacement shorter than one period can move the
center by zero or by one in either direction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedInterval

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient euclidean)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open TerminalVacuumJacobiNativeSlope (sign_cases)
open TerminalVacuumJacobiQuotientInterval (stay_or_advance)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_congr (N : PTm n) (b b' : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N) := by
  have same := same_residue N b b' (ZT.ofNat zero) hN (by ipra_lc ZT.toZ_eq e)
  have read := (euclidean b N hN).andE₁
  have read' := (euclidean b' N hN).andE₁
  apply integer_cancel N _ _ hN
  ipra_lc ZT.toZ_eq e-ZT.toZ_eq read+ZT.toZ_eq read'-natEq same

private theorem trans {a b c : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) (k : Γ ⊢[PRAAx] ZT.eq b c) :
    Γ ⊢[PRAAx] ZT.eq a c := by
  ipra_lc ZT.toZ_eq h+ZT.toZ_eq k

private theorem symm {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] ZT.eq b a := by ipra_lc -ZT.toZ_eq h

def centreCases (N : PTm n) (b b' : ZT n) : Fm PTm n :=
  ZT.eq (quotient b N) (quotient b' N) ⋎
    (ZT.eq (quotient b' N) (quotient b N+ZT.ofNat one) ⋎
      ZT.eq (quotient b N) (quotient b' N+ZT.ofNat one))

theorem centre_cases (N : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (short : Γ ⊢[PRAAx] lt (zabs v) N) :
    Γ ⊢[PRAAx] centreCases N b (b+v) := by
  let m := zabs v
  let b' := b+v
  let a := quotient b N
  let a' := quotient b' N
  unfold centreCases
  refine .orE (sign_cases v) ?_ ?_
  · let k := quotient (b+ZT.ofNat m) N
    have sign := Prf.hyp0 (Γ := Γ) (Ax := PRAAx) (φ := ZT.eq v (signed false m))
    have readCentre : ZT.eq v (signed false m) :: Γ ⊢[PRAAx] ZT.eq a' k :=
      quotient_congr N b' _ hN.wk (by
        have e := ZT.toZ_eq sign
        apply ZT.derive
        change ZT.toZ _ v = ZT.toZ _ (ZT.ofNat m) at e
        simp only [b',ZT.toZ_add,e])
    refine .orE (stay_or_advance N m b hN.wk short.wk) ?_ ?_
    · exact .orI₁ (trans Prf.hyp0 (symm readCentre.wk))
    · exact .orI₂ (.orI₁ (trans readCentre.wk Prf.hyp0))
  · let k := quotient (b'+ZT.ofNat m) N
    have sign := Prf.hyp0 (Γ := Γ) (Ax := PRAAx) (φ := ZT.eq v (signed true m))
    have readCentre : ZT.eq v (signed true m) :: Γ ⊢[PRAAx] ZT.eq a k :=
      quotient_congr N b _ hN.wk (by
        have e := ZT.toZ_eq sign
        apply ZT.derive
        change ZT.toZ _ v = ZT.toZ _ (-ZT.ofNat m) at e
        simp only [b',ZT.toZ_add,e,ZT.toZ_neg]
        ring)
    refine .orE (stay_or_advance N m b' hN.wk short.wk) ?_ ?_
    · exact .orI₁ (trans readCentre.wk (symm Prf.hyp0))
    · exact .orI₂ (.orI₂ (trans readCentre.wk Prf.hyp0))

#print axioms centre_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedInterval
