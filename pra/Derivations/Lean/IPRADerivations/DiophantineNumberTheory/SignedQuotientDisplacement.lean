import IPRADerivations.DiophantineNumberTheory.SignedQuotientInterval
import IPRADerivations.Foundations.SignedMagnitude

/-! A displacement with absolute value below the modulus changes the
signed Euclidean quotient by at most one in either direction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientDisplacement

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SignedMagnitude (sign_cases)
open SignedEuclidean (quotient)
open SignedQuotients (quotient_congr)
open SignedQuotientInterval (stay_or_advance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centreCases (N : PTm n) (b b' : ZT n) : Fm PTm n :=
  ZT.eq (quotient b N) (quotient b' N) ⋎
    (ZT.eq (quotient b' N) (quotient b N+ZT.ofNat one) ⋎
      ZT.eq (quotient b N) (quotient b' N+ZT.ofNat one))

theorem centre_cases (N : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (short : Γ ⊢[PRAAx] lt (zabs v) N) :
    Γ ⊢[PRAAx] centreCases N b (b+v) := by
  let m := zabs v
  unfold centreCases
  refine .orE (sign_cases v) ?_ ?_
  · ipra_branch sign with [hN, short]
    change _ ⊢[PRAAx] ZT.eq v (ZT.ofNat m) at sign
    have read := quotient_congr N (b+v) (b+ZT.ofNat m) hN
      (by ipra_lc ZT.toZ_eq sign)
    refine .orE (stay_or_advance N m b hN short) ?_ ?_
    · exact .orI₁ (ZT.eq_trans Prf.hyp0 (ZT.eq_symm read.wk))
    · exact .orI₂ (.orI₁ (ZT.eq_trans read.wk Prf.hyp0))
  · ipra_branch sign with [hN, short]
    change _ ⊢[PRAAx] ZT.eq v (-ZT.ofNat m) at sign
    have read := quotient_congr N b (b+v+ZT.ofNat m) hN
      (by ipra_lc -ZT.toZ_eq sign)
    refine .orE (stay_or_advance N m (b+v) hN short) ?_ ?_
    · exact .orI₁ (ZT.eq_trans read.wk (ZT.eq_symm Prf.hyp0))
    · exact .orI₂ (.orI₂ (ZT.eq_trans read.wk Prf.hyp0))

#print axioms centre_cases

end LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientDisplacement

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedInterval
export LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientDisplacement (centreCases centre_cases)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedInterval
