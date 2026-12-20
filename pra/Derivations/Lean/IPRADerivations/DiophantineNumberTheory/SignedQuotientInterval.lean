import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.DiophantineNumberTheory.SignedQuotients

/-! # Changes in the signed Euclidean quotient under a short forward step -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientInterval

open_ipra
open SignedEuclidean (quotient remainder euclidean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The quotient is unchanged when the new remainder is below the modulus. -/
theorem stays (N v : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (room : Γ ⊢[PRAAx] lt (remainder b N+v) N) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat v) N) := by
  refine ZT.eq_symm (SignedQuotients.div_mod_unique hN room ?_).andE₁
  ipra_lc ZT.toZ_eq (euclidean b N hN).andE₁

/-- A step shorter than the modulus that crosses the next multiple
increases the quotient by exactly one. -/
theorem advances (N v : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (short : Γ ⊢[PRAAx] lt v N) (cross : Γ ⊢[PRAAx] le N (remainder b N+v)) :
    Γ ⊢[PRAAx] ZT.eq (quotient (b+ZT.ofNat v) N) (quotient b N+ZT.ofNat one) := by
  have dec := euclidean b N hN
  have sum := eq_add_of_le cross
  have room : Γ ⊢[PRAAx] lt (monus (remainder b N+v) N) N := by
    ipra_le sl short + sl (le_of_lt dec.andE₂) with natEq sum
  refine (SignedQuotients.div_mod_unique hN room ?_).andE₁
  ipra_lc ZT.toZ_eq dec.andE₁ + natEq sum

theorem stay_or_advance (N v : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (short : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat v) N) ⋎
      ZT.eq (quotient (b+ZT.ofNat v) N) (quotient b N+ZT.ofNat one) :=
  .orE (lt_or_le (remainder b N+v) N)
    (.orI₁ (stays N v b hN.wk Prf.hyp0)) (.orI₂ (advances N v b hN.wk short.wk Prf.hyp0))

#print axioms stays
#print axioms advances
#print axioms stay_or_advance

end LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientInterval

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientInterval
export LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientInterval (stays advances stay_or_advance)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientInterval
