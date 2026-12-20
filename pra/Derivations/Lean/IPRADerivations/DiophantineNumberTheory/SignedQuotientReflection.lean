import IPRADerivations.Core.OrderCertificates
import IPRADerivations.DiophantineNumberTheory.SignedQuotients

/-! # The sum of the Euclidean quotients of opposite integers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientReflection

open_ipra
open SignedEuclidean (quotient remainder euclidean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem balance (N r : PTm n) (b t : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] lt r N)
    (e : Γ ⊢[PRAAx] ZT.eq (-b-ZT.ofNat r) (ZT.ofNat N*(t-quotient b N))) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) t := by
  ipra_lc ZT.toZ_eq (SignedQuotients.div_mod_unique hN hr e).andE₁

theorem on_cut (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] le (remainder b N) zero) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (ZT.ofNat zero) := by
  apply balance N zero b _ hN hN
  ipra_lc -ZT.toZ_eq (euclidean b N hN).andE₁ - natEq (le_antisymm hr (zero_le _))

theorem off_cut (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] lt zero (remainder b N)) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one) := by
  have dec := euclidean b N hN
  have sum := eq_add_of_le (le_of_lt dec.andE₂)
  apply balance N (monus N (remainder b N)) b _ hN
  · ipra_le sl hr with natEq sum
  · ipra_lc -ZT.toZ_eq dec.andE₁ + natEq sum

theorem split (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (ZT.ofNat zero) ⋎
      ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one) :=
  .orE (lt_or_le zero (remainder b N))
    (.orI₂ (off_cut N b hN.wk Prf.hyp0)) (.orI₁ (on_cut N b hN.wk Prf.hyp0))

#print axioms split

end LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientReflection

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectQuotient
export LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientReflection (split)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectQuotient
