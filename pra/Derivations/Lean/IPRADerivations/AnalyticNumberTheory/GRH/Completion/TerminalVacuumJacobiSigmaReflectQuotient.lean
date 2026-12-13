import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientInterval

/-! The Euclidean centers of opposite Jacobi windows either cancel or sum to minus one. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open TerminalVacuumSignedPhaseAdd (remainder_nat)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem balance (N r : PTm n) (b t : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] lt r N)
    (e : Γ ⊢[PRAAx] ZT.eq (-b-ZT.ofNat r) (ZT.ofNat N*(t-quotient b N))) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) t := by
  have reduced := (div_mod_unique_at (Common.pos_of_one_le' N hN)
    (show Γ ⊢[PRAAx] r ≐ N*zero+r by ipra_ring) hr).andE₂
  have atR := (same_residue N (-b) (ZT.ofNat r) _ hN e).eqTrans
    ((remainder_nat N r hN).eqTrans reduced)
  have neg := (euclidean (-b) N hN).andE₁
  apply integer_cancel N _ _ hN
  ipra_lc ZT.toZ_eq e-ZT.toZ_eq neg-natEq atR

private theorem on_cut (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] le (remainder b N) zero) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (ZT.ofNat zero) := by
  apply balance N zero b _ hN hN
  ipra_lc -ZT.toZ_eq (euclidean b N hN).andE₁-natEq (le_antisymm hr (zero_le _))

private theorem off_cut (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] lt zero (remainder b N)) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one) := by
  let r := monus N (remainder b N)
  have dec := euclidean b N hN
  have sum : Γ ⊢[PRAAx] N ≐ remainder b N+r := eq_add_of_le (le_of_lt dec.andE₂)
  have room : Γ ⊢[PRAAx] lt r N := by
    have side := le_congr sum (.eqRefl N) (le_refl N)
    ipra_le sl hr+sl side
  apply balance N r b _ hN room
  ipra_lc -ZT.toZ_eq dec.andE₁+natEq sum

theorem split (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (ZT.ofNat zero) ⋎
      ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one) :=
  .orE (lt_or_le zero (remainder b N))
    (.orI₂ (off_cut N b hN.wk Prf.hyp0)) (.orI₁ (on_cut N b hN.wk Prf.hyp0))

#print axioms split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectQuotient
