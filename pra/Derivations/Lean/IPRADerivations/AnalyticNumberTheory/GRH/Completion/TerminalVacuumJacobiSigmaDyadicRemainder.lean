import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfHorizontal

/-! If one doubling kills a nonzero signed residue then that residue is exactly the half-period. -/

set_option autoImplicit false
set_option maxHeartbeats 182000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicRemainder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumJacobiSigmaHalfWave (midway)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_zero (N : PTm n) (a u : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat N*u)) :
    Γ ⊢[PRAAx] remainder a N ≐ zero :=
  (same_residue N a (ZT.ofNat zero) u hN (by ipra_lc ZT.toZ_eq h)).eqTrans
    (reduced_natural N zero hN hN)

theorem multiple (N : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] remainder a N ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat N*quotient a N) := by
  ipra_lc ZT.toZ_eq (euclidean a N hN).andE₁+natEq h

theorem detect (N : PTm n) (a : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hn : Γ ⊢[PRAAx] neg (remainder a N ≐ zero))
    (hz : Γ ⊢[PRAAx] remainder (a+a) N ≐ zero) :
    Γ ⊢[PRAAx] midway N a := by
  let r := remainder a N
  let q := quotient a N
  have h := (euclidean a N hN).andE₁
  have ht := (euclidean a N hN).andE₂
  refine .orE (lt_or_le (two*r) N) ?_ ?_
  · have eq := same_residue N (a+a) (ZT.ofNat (two*r)) (q+q) hN (by ipra_lc [q,r] 2*ZT.toZ_eq h)
    have bad := hz.wk.eqSymm.eqTrans (eq.wk.eqTrans (reduced_natural N _ hN.wk Prf.hyp0))
    exact .botE _ (hn.wk.impE (Common.two_mul_cancel (bad.eqSymm.eqTrans (by ipra_ring))))
  · let s := monus (two*r) N
    have e : (le N (two*r)) :: Γ ⊢[PRAAx] two*r ≐ N+s := eq_add_of_le Prf.hyp0
    have ht2 : Γ ⊢[PRAAx] lt (two*r) (N+N) := by ipra_le 2*sl ht+1
    have hs : (le N (two*r)) :: Γ ⊢[PRAAx] lt s N := by
      have m : (le N (two*r)) :: Γ ⊢[PRAAx] lt (N+s) (N+N) :=
        le_congr (congrSucc e) (.eqRefl _) ht2.wk
      ipra_le sl m
    have eq := same_residue N (a+a) (ZT.ofNat s) (q+q+ZT.ofNat one) hN.wk
      (by ipra_lc [q,r] 2*ZT.toZ_eq h.wk+natEq e)
    have zeroS := hz.wk.eqSymm.eqTrans (eq.eqTrans (reduced_natural N s hN.wk hs))
    exact e.eqTrans ((congrAdd (.eqRefl N) zeroS.eqSymm).eqTrans (add_zero N))

#print axioms residue_zero
#print axioms multiple
#print axioms detect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicRemainder
