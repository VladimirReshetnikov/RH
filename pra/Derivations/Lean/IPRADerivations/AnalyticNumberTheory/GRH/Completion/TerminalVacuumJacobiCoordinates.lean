import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow

/-! The literal torsion section depends on the two signed integer
values, so stored integral representatives can be used directly. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient euclidean)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open TerminalVacuumJacobiIndex (mode paired)
open TerminalVacuumJacobiSummand (sample wave halfIndex phaseIndex phaseOrder order_positive)
open TerminalVacuumJacobiWindow (window body_at subst_data)
open TerminalVacuumSignedPhaseMod (same_residue phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_congr (N : PTm n) (b b' : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N) := by
  have same := same_residue N b b' (ZT.ofNat zero) hN (by ipra_lc ZT.toZ_eq e)
  have read := (euclidean b N hN).andE₁
  have read' := (euclidean b' N hN).andE₁
  apply integer_cancel N _ _ hN
  ipra_lc ZT.toZ_eq e-ZT.toZ_eq read+ZT.toZ_eq read'-natEq same

private theorem sample_congr (p q N c d : PTm n) (a a' b b' i i' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (ea : Γ ⊢[PRAAx] ZT.eq a a')
    (eb : Γ ⊢[PRAAx] ZT.eq b b') (ei : Γ ⊢[PRAAx] ZT.eq i i') :
    Γ ⊢[PRAAx] sample p q N c d a b i ≐ sample p q N c d a' b' i' := by
  have w : Γ ⊢[PRAAx] zabs (wave N b i) ≐ zabs (wave N b' i') := by
    apply zabs_congr
    simp only [wave,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq eb,ZT.toZ_eq ei]
  have aeq : Γ ⊢[PRAAx] weight q (zabs (wave N b i)) (two*N) c d ≐
      weight q (zabs (wave N b' i')) (two*N) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,w,.eqRefl _,.eqRefl c,.eqRefl d] using [subst_weight]
  have req : Γ ⊢[PRAAx] ZT.eq (phaseIndex N a b i-phaseIndex N a' b' i') (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
    apply ZT.derive
    simp only [phaseIndex,wave,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_ofNat,
      ZT.toZ_eq ea,ZT.toZ_eq eb,ZT.toZ_eq ei]
    ipra_simps
    ring
  exact qmul_congr aeq (phase_congr p _ _ _ _ (order_positive N hN) req)

private theorem paired_congr (p q N c d j : PTm n) (a a' b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (ea : Γ ⊢[PRAAx] ZT.eq a a') (eb : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] paired p q N c d a b j ≐ paired p q N c d a' b' j := by
  have eq := quotient_congr N b b' hN eb
  have valueAt (back : Bool) : Γ ⊢[PRAAx]
      sample p q N c d a b (mode back N b j) ≐ sample p q N c d a' b' (mode back N b' j) :=
    sample_congr p q N c d _ _ _ _ _ _ hN ea eb (by ipra_lc [mode] -ZT.toZ_eq eq)
  exact qadd_congr (valueAt false) (valueAt true)

/-- Both coordinates are extensional at every finite clock and cutoff. -/
theorem window_congr (p q N c d K : PTm n) (a a' b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (ea : Γ ⊢[PRAAx] ZT.eq a a') (eb : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] window p q N c d K a b ≐ window p q N c d K a' b' := by
  unfold window
  ipra_qsum_congr [_hi] with [hN,ea,eb] using [subst_data,ZT.eq,ZT.subst]
  ipra_scope j sh Δ
  let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
  exact (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j (w a) (w b)).eqTrans
    ((paired_congr (sh p) (sh q) (sh N) (sh c) (sh d) j (w a) (w a') (w b) (w b') hN ea eb).eqTrans
      (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j (w a') (w b')).eqSymm)

#print axioms window_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoordinates
