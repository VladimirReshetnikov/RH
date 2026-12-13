import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetNetwork

/-! Search the row of coefficients backwards modulo q. A known surviving coefficient gives a last surviving index, even when the row length is nonstandard. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Search (mu search_found search_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def backwards (N j : PTm n) := monus N (succ j)
ipra_subst backwards

theorem backwards_lt (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (backwards N j) N := by
  have e := eq_add_of_le hj
  exact le_congr (by ipra_ring) e.eqSymm (add_le_add_right (backwards N j) (Common.one_le_succ j))

theorem backwards_twice (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] backwards N (backwards N j) ≐ j := by
  have h := backwards_lt N j hj
  unfold backwards at h ⊢
  ipra_lc natEq (eq_add_of_le hj) - natEq (eq_add_of_le h)

def residueTest : PTm 2 :=
  eqb (rem (entry (fstT (var 1)) (backwards (sndT (sndT (var 1))) (var 0)))
    (fstT (sndT (var 1)))) zero

def lastResidue (q A N : PTm n) :=
  backwards N (mu residueTest N (pairT A (pairT q N)))
ipra_subst lastResidue [mu]

theorem residue_test_at (q A N j : PTm n) :
    Γ ⊢[PRAAx] inst2 residueTest j (pairT A (pairT q N)) ≐
      eqb (rem (entry A (backwards N j)) q) zero := by
  ipra_eval [residueTest,subst_backwards,subst_entry]

theorem last_residue (q A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (live : Γ ⊢[PRAAx] neg (rem (entry A i) q ≐ zero)) :
    let s := lastResidue q A N
    Γ ⊢[PRAAx] lt s N ⋏ neg (rem (entry A s) q ≐ zero) ⋏ le i s := by
  let j := mu residueTest N (pairT A (pairT q N))
  have e := entry_congr (.eqRefl A) (backwards_twice N i hi)
  have z := (residue_test_at (Γ := Γ) q A N (backwards N i)).eqTrans
    (eqb_of_ne (.impI (live.wk.impE ((congrAp2 remF e.wk (.eqRefl q)).eqSymm.eqTrans Prf.hyp0))))
  have h := search_found z (backwards_lt N i hi)
  refine .andI (backwards_lt N j h.andE₁) (.andI (.impI ?_) ?_)
  · have a := (residue_test_at (Γ := Γ) q A N j).eqSymm.eqTrans h.andE₂.andE₁
    exact succ_ne_zero' _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans a.wk)
  · have least := h.andE₂.andE₂
    unfold backwards at least
    unfold lastResidue backwards
    ipra_le sl least with natEq (eq_add_of_le h.andE₁) - natEq (eq_add_of_le hi)

theorem after_last_residue (q A N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (late : Γ ⊢[PRAAx] lt (lastResidue q A N) j) :
    Γ ⊢[PRAAx] rem (entry A j) q ≐ zero := by
  ipra_cases eq_or_ne (rem (entry A j) q) zero as [z,nz] with [hj,late]
  · exact z
  exact le_lt_absurd _ (last_residue q A N j hj nz).andE₂.andE₂ late

#print axioms backwards_lt
#print axioms backwards_twice
#print axioms residue_test_at
#print axioms last_residue
#print axioms after_last_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
