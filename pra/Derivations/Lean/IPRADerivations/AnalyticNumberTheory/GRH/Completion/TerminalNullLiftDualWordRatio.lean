import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordFactor

/-! Recover the multiplicity of every predecessor, including zero digits, by cross multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open Products (fact)
open TerminalJetDivisibility (multiFact subst_multiFact multiFact_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_lower (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] multiFact (degreeCounts (succ d) a N) N ≐
      multiFact (degreeCounts (succ d) (lower d a i) N) N * digitAt d N a i := by
  have e := prod_delta (var 1) (x := digitAt d N a i) hi
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one] at e
  exact (factorial_prefix _ _ _ _ _ _ w room hi pos (le_refl _)).eqTrans (congrMul (.eqRefl _) e)

theorem factorial_decomposition (d N a k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a k) :
    Γ ⊢[PRAAx] fact k ≐ multiFact (degreeCounts (succ d) a N) N * multiplicity d N a :=
  (congrAp2 factF w.andE₂.eqSymm (.eqRefl _)).eqTrans (multinomial_exact _ _).andE₂

theorem ratio_of_pos (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] succ k * multiplicity d N (lower d a i) ≐
      multiplicity d N a * digitAt d N a i := by
  have h := factorial_lower d N a i k w room hi pos
  have left := (factorial_decomposition d N a _ w).eqTrans (congrMul h (.eqRefl _))
  have right := factorial_decomposition _ _ _ _ (lower_word _ _ _ _ _ w room hi pos)
  have eq := left.eqSymm.eqTrans ((fact_succ k zero).eqTrans (congrMul right (.eqRefl _)))
  have valid := (multinomial_exact (Γ := Γ) (degreeCounts (succ d) (lower d a i) N) N).andE₁
  refine Common.mul_cancel_eq (Common.pos_of_one_le valid) ?_
  ipra_lc -natEq eq

theorem ratio (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] succ k * previous d N a i ≐ multiplicity d N a * digitAt d N a i := by
  unfold previous
  ipra_cases (zero_or_succ (digitAt d N a i)) as [z,s] with [w,room,hi]
  · ipra_rw [active_of_zero _ _ _ _ z,z]
    ipra_ring
  have pos := Common.one_le_of_pos s
  ipra_rw [active_of_pos _ _ _ _ pos,one_mul]
  exact ratio_of_pos _ _ _ _ _ w room hi pos

#print axioms factorial_lower
#print axioms factorial_decomposition
#print axioms ratio_of_pos
#print axioms ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
