import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageNetwork

/-! It suffices to compare the scaled weights once per word since the filling entries are integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetChain (first first_at sum_eq)
open GaussianRationalFubini (columnBody column_entry)
open RationalFiniteFubini (column)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalSumLinearity (sum_homogeneous scaled_term)
open Primes (prime)
open MinorSource (fixed weights context weight_at)

variable {Γ : List (Fm PTm 1)}

theorem scaled_agreement (L R : PTm 2) (A r d c p k N j : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k)
        (inst2 (scaled L c) (var 0) (Syn.shift (var 0 : PTm 1)))
        (inst2 R (var 0) (Syn.shift (var 0 : PTm 1))))) :
    Γ ⊢[PRAAx] agreesAt p k
      (multiply c (column (first L (fillingMatrix (inputs A) r d)) j N (var 0)))
      (column (first R (fillingMatrix (inputs A) r d)) j N (var 0)) := by
  have eq := scale_column (Γ := Γ) L (fillingMatrix (inputs A) r d) c j N (var 0)
  rw [slot_inst] at eq
  exact agree_congr eq (.eqRefl _) (agree_filling_column _ _ _ _ _ _ _ _ _ _ hp h)

theorem scaled_word (L : PTm 2) (T D Z Q c p k w : PTm 1)
    (h : Γ ⊢[PRAAx] agreesAt p k (multiply c (inst2 L w (var 0))) (fstT (fixed T D Z Q w))) :
    Γ ⊢[PRAAx] agreesAt p k (inst2 (scaled L c) w (var 0))
      (inst2 (scales weights (context T D Z Q)) w (var 0)) := by
  rw [scaled_at,scales_at,slot_inst,slot_inst]
  exact agree_congr (.eqRefl _) (congrFst (MinorSource.weight_at T D Z Q w)).eqSymm h

#print axioms scaled_agreement
#print axioms scaled_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
