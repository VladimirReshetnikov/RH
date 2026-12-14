import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalarTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceTerms

/-! Precision d on the scalar list suffices for every source word.
The natural multiplicities remain unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalAlgebra (multiply_commutative)
open GaussianRationalFubini (row_body_at row_entry)

variable {Γ : List (Fm PTm 1)}

theorem series_approximation (s : SourceTerms) (a : FamilyNetwork 1) (b D d j : PTm 1)
    (c' : PTm 2) (hp : Γ ⊢[PRAAx] prime a.p) (hD : Γ ⊢[PRAAx] le one D)
    (ok : Γ ⊢[PRAAx] s.admissible a b d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s.size) ⟶
      agreesAt (Syn.shift a.p) (Syn.shift d) s.scalar c')) :
    Γ ⊢[PRAAx] agreesAt a.p zero (inst2 (s.series a.p D d) j (var 0))
      (inst2 (({s with scalar := c'} : SourceTerms).series a.p D d) j (var 0)) := by
  unfold SourceTerms.series
  rw [LiftDual.sum_source_at,LiftDual.sum_source_at,slot_inst]
  refine agree_sum _ _ _ _ _ _ _ hp ?_
  ipra_enter [ht] with [hp,hD] using [subst_prime,subst_pairT]
  have valid := ok.allOpen.wk.impE ht
  have room := le_trans (le_add_right _ _) valid.andE₂.andE₂.andE₁
  have len := coupling_length_double _ _ _ _ _ hp room
  have e := unit_scale_approximation _ _ _ _ _ _ hp hD len (h.allOpen.wk.impE ht)
  rw [← row_body_at,← row_body_at]
  refine agree_congr (row_entry _ _ _ _).eqSymm (row_entry _ _ _ _).eqSymm ?_
  have index (f : PTm 2) : inst2 f (var 0 : PTm 2) (var 1) = f := by
    simpa only [Syn.shift,Syn.subst_var,show Fin.succ (0 : Fin 1) = 1 from rfl] using source_index f
  rw [source_matrix_at,source_matrix_at,index,index]
  exact agree_congr (multiply_commutative _ _) (multiply_commutative _ _)
    (agree_integral_factor hp (VectorJet.nat_integral _ _ hp) e)

#print axioms series_approximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
