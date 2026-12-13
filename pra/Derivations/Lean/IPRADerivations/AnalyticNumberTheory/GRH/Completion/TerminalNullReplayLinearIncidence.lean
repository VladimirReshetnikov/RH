import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceActual

/-! One source address per summand of a replayed slot. Retain the
entire source width and use equality of addresses to insert zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (b m i R l : PTm n) := pairT (pairT b m) (pairT i (pairT R l))
ipra_subst data

def selected : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  eqb (linearIndex (fstT u) (sndT u) (fstT v) (var 0)) (var 1) *
    cell (fstT (sndT v)) (var 0) (sndT (sndT v))

def power : PTm 2 := pw (sndT (var 1)) (pw (succ (fstT (var 1))) (var 0))

def evaluated : PTm 3 :=
  inst3 selected (var 0) (var 1) (fstT (var 2)) * inst2 power (var 1) (sndT (var 2))

theorem selected_at (b m i R l a j : PTm n) :
    Γ ⊢[PRAAx] inst3 selected a j (data b m i R l) ≐
      eqb (linearIndex b m i a) j * cell R a l := by
  ipra_eval [selected,data,subst_linearIndex,subst_cell,subst_eqb]

theorem power_at (d z j : PTm n) :
    Γ ⊢[PRAAx] inst2 power j (pairT d z) ≐ pw z (pw (succ d) j) := by
  ipra_eval [power]

theorem evaluated_at (x y a j : PTm n) :
    Γ ⊢[PRAAx] inst3 evaluated a j (pairT x y) ≐ inst3 selected a j x * inst2 power j y := by
  rw [inst3]
  simp only [evaluated,PTm.subst_mul,subst_inst3,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact congrMul (congrInst3 selected (.eqRefl a) (.eqRefl j) (fst_pair x y))
    (congrInst2 power (.eqRefl j) (snd_pair x y))

#print axioms selected_at
#print axioms power_at
#print axioms evaluated_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
