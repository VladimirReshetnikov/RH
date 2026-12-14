import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordCoefficients

/-! Compute source coefficients by counting matching exponents directly. The resulting table works at every sufficient grid width. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open TerminalFillingKronecker (label_count_at)
open private countLabel count_term_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frequencyBody : PTm 2 := eqb (exponent (fstT (var 1)) (var 0)) (sndT (var 1))

/-- Count one exponent directly, without choosing a grid or building a histogram. -/
def wordFrequency (P j : PTm n) := ap2 (sumF frequencyBody) (count P) (pairT P j)
ipra_subst wordFrequency [subst_count]

def frequencies (P : PTm 2) : PTm 3 :=
  wordFrequency (inst2 P (var 1) (var 2)) (var 0)

theorem frequencies_at (P : PTm 2) (j t x : PTm n) :
    inst3 (frequencies P) j t x = wordFrequency (inst2 P t x) j := by
  ipra_eval [frequencies,subst_wordFrequency,subst_inst2]

theorem frequency_at (P j i : PTm n) :
    Γ ⊢[PRAAx] inst2 frequencyBody i (pairT P j) ≐ eqb (exponent P i) j := by
  ipra_eval [frequencyBody,subst_eqb,subst_exponent]

theorem frequency_eq_multiplicity (P j J : PTm n) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] wordFrequency P j ≐ multiplicity P J j := by
  refine Prf.eqTrans ?_ (label_count_at _ _ _ _ _ hj).eqSymm
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_sequence,subst_count]
  ipra_scope i sh Δ shifting [P,j]
  have read := (sequence_decode labelCell (x := P') hi).eqTrans (label_cell_at i P')
  exact (frequency_at _ _ _).eqTrans ((Common.congrEqb read.eqSymm (.eqRefl j')).eqTrans
    (count_term_at _ _ _ _).eqSymm)

theorem read_frequencies (p F S H d U : PTm 1) (P : PTm 2) (J x t X : PTm n)
    (hJ : Γ ⊢[PRAAx] le (pw (succ (inst1 d x)) (inst1 U x)) J)
    (hpure : Γ ⊢[PRAAx] homogeneous (inst1 d x) (inst1 U x) (inst2 P t x) (inst1 d x)) :
    Γ ⊢[PRAAx] readSource p F S H d U (frequencies P) J x t X ≐
      wordValue (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) X
        (inst1 d x) (inst1 U x) (inst2 P t x) := by
  refine read_multiplicity _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hpure (word_count _ _ _ _ _ _ _ _) ?_ ?_
  · ipra_enter [hi] using [subst_wordList,subst_inst1,subst_inst2]
    exact word_vector _ _ _ _ _ _ _ _ _ hi
  · ipra_enter [hj] using [subst_inst2]
    rw [frequencies_at]
    exact frequency_eq_multiplicity _ _ _ hj

#print axioms frequencies_at
#print axioms frequency_at
#print axioms frequency_eq_multiplicity
#print axioms read_frequencies

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
