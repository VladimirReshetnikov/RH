import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetCell

/-! The coefficient of a source monomial in the dual substitution is
its factorial times the matching entry of the divided-power kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open TerminalJetDivisibility (multiFact subst_multiFact exponents exponents_at)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open MonomialValue (rowTerms row_terms_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pullbackEntry (d U K L j : PTm n) :=
  multiply (natCode (multiFact (degreeCounts (succ d) j U) U)) (fstT (exponentCoefficient K L j))
ipra_subst pullbackEntry [subst_multiply,subst_natCode,subst_multiFact,subst_degreeCounts,
  subst_exponentCoefficient]

def pullbackTerms (d U K L : PTm 1) (F : PTm 2) :=
  let x := var 1
  multiply (pullbackEntry (inst1 d x) (inst1 U x) (inst1 K x) (inst1 L x) (var 0)) F

theorem pullback_terms_at (d U K L : PTm 1) (F : PTm 2) (j x : PTm n) :
    inst2 (pullbackTerms d U K L F) j x =
      multiply (pullbackEntry (inst1 d x) (inst1 U x) (inst1 K x) (inst1 L x) j) (inst2 F j x) := by
  simp only [pullbackTerms,inst2,subst_multiply,subst_pullbackEntry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem direction_jet_term (Y G C m Q N d i : PTm 1) (F : PTm 2) (j x : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree
      (degreeCounts (succ (inst1 d x)) (inst1 i x) (inst1 (slotCount Q N) x))
      (inst1 (slotCount Q N) x) ≐ inst1 d x) :
    let U := volume Q N m
    let L := d * pw (succ d) U
    let P := directionRow Y G C m Q N (succ d) i
    let K := directionKernel Y G C m Q N (succ d) i
    let a := multiFact (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N)
    Γ ⊢[PRAAx] inst2 (rowTerms P L (jetFunctional d U F)) j x ≐
      multiply (natCode (inst1 a x)) (inst2 (pullbackTerms d U K L F) j x) := by
  intro U L P K a
  rw [row_terms_at,pullback_terms_at]
  unfold jetFunctional
  rw [TerminalJetChain.source_at,exponents_at]
  simp only [P,K,L,U,a,inst1,subst_directionRow,subst_directionKernel,PTm.subst_succ,PTm.subst_mul,
    pw,subst_ap2,subst_volume,subst_slotCount,subst_multiFact,subst_degreeCounts] at degree ⊢
  exact kernel_action _ _ _ _ _ (multi_factorial_positive _ _)
    (direction_kernel_coefficient _ _ _ _ _ _ _ _ _ degree)

#print axioms pullback_terms_at
#print axioms direction_jet_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
