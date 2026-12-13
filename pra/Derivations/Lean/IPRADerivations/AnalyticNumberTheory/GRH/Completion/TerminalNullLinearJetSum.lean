import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetTerms

/-! Apply the source jet to an ordinary direction row. The only factor
outside the pullback is the factorial of the slot multi-index. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum)
open RationalSumLinearity (sum_homogeneous scaled_term)
open TerminalJetDivisibility (multiFact)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open MonomialValue (rowTerms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourcePullback (Y G C m Q N d i : PTm 1) (F : PTm 2) (J : PTm 1) :=
  let U := volume Q N m
  let L := d * pw (succ d) U
  let K := directionKernel Y G C m Q N (succ d) i
  sum (pullbackTerms d U K L F) J (var 0 : PTm 1)

theorem direction_row_sum (Y G C m Q N d i : PTm 1) (F : PTm 2) (J x : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree
      (degreeCounts (succ (inst1 d x)) (inst1 i x) (inst1 (slotCount Q N) x))
      (inst1 (slotCount Q N) x) ≐ inst1 d x) :
    let U := volume Q N m
    let L := d * pw (succ d) U
    let P := directionRow Y G C m Q N (succ d) i
    let K := directionKernel Y G C m Q N (succ d) i
    let a := multiFact (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N)
    Γ ⊢[PRAAx] sum (rowTerms P L (jetFunctional d U F)) J x ≐
      multiply (natCode (inst1 a x)) (sum (pullbackTerms d U K L F) J x) := by
  intro U L P K a
  refine Prf.eqTrans ?_ (sum_homogeneous (pullbackTerms d U K L F) J (natCode (inst1 a x)) x)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [degree] using [subst_pairT,subst_natCode,subst_inst1,totalDegree,
    subst_degreeCounts]
  exact (direction_jet_term Y G C m Q N d i F _ _ degree).eqTrans
    (scaled_term _ _ _ _).eqSymm

theorem direction_row_jet {Δ : List (Fm PTm 1)} (Y G C m Q N d i : PTm 1) (F : PTm 2) (J : PTm 1)
    (degree : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d) :
    let U := volume Q N m
    let L := d * pw (succ d) U
    let P := directionRow Y G C m Q N (succ d) i
    let a := multiFact (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N)
    Δ ⊢[PRAAx] sum (rowTerms P L (jetFunctional d U F)) J (var 0) ≐
      multiply (natCode a) (sourcePullback Y G C m Q N d i F J) := by
  have read := direction_row_sum (Γ := Δ) Y G C m Q N d i F J (var 0 : PTm 1)
    (by simp only [slot_inst]; exact degree)
  simp only [slot_inst] at read
  exact read

#print axioms direction_row_sum
#print axioms direction_row_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
