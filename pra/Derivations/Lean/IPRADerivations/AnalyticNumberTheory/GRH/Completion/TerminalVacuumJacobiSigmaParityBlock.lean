import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityMinor

/-! A pair of opposite parity contributions is exactly a two-by-two determinant at every pair of addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBlock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityWaves (modeF pairF)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityPair (product separated frequencyTerm twisted even odd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockF := addF pairF pairF
def block (B d : PTm n) (a b r s x y : ZT n) :=
  addData (product B d a b r s (x+y) (column false x y))
    (product B d a b r s (y+x) (column true y x))

theorem section_name (odd : Bool) (B d : PTm n) (a b x : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN modeF (frequencyTerm odd B d a b x) :=
  TerminalVacuumJacobiSigmaParityWaves.mode_name _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd

private theorem commute (f : PR 2) (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d) :
    Γ ⊢[PRAAx] crossEquivalent (minorF f f) (minorF f f)
      (addData (multiplyData f f a d) (negativeData (multiplyData f f b c))) (minor f f a b c d) := by
  ipra_name_ring with [ha,hb,hc,hd] using [minorF,minor]

theorem determinant (B d : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent blockF (minorF modeF modeF)
      (block B d a b r s x y)
      (minor modeF modeF (frequencyTerm false B d a b x) (frequencyTerm true B d a b y)
        (frequencyTerm false B d r s x) (frequencyTerm true B d r s y)) := by
  have step := NameTactics.add_cross (even B d a b r s x y hB hd) (odd B d a b r s y x hB hd)
  refine cross_trans _ _ _ _ _ _ step ?_
  have ha := section_name false B d a b x hB hd
  have hb := section_name true B d a b y hB hd
  have hc := section_name false B d r s x hB hd
  have he := section_name true B d r s y hB hd
  exact commute modeF (frequencyTerm false B d a b x) (frequencyTerm true B d a b y)
    (frequencyTerm false B d r s x) (frequencyTerm true B d r s y) ha hb hc he

#print axioms section_name
#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBlock
