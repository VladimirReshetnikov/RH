import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityGauged
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCommon

/-! The actual native cell in the square observation sum becomes the alternating minor after multiplication by a single index-independent phase. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNativeMinor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityPair (frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (blockF block determinant)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityCommon (original original_name)
open TerminalVacuumJacobiSigmaParityWaves (modeF)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name base_name factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (B d : PTm n) (a b r s x y : ZT n) :=
  original (two*B) d (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s) x y

def alternating (B d : PTm n) (a b r s x y : ZT n) :=
  minor modeF modeF (frequencyTerm false B d a b x) (frequencyTerm true B d a b y)
    (frequencyTerm false B d r s x) (frequencyTerm true B d r s y)

theorem entry_name (B d : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN blockF (entry B d a b r s x y) :=
  original_name _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd

theorem restore (B d : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scalarF blockF) blockF
      (multiplyData scalarF blockF (scalar B b s) (entry B d a b r s x y))
      (block B d a b r s x y) := by
  have distribute := GaussianNameRingLaws.distributive _ _ _ _ _ _ (scalar_name B b s hB)
    (base_name B d a b r s (x+y) (column false x y) hB hd)
    (base_name B d a b r s (y+x) (column true y x) hB hd)
  have step := NameTactics.add_cross (factor B d a b r s (x+y) (column false x y) hB hd)
    (factor B d a b r s (y+x) (column true y x) hB hd)
  exact cross_trans _ _ _ _ _ _ distribute step

theorem minor_identity (B d : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scalarF blockF) (minorF modeF modeF)
      (multiplyData scalarF blockF (scalar B b s) (entry B d a b r s x y))
      (alternating B d a b r s x y) :=
  cross_trans _ _ _ _ _ _ (restore B d a b r s x y hB hd)
    (TerminalVacuumJacobiSigmaParityBlock.determinant B d a b r s x y hB hd)

#print axioms entry_name
#print axioms restore
#print axioms minor_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNativeMinor
