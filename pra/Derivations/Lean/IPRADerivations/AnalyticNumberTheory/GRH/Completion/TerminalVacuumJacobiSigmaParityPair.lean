import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityJoin

/-! The twisted Gaussian modes at z+w and z−w split into one factor at z and one at w. Interchanging the two parity classes changes the sign. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPair

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData multiplication modulus)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaParityIndex (lane column frequency norm energy angle twist sign)
open TerminalVacuumJacobiSigmaParityWaves (modeF pairF)
open TerminalVacuumJacobiSigmaRadialAdd (radial_add)
open TerminalVacuumJacobiSigmaReflectPhase (antipode negative_unit)
open TerminalVacuumJacobiSummand (phaseOrder order_positive wave)
open TerminalVacuumJacobiTransitionName (radialData radial_name)
open TerminalVacuumJacobiSigmaParityIndex (energies turns)
open TerminalVacuumJacobiSigmaParityJoin (preserve reverse_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twisted (B d : PTm n) (a b i : ZT n) :=
  TerminalVacuumJacobiSigmaParityWaves.mode (two*B) d (norm (wave (two*B) b i)) (twist B a b i)
def frequencyTerm (odd : Bool) (B d : PTm n) (a b x : ZT n) :=
  TerminalVacuumJacobiSigmaParityWaves.mode (two*B) d (energy (two*B) b (lane odd x)) (angle (two*B) a b (lane odd x))

def product (B d : PTm n) (a b r s i j : ZT n) :=
  let N := two*B
  TerminalVacuumJacobiSigmaParityWaves.pair N d (norm (wave N (b+s) i)) (norm (wave N (b-s) j))
    (twist B (a+r) (b+s) i) (twist B (a-r) (b-s) j)
def separated (odd : Bool) (B d : PTm n) (a b r s x y : ZT n) :=
  let N := two*B
  TerminalVacuumJacobiSigmaParityWaves.pair N d (energy N b (lane odd x)) (energy N s (lane (!odd) y))
    (angle N a b (lane odd x)) (angle N r s (lane (!odd) y))

theorem even (B d : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent pairF pairF
      (product B d a b r s (x+y) (column false x y)) (separated false B d a b r s x y) := by
  let N := two*B
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have result := preserve N d (norm (wave N (b+s) (x+y))) (norm (wave N (b-s) (column false x y)))
    (energy N b (lane false x)) (energy N s (lane (!false) y))
    (twist B (a+r) (b+s) (x+y)) (twist B (a-r) (b-s) (column false x y))
    (angle N a b (lane false x)) (angle N r s (lane (!false) y)) x hN hd
    (energies false N b s x y) (turns false B a b r s x y)
  exact result

theorem odd (B d : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent pairF (negativeF pairF)
      (product B d a b r s (x+y) (column true x y)) (negativeData (separated true B d a b r s x y)) := by
  let N := two*B
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have result := reverse_sign N d (norm (wave N (b+s) (x+y))) (norm (wave N (b-s) (column true x y)))
    (energy N b (lane true x)) (energy N s (lane (!true) y))
    (twist B (a+r) (b+s) (x+y)) (twist B (a-r) (b-s) (column true x y))
    (angle N a b (lane true x)) (angle N r s (lane (!true) y)) x hN hd
    (energies true N b s x y) (turns true B a b r s x y)
  exact result

#print axioms even
#print axioms odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPair
