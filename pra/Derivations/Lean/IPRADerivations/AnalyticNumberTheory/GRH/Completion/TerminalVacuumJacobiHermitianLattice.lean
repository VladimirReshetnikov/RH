import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianSection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedLattice

/-! The native untwisted section satisfies the degree-one principal
lattice law. Its unweighted translation is the canonical phase
times the ratio of the original Hermitian Gaussian weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianLattice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_to_diagonal cross_symm cross_trans)
open GaussianNameReciprocal (name_fast)
open TerminalVacuumJacobiChartOverlap (tF jF jData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF phaseData multiplier_name)
open TerminalVacuumJacobiHermitianSection (factorData factorHeight inverseF inverseData factor_name factor_apart
  sectionF sectionData section_name twisted_at_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedF : PR 2 := multiplyF tF sectionF
def weightedData (N d : PTm n) (a b : ZT n) :=
  multiplyData tF sectionF (factorData N d a b) (sectionData N d a b)

private theorem weighted_name (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN weightedF (weightedData N d a b) :=
  multiply_fast _ _ _ _ (factor_name N d a b hN hd) (section_name N d a b hN hd)

/-- The signed twisted-translation formula holds at arbitrary
independent native precisions on the original principal lattice. -/
theorem weighted_shift (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF weightedF) weightedF
      (multiplyData phaseF weightedF (phaseData N d a b u v) (weightedData N d a b))
      (weightedData N d (displace N a u) (displace N b v)) := by
  let a' := displace N a u
  let b' := displace N b v
  let X := phaseData N d a b u v
  let Y := weightedData N d a b
  let Z := jData N d a b
  have hx := multiplier_name N d a b u v hN
  have hy := weighted_name N d a b hN hd
  have hz := TerminalVacuumJacobiPointName.point_name N d a b hN hd
  have carry := multiply_equivalent phaseF phaseF weightedF jF X X Y Z hx hx hy hz
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hx))
    (cross_to_diagonal _ _ _ _ (twisted_at_zero N d a b hN hd))
  have seam := TerminalVacuumJacobiNamedLattice.lattice_shift N d a b u v hN hd
  have read : Γ ⊢[PRAAx] crossEquivalent weightedF jF (weightedData N d a' b') (jData N d a' b') :=
    twisted_at_zero N d a' b' hN hd
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ carry seam) (cross_symm _ _ _ _ read)

def shiftF : PR 2 := multiplyF inverseF (multiplyF phaseF weightedF)
def shiftData (N d : PTm n) (a b u v : ZT n) :=
  multiplyData inverseF (multiplyF phaseF weightedF)
    (inverseData N d (displace N a u) (displace N b v))
    (multiplyData phaseF weightedF (phaseData N d a b u v) (weightedData N d a b))

/-- Undoing the Gaussian at the shifted vertex gives the native
unweighted section itself. The ratio of the two Gaussian factors
has the exponent certified by HermitianBasis.lattice_norm_difference. -/
theorem section_shift (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent shiftF sectionF (shiftData N d a b u v)
      (sectionData N d (displace N a u) (displace N b v)) := by
  let a' := displace N a u
  let b' := displace N b v
  let p := phaseData N d a b u v
  let x := factorData N d a' b'
  let i := inverseData N d a' b'
  let y := weightedData N d a b
  let Y := weightedData N d a' b'
  let z := jData N d a' b'
  let g := multiplyF phaseF weightedF
  let G := multiplyData phaseF weightedF p y
  have hi := name_fast tF (factorHeight d a' b') x (factor_name N d a' b' hN hd) (factor_apart N d a' b' hN hd)
  have hg : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN g G :=
    multiply_fast _ _ _ _ (multiplier_name N d a b u v hN) (weighted_name N d a b hN hd)
  have leave := multiply_equivalent inverseF inverseF g weightedF i i G Y hi hi hg
    (weighted_name N d a' b' hN hd) (cross_to_diagonal _ _ _ _ (cross_refl _ _ hi))
    (cross_to_diagonal _ _ _ _ (weighted_shift N d a b u v hN hd))
  have direct := multiply_equivalent inverseF inverseF weightedF jF i i Y z hi hi
    (weighted_name N d a' b' hN hd) (TerminalVacuumJacobiPointName.point_name N d a' b' hN hd)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hi))
    (cross_to_diagonal _ _ _ _ (twisted_at_zero N d a' b' hN hd))
  exact cross_trans _ _ _ _ _ _ leave direct

#print axioms weighted_shift
#print axioms section_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianLattice
