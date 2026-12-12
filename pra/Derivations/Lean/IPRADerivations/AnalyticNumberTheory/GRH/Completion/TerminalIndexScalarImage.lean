import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCofactorPair

/-! For a pure prime-power determinant the local preimage is scalar
in every lattice. The only price test is the exponent inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (ratio)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedCompanion (unit integral_unit)
open TerminalIndexedMatrix (same lift mul symm refl compose subst_same)
open TerminalLocalConstant (constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_action (F D m q : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] D ≐ constant q m) :
    Γ ⊢[PRAAx] same (action F D m) (scaleMatrix q m) m := by
  have h := TerminalIndexedAction.start F D m q hm
  unfold TerminalIndexedAction.power at h
  ipra_rw [TerminalLocalRemainder.start F D m q] at h using [subst_same,subst_action]
  ipra_rw [e] using [subst_same,subst_action]
  exact h

def scalarPreimage (p a c m : PTm n) := dilate (slack p a c) (unit m) m

theorem scalar_lattice (p a c F D B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le a c)
    (e : Γ ⊢[PRAAx] D ≐ constant (ratio p a zero) m) :
    Γ ⊢[PRAAx] inside p (ratio p c zero) (action F D m) B (scalarPreimage p a c m) m := by
  have h := scalar_inside p (ratio p a zero) B m hp
  have t := inside_of_same (constant_action F D m _ hm e) h
  exact enlarge_inside p a c (action F D m) B (unit m) m hp ha t

theorem scalar_unit (p a c F D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le a c)
    (e : Γ ⊢[PRAAx] D ≐ constant (ratio p a zero) m) :
    Γ ⊢[PRAAx] onUnit p (action F D m) (scalarPreimage p a c m) m (ratio p c zero) := by
  have src := scalar_lattice p a c F D (unit m) m hp hm ha e
  let Y := scalarPreimage p a c m
  have int := src.andE₁
  have first : Γ ⊢[PRAAx] integralFirst p (scalarPreimage p a c m) m := by
    unfold integralFirst
    ipra_enter [hi] with [int] using [RationalDeterminantPrimeIntegral.subst_integralMatrix]
    exact TerminalIndexedLattice.at_cell _ _ _ _ _ int hi (le_trans (Common.one_le_succ _) hi)
  have b := TerminalIndexedMatrix.trans (TerminalLatticeMap.identity p Y m hp).andE₂
    (TerminalLatticeNeutral.right Y m)
  have t := compose (refl (action F D m) m) b
  have u := TerminalIndexedMatrix.trans (symm src.andE₂) t
  have z := RationalGaussianEmbedding.embed_canonical (Γ := Γ) (ratio p c zero)
  have i := compose (refl (scaleMatrix (ratio p c zero) m) m) (TerminalLatticeMap.unit_matrix (Γ := Γ) m)
  have j := TerminalIndexedScale.combine _ _ _ m (GaussianReciprocalHorner.qmul_one_right _ z)
  have v := symm (TerminalIndexedMatrix.trans i j)
  exact .andI (TerminalIndexedColumn.restrict (TerminalIndexedMatrix.trans v u)) first

#print axioms scalar_lattice
#print axioms scalar_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
