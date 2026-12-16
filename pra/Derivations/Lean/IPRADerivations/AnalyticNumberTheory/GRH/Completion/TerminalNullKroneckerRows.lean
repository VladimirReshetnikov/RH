import IPRADerivations.Foundations.DirectionLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPower
import IPRADerivations.Algebra.FiniteAlgebra.Packed.ResidueUnitSearch

/-! The raw network input is a list of N by m matrices. Its first h
rows supply the directions for every height h. Each entry is a complete
coordinate vector in the same monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rawCell : PTm 3 :=
  let z := var 2
  let x := fstT (fstT z)
  let y := sndT (fstT z)
  let w := fstT (sndT z)
  let label := directionLabel (fstT w) (sndT w) (sndT (sndT z)) (var 1) (var 0)
  coordinateVector (sndT y) (kroneckerWeight (fstT x) (sndT x) (fstT y) label)

def kroneckerRows (p J b F m N s : PTm n) :=
  table rawCell N m (pairT (pairT (pairT p J) (pairT b F)) (pairT (pairT m N) s))

ipra_subst kroneckerRows

private def rawSite : PTm 2 :=
  let z := var 1
  let x := fstT (fstT z)
  let y := sndT (fstT z)
  let w := sndT z
  kroneckerRows (fstT x) (sndT x) (fstT y) (sndT y) (fstT w) (sndT w) (var 0)

def kroneckerNetwork (p J b F m N Q : PTm n) :=
  sequence rawSite Q (pairT (pairT (pairT p J) (pairT b F)) (pairT m N))

ipra_subst kroneckerNetwork [subst_sequence]

theorem kronecker_cell (p J b F m N s a k : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (kroneckerRows p J b F m N s) k a ≐
      coordinateVector F (kroneckerWeight p J b (directionLabel m N s a k)) := by
  refine (table_lookup rawCell N m _ k a hk ha).eqTrans ?_
  ipra_eval [rawCell,subst_coordinateVector,subst_kroneckerWeight,subst_directionLabel]

theorem kronecker_first (p J b F m N a k : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (kroneckerRows p J b F m N zero) k a ≐
      coordinateVector F (kroneckerWeight p J b (pairT a k)) := by
  refine (kronecker_cell p J b F m N zero a k ha hk).eqTrans ?_
  unfold directionLabel
  ipra_rw [zero_mul,zero_add] using [subst_coordinateVector,subst_kroneckerWeight]

theorem kronecker_site (p J b F m N Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (kroneckerNetwork p J b F m N Q) s ≐ kroneckerRows p J b F m N s := by
  refine (sequence_decode rawSite hs).eqTrans ?_
  ipra_eval [rawSite,subst_kroneckerRows]

theorem kronecker_network_at (p J b F m N Q s a k : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (entry (kroneckerNetwork p J b F m N Q) s) k a ≐
      coordinateVector F (kroneckerWeight p J b (directionLabel m N s a k)) := by
  ipra_rw [kronecker_site p J b F m N Q s hs] using [subst_cell]
  exact kronecker_cell p J b F m N s a k ha hk

#print axioms kronecker_cell
#print axioms kronecker_first
#print axioms kronecker_site
#print axioms kronecker_network_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
