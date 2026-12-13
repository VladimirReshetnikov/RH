import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialLocal

/-! Use the actual Gram, gamma and volume entries at each prime.
Only their charged product has to be integral in the local representation. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel subst_hankel subst_nonsingular)
open TerminalStandardBasis (simple)
open TerminalWeightedPair (atInput)
open TerminalLatticePolynomial (localData local_residues)
open TerminalLatticeDescent (loss)
open TerminalLatticeApprox (witness)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def operatorAt (p x : PTm n) :=
  let b := atInput a x
  let t := scalarAt T x
  localData p (loss p (hankel t b.degree) b.degree) t (directCost s τ h r p x)
    b.F b.D b.G b.Z b.degree (b.auxiliary (scalarAt r x))

theorem operator_residue (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hlocal : Γ ⊢[PRAAx] operatorAt s τ h r a T p x) :
    Γ ⊢[PRAAx] witness p (inst2 (traceLoss a T) p x) (inst2 (observationProgram a T) p x)
      (chargedAction s τ h r a p x) (scalarAt a.degree x) := by
  rw [traceLoss_at,observation_at]
  unfold chargedAction
  rw [TerminalWeightedPair.read r a x]
  have f := ((atInput a x).input_at (scalarAt r x) hm).andE₂
  exact local_residues _ _ _ _ _ _ _ _ _ _ hp hm
    (Foundations.MasterCertificate.sequence_length _ _ _) f.andE₁ hlocal

def operatorNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    operatorAt s τ h r a T (var 0) z)

theorem operator_residues (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] operatorNeeded s P τ h r a g w T N x) :
    Γ ⊢[PRAAx] residuesNeeded s P τ h r a g w (observationProgram a T) (traceLoss a T) N x := by
  unfold residuesNeeded
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  exact operator_residue s τ h r a T _ _ hp hm (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms operator_residue
#print axioms operator_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
