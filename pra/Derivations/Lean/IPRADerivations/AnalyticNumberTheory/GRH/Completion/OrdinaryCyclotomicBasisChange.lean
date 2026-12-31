import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicQuadraticConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicActions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicConjugation

/-! # Conjugation after changing to the ordinary cyclotomic power basis -/

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 2500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicPowerMatrix (pairedConjugation paired_conjugation)
open RationalKrylovMatrix (krylov)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalKroneckerProduct (matKron ratInv_outer_transfer)
open RationalPositiveDefiniteInverse (ratInv)
open RationalQuadratic (certificate outerChange)
open SpreadNeighborOrdinaryConductor (conductor)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d : PTm n}

theorem cyclic_paired_conjugation (a b : PTm n) (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    let P := conductor (succ a) b
    let m := phi P
    let G := (cyclicData a b).generator
    let J := krylov G.T G.X m
    let R := tables (certificate c d) a b
    Γ ⊢[PRAAx] matEq (outerChange (ratInv J m) R.C J m) (pairedConjugation P) (m*two) (m*two) := by
  intro P m G J R
  exact paired_conjugation (cyclic_transport a b).andE₁ (cyclic_inverse_transport a b)
    (cyclic_actions a b disc (.eqRefl m) (.eqRefl (m*two))).andE₂.andE₂

theorem cyclic_paired_conjugation_full (a b : PTm n) (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    let P := conductor (succ a) b
    let m := phi P
    let G := (cyclicData a b).generator
    let J := krylov G.T G.X m
    let B := matKron J (identityMat two) m m two two
    let R := tables (certificate c d) a b
    let h := m*two
    Γ ⊢[PRAAx] matEq (matMul (ratInv B h) (matMul R.C B h h h) h h h) (pairedConjugation P) h h := by
  intro P m G J B R h
  exact ratInv_outer_transfer (cyclic_transport a b).andE₁ (cyclic_inverse_transport a b)
    (cyclic_actions a b disc (.eqRefl m) (.eqRefl (m*two))).andE₂.andE₂

#print axioms cyclic_paired_conjugation
#print axioms cyclic_paired_conjugation_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension
