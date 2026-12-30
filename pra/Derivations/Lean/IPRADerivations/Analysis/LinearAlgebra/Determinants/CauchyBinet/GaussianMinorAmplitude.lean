import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianProductOfMinors
import IPRADerivations.Analysis.Polynomials.Representation.GaussianPolynomialRecovery
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialFamily

/-! # Products of minors as amplitudes of exponential samples

The full polynomial is computed before the sampling point is chosen.
Use its higher coefficients in the exponential family. The two scalar
profiles need agree only with the left and right leading products. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open GaussianRationalHorner (evaluate)
open GaussianRationalPolynomialBuffers (higher recover)
open GaussianExponentialPolynomialSum (amplitude)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalFiniteProduct (qprod)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B b N a u : PTm 2} {K : PTm 1} {i j x : PTm n}

def coefficients (A B b N : PTm 2) (K : PTm 1) :=
  higher (chain A B b N K (var 0))

def datum (j i x : PTm n) := pairT j (pairT i x)
ipra_subst datum

theorem amplitude_value
    (z : PTm n)
    (h : Γ ⊢[PRAAx] fits b N (inst1 K (datum j i x)) (datum j i x))
    (left : Γ ⊢[PRAAx] leading A N (inst1 K (datum j i x)) (datum j i x) ≐ inst2 a j x)
    (right : Γ ⊢[PRAAx] leading B N (inst1 K (datum j i x)) (datum j i x) ≐ inst2 u i x) :
    let y := datum j i x
    let k := inst1 K y
    let m := ap2 (sumF (degree b N)) k y
    Γ ⊢[PRAAx] evaluate (amplitude a u (coefficients A B b N K) m j i x) z ≐
      evaluate (chain A B b N k y) z := by
  intro y k m
  let f := chain A B b N K (var 0)
  have read : inst1 f y = chain A B b N k y := by simp [inst1,f,k]
  have key := chain_center A B h
  unfold amplitude coefficients
  rw [← read]
  refine recover (x := y) f z ?_ ?_
  · rw [read]
    exact chain_length _ _ _ _ _ _
  · rw [read]
    exact key.eqTrans (qmul_congr left right)

theorem amplitude_rotation (δ : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] fits b N (inst1 K (datum j i x)) (datum j i x))
    (left : Γ ⊢[PRAAx] leading A N (inst1 K (datum j i x)) (datum j i x) ≐ inst2 a j x)
    (right : Γ ⊢[PRAAx] leading B N (inst1 K (datum j i x)) (datum j i x) ≐ inst2 u i x) :
    let y := datum j i x
    let k := inst1 K y
    let m := ap2 (sumF (degree b N)) k y
    Γ ⊢[PRAAx] qprod (rotationBody A B b N δ) k (pairT z y) ≐
      GaussianRationalHorner.qmul (power z (ap2 (sumF (initialWeight δ N)) k y))
        (evaluate (amplitude a u (coefficients A B b N K) m j i x) z) :=
  (chain_rotation A B δ z h).eqTrans
    (qmul_congr (.eqRefl _) (amplitude_value z h left right).eqSymm)

#print axioms amplitude_value
#print axioms amplitude_rotation

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
