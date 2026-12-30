import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMinorExponentialTerm

/-! # A common weight for the entire sum

Extract the phase once, without dividing by z. This identity holds
at every argument and truncation, including at the center. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open GaussianExponentialPolynomialSum (config values body_at)
open GaussianMinorProjection (fits)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalMatrixFiniteSums (sum_scale_of)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawBody (d : Data) : PTm 2 :=
  let p := sndT (var 1)
  termValue d (var 0) (fstT (var 1)) (fstT p) (fstT (sndT p)) (sndT (sndT p))

def rawData (i x z K : PTm n) := pairT i (pairT x (pairT z K))

def rawSum (d : Data) (i x z K N : PTm n) :=
  sum (rawBody d) N (rawData i x z K)

ipra_subst rawData
ipra_subst rawSum

theorem raw_at (d : Data) (j i x z K : PTm n) :
    Γ ⊢[PRAAx] inst2 (rawBody d) j (rawData i x z K) ≐ termValue d j i x z K := by
  ipra_eval! [rawBody,rawData,subst_termValue]

theorem sum_rotation (d : Data) (i x z K N : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x) :
    Γ ⊢[PRAAx] rawSum d i x z K N ≐ qmul (power z (weightSum d x))
      (values (familyCode d) K N (pairT i (config (degreeSum d x) (width d x) x)) z) := by
  refine sum_scale_of ?_
  ipra_enter [_hj] with [h]
  ipra_scope j sh Δ
  exact (raw_at d j (sh i) (sh x) (sh z) (sh K)).eqTrans
    ((term_rotation d _ _ _ _ _ h).eqTrans (qmul_congr (.eqRefl _) (body_at _ _ _ _ _).eqSymm))

#print axioms raw_at
#print axioms sum_rotation

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
